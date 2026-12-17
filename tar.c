// Streaming C twin of tar.bend. Both codecs and the archive format are
// implemented here. Filesystem operations and threads use the host OS.
#include <setjmp.h>
#ifndef TAR_MATCH8
#define TAR_MATCH8 0
#endif
#ifndef TAR_HW_CRC
#define TAR_HW_CRC 0
#endif
#if TAR_HW_CRC && defined(__aarch64__) && defined(__ARM_FEATURE_CRC32)
#include <arm_acle.h>
#endif
#include <sys/types.h>
#ifdef __linux__
#include <sys/sysmacros.h>
#endif
#include <locale.h>
#include <pwd.h>
#include <grp.h>
#include <fcntl.h>
#include <dirent.h>
#include <sys/stat.h>
#include <time.h>
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <unistd.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t  u8;
typedef uint32_t u32;

// Byte buffers
// ------------

typedef struct { u8 *p; size_t n, cap; } Buf;

static void oom(void) { fprintf(stderr, "tar: out of memory\n"); exit(1); }

static void buf_reserve(Buf *b, size_t need) {
  if (b->cap >= need) return;
  size_t c = b->cap ? b->cap : 65536;
  while (c < need) c *= 2;
  b->p = realloc(b->p, c);
  if (!b->p) oom();
  b->cap = c;
}

static void buf_push(Buf *b, u8 x) { buf_reserve(b, b->n + 1); b->p[b->n++] = x; }

static void buf_append(Buf *b, const void *p, size_t n) {
  buf_reserve(b, b->n + n);
  memcpy(b->p + b->n, p, n);
  b->n += n;
}

static void die(const char *what, const char *msg) {
  fprintf(stderr, "tar: %s: %s\n", what, msg);
  exit(1);
}

static inline u32 rd32(const u8 *p) { u32 v; memcpy(&v, p, 4); return v; }

static u32 crc_tab[8][256];

static void crc_init(void) {
  for (u32 i = 0; i < 256; i++) {
    u32 c = i;
    for (int k = 0; k < 8; k++) c = (c >> 1) ^ ((c & 1) * 0xEDB88320u);
    crc_tab[0][i] = c;
  }
  for (int k = 1; k < 8; k++) {
    for (int i = 0; i < 256; i++) {
      u32 c = crc_tab[k-1][i];
      crc_tab[k][i] = crc_tab[0][c & 255] ^ (c >> 8);
    }
  }
}

// Slicing by eight, as in crc32.bend.
static u32 crc_update(u32 c, const u8 *p, size_t n) {
  for (; n >= 8; p += 8, n -= 8) {
    u32 a = c ^ rd32(p), b = rd32(p + 4);
    c = crc_tab[7][a & 255] ^ crc_tab[6][a >> 8 & 255] ^
        crc_tab[5][a >> 16 & 255] ^ crc_tab[4][a >> 24] ^
        crc_tab[3][b & 255] ^ crc_tab[2][b >> 8 & 255] ^
        crc_tab[1][b >> 16 & 255] ^ crc_tab[0][b >> 24];
  }
  while (n--) c = crc_tab[0][(c ^ *p++) & 255] ^ (c >> 8);
  return c;
}

static u32 chunk_crc(const u8 *p, size_t n) {
  u32 c = ~0u;
#if TAR_HW_CRC && defined(__aarch64__) && defined(__ARM_FEATURE_CRC32)
  for (; n >= 8; p += 8, n -= 8) {
    uint64_t pair;
    memcpy(&pair, p, 8);
    c = __crc32d(c, pair);
  }
#endif
  return ~crc_update(c, p, n);
}

static const u32 len_base[29]   = { 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258 };
static const u32 len_extra[29]  = { 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0 };
static const u32 dist_base[30]  = { 1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577 };
static const u32 dist_extra[30] = { 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13 };
static const u32 cl_order[19]   = { 16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15 };

// one dynamic-Huffman block over an LZ77 pass, as in the Bend version

typedef struct { u32 good, lazy, nice, chain; int slow; } Cf;

static Cf cf_of(int level) {
  static const Cf tab[10] = {
    { 0, 0, 0, 0, 0 }, { 4, 4, 8, 4, 0 }, { 4, 5, 16, 8, 0 }, { 4, 6, 32, 32, 0 },
    { 0, 0, 8, 4, 1 }, { 0, 0, 24, 12, 1 }, { 0, 0, 30, 16, 1 },
    { 0, 0, 48, 24, 1 }, { 0, 0, 65, 35, 1 }, { 0, 0, 258, 200, 1 } };
  return tab[level < 1 ? 1 : level > 9 ? 9 : level];
}

// bit writer
typedef struct { Buf out; uint64_t buf; u32 cnt; } Bw;

// k <= 32 bits; whole bytes leave once 32 or more are held
static void bw_put(Bw *w, u32 v, u32 k) {
  w->buf |= (uint64_t)v << w->cnt;
  w->cnt += k;
  if (w->cnt >= 32) {
    buf_reserve(&w->out, w->out.n + 8);
    u32 lo = (u32)w->buf; memcpy(w->out.p + w->out.n, &lo, 4);
    w->out.n += 4; w->buf >>= 32; w->cnt -= 32;
  }
}
static void bw_flush(Bw *w) { while (w->cnt >= 8) { buf_push(&w->out, (u8)(w->buf & 255)); w->buf >>= 8; w->cnt -= 8; } }

static u32 rev_bits(u32 c, u32 k) {
  u32 acc = 0;
  for (u32 i = 0; i < k; i++) { acc = (acc << 1) | (c & 1); c >>= 1; }
  return acc;
}

static void bw_code(Bw *w, u32 rcode, u32 k) { bw_put(w, rcode, k); }

static void bw_fin(Bw *w) { bw_flush(w); if (w->cnt > 0) buf_push(&w->out, (u8)(w->buf & 255)); w->cnt = 0; w->buf = 0; }

typedef struct { u32 sym, ex, eb, ds, dx, db; } Tok;

// the pass: input, tables, a block's tokens (32768 at most) with their
// counts and the bytes they cover, the position,
// and the flags: done for the input, stop for the block
typedef struct {
  const u8 *inp; u32 n;
  u32 hd[65536], prev[32768], h3t[32768];
  Tok toks[32768]; u32 ntok, cov;
  u32 ob[10], snap; int slow;
  u32 fl[512], fd[32];
  u32 i; int done, stop;
} Lz;

// Lazy levels end a block where the data changes (libdeflate's heuristic):
// tokens fall in ten classes (eight by literal bits, matches shorter or
// longer than 9). Between parse steps, once 512 or more tokens came since the
// last check, the new tokens' classes are set against the block's before
// them, and a large shift ends the block, once it covers 10000 bytes and
// 10000 remain. Class totals come from the symbol counts; ob keeps them as
// of the last check, snap the token count then. A lazy block ends past 32760
// tokens; a greedy one at 16384.
static int split_step(Lz *z) {
  if (z->ntok >= 32760) return 1;
  u32 n_new = z->ntok - z->snap, n_obs = z->snap, t[10] = { 0 };
  if (n_new < 512) return 0;
  for (u32 b = 0; b < 286; b++) t[b < 256 ? ((b >> 5) & 6) | (b & 1) : b < 263 ? 8 : 9] += z->fl[b];
  if (z->cov >= 10000 && z->n - z->i >= 10000 && n_obs > 0) {
    u32 delta = 0;
    for (int k = 0; k < 10; k++) {
      u32 e = z->ob[k] * n_new, a = (t[k] - z->ob[k]) * n_obs;
      delta += e > a ? e - a : a - e;
    }
    if (delta + (z->cov / 4096) * n_obs >= n_new * 200 / 512 * n_obs) return 1;
  }
  memcpy(z->ob, t, sizeof t);
  z->snap = z->ntok;
  return 0;
}

static void push_tok(Lz *z, Tok t) {
  z->toks[z->ntok++] = t;
  z->stop = z->done || (!z->slow && z->ntok >= 16384);
}

static void tok_lit(Lz *z, u32 b) {
  Tok t = { b, 0, 0, 0, 0, 0 };
  z->fl[b]++;
  z->cov += 1;
  push_tok(z, t);
}

static void tok_len(Lz *z, u32 len, u32 dist) {
  u32 l = len - 3, x = dist - 1;
  u32 c = len == 258 ? 28 : l < 8 ? l : 4 * (31 - __builtin_clz(l)) - 4 + ((l >> (29 - __builtin_clz(l))) & 3);
  u32 d = x < 4 ? x : 2 * (31 - __builtin_clz(x)) + ((x >> (30 - __builtin_clz(x))) & 1);
  Tok t = { 257 + c, len - len_base[c], len_extra[c], d, dist - dist_base[d], dist_extra[d] };
  z->fl[257 + c]++;
  z->fd[d]++;
  z->cov += len;
  push_tok(z, t);
}

static inline u32 hash4(u32 v) { return (v * 0x1E35A7BDu) >> 16; }
static inline u32 hash3(u32 v) { return ((v << 8) * 0x1E35A7BDu) >> 17; }
// Both previous heads (position + 1) and the word already read for hashing.
typedef struct { u32 cand, c3, first; } Lookup;

static inline Lookup ins_at(Lz *z, u32 j) {
  if (j + 3 >= z->n) return (Lookup){0};
  u32 v = rd32(z->inp + j), h = hash4(v), g = hash3(v);
  u32 c3 = z->h3t[g]; z->h3t[g] = j + 1;
  u32 cand = z->hd[h];
  z->hd[h] = j + 1;
  z->prev[j & 32767] = cand;
  return (Lookup){cand, c3, v};
}

// the match length past the first four agreeing bytes, four or eight bytes a step:
// the first differing byte is the xor's low zero bytes (the input is
// padded, and the length is clamped by the caller)
static u32 extend(const u8 *a, const u8 *b, u32 maxlen) {
  u32 len = 4;
  while (len < maxlen) {
#if TAR_MATCH8
    uint64_t x, y;
    memcpy(&x, a + len, sizeof x);
    memcpy(&y, b + len, sizeof y);
    if (x != y) return len + (u32)(__builtin_ctzll(x ^ y) >> 3);
    len += 8;
#else
    u32 x = rd32(a + len) ^ rd32(b + len);
    if (x != 0) return len + (u32)(__builtin_ctz(x) >> 3);
    len += 4;
#endif
  }
  return len;
}

// matches longer than b0: a length-3 candidate from the 3-byte table (while
// b0 < 3), then the 4-byte chain, where a candidate is extended only when its
// first four bytes and the four ending at the best length so far both agree
static void chain(const Lz *z, u32 i, Lookup hit, u32 cap, u32 nice, u32 b0, u32 *bl, u32 *bd) {
  *bl = b0; *bd = 0;
  if (i + 3 >= z->n) return;
  const u8 *in = z->inp + i;
  u32 first = hit.first, c3 = hit.c3, cand = hit.cand;
  if (b0 < 3 && c3 != 0 && i - (c3 - 1) <= 32768 && ((rd32(z->inp + c3 - 1) ^ first) & 0xFFFFFF) == 0) { *bl = 3; *bd = i - (c3 - 1); }
  u32 maxlen = z->n - i < 258 ? z->n - i : 258;
  int more = cand != 0 && i - (cand - 1) <= 32768 && cap > 0 && *bl < nice;
  for (u32 left = cap; more; left--) {
    u32 c = cand, d = i - (c - 1);
    const u8 *m = in - d;
    u32 b = *bl;
    if (b >= maxlen) break;
    if ((b <= 3 || rd32(m + b - 3) == rd32(in + b - 3)) && rd32(m) == first) {
      u32 len = extend(in, m, maxlen);
      if (len > maxlen) len = maxlen;
      if (len > *bl) { *bl = len; *bd = d; }
    }
    u32 nx = z->prev[(c - 1) & 32767];
    cand = nx;
    more = nx != 0 && i - (nx - 1) <= 32768 && *bl < nice && left > 1;
  }
}

// libdeflate's minimum match length: few distinct literals make short
// matches cost more than the literals they replace
static u32 min_len_of(u32 used, u32 depth) {
  static const u8 t[80] = { 9, 9, 9, 9, 9, 9, 8, 8, 7, 7, 6, 6, 6, 6, 6, 6,
    5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4,
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4 };
  u32 m = used >= 80 ? 3 : t[used], cap = depth < 5 ? 4 : depth < 10 ? 5 : depth < 16 ? 7 : 9;
  return m < cap ? m : cap;
}

static inline u32 bsr(u32 x) { return 31 - __builtin_clz(x); }

// the lazy levels, libdeflate's parse: a search at i, and with a match a
// search at i + 1 at half the depth; the later match wins when it is longer
// by enough for its offset (below 32760 tokens, 1023 times at most), a match reaching nice is
// taken at once, and a match of 3 more than 8192 back is a literal. A step
// resolves one such chain; the block may end between steps.
static void lz_lazy(Lz *z, Cf cf) {
  u32 n = z->n, i = z->i, begin = i, bl, bd, nl, nd, minl = 3;
  u32 recalc = i + (n - i < 10000 ? n - i : 10000);
  if (n - i >= 512) {
    u8 used[256] = { 0 };
    u32 cnt = 0, e = n - i < 4096 ? n - i : 4096;
    for (u32 k = 0; k < e; k++) used[z->inp[i + k]] = 1;
    for (u32 k = 0; k < 256; k++) cnt += used[k];
    minl = min_len_of(cnt, cf.chain);
  }
  while (i < n) {
    if (i >= recalc) {
      u32 tot = 0, cnt = 0;
      for (u32 k = 0; k < 256; k++) tot += z->fl[k];
      for (u32 k = 0; k < 256; k++) cnt += z->fl[k] > (tot >> 10);
      minl = min_len_of(cnt, cf.chain);
      recalc += n - recalc < i - begin ? n - recalc : i - begin;
    }
    chain(z, i, ins_at(z, i), cf.chain, cf.nice, minl - 1, &bl, &bd);
    if (bl < minl || (bl == 3 && bd > 8192)) {
      tok_lit(z, z->inp[i]);
      i++;
    } else {
      i++;
      for (u32 fuel = 1024;; fuel--) {
        if (bl >= cf.nice) {
          for (u32 j = i; j < i + bl - 1; j++) ins_at(z, j);
          i += bl - 1;
          break;
        }
        chain(z, i, ins_at(z, i), cf.chain >> 1, cf.nice, bl - 1, &nl, &nd);
        i++;
        if (fuel > 1 && z->ntok < 32760 && nl >= bl && 4 * (int)(nl - bl) + (int)bsr(bd) - (int)bsr(nd) > 2) {
          tok_lit(z, z->inp[i - 2]);
          bl = nl; bd = nd;
          continue;
        }
        for (u32 j = i; j < i + bl - 2; j++) ins_at(z, j);
        i += bl - 2;
        break;
      }
      tok_len(z, bl, bd);
    }
    z->i = i;
    if (i >= n || split_step(z)) break;
  }
  z->i = i;
  z->done = i >= n;
  z->stop = 1;
}

static u32 too_far(u32 l, u32 d) { return l == 3 && d > 4096 ? 0 : l; }

// a block's worth of the pass: until the block is full or the input done
// a block's worth of the pass: until the block is full or the input done;
// the greedy levels take the longest match at each position
static void lz_block(Lz *z, Cf cf) {
  if (cf.slow) { lz_lazy(z, cf); return; }
  u32 n = z->n;
  while (!z->stop) {
    u32 i = z->i, bl, bd;
    chain(z, i, ins_at(z, i), cf.chain, cf.nice, 0, &bl, &bd);
    u32 cl = too_far(bl, bd);
    if (cl >= 3) {
      if (cl <= cf.lazy) for (u32 j = i + 1; j < i + cl; j++) ins_at(z, j);
      z->i = i + cl;
      z->done = z->i >= n;
      tok_len(z, cl, bd);
    } else {
      z->i = i + 1;
      z->done = z->i >= n;
      tok_lit(z, z->inp[i]);
    }
  }
}

// Huffman code lengths
// --------------------
// counts to code lengths of at most limit bits: a tree grows by merging
// the two lightest live nodes (a scan each time), a leaf's length is its
// depth, and while a length passes the limit the counts are halved,
// rounding up, and the tree rebuilt

static void two_live(u32 *f, u32 n) {
  u32 c = 0;
  for (u32 i = 0; i < n; i++) c += f[i] != 0;
  if (c < 2) { f[0]++; f[1]++; }
}

static u32 build_once(const u32 *f0, u32 n, u32 *lens) {
  u32 fq[1024], par[1024], leaf[512], nl = 0, cnt = n, mx = 0;
  // the live leaves by (count, index): a stable counting of the order
  for (u32 i = 0; i < n; i++) if (f0[i]) leaf[nl++] = i;
  for (u32 a = 1; a < nl; a++) { u32 v = leaf[a], b = a; while (b > 0 && f0[leaf[b - 1]] > f0[v]) { leaf[b] = leaf[b - 1]; b--; } leaf[b] = v; }
  memcpy(fq, f0, n * sizeof(u32));
  u32 li = 0, qi = n;  // leaf cursor; internal nodes are n..cnt-1 in order
  for (;;) {
    u32 pick[2];
    for (int k = 0; k < 2; k++) {
      int has_l = li < nl, has_q = qi < cnt;
      if (!has_l && !has_q) { pick[k] = 0xFFFFFFFFu; break; }
      if (has_l && (!has_q || fq[leaf[li]] <= fq[qi])) pick[k] = leaf[li++]; else pick[k] = qi++;
    }
    if (pick[1] == 0xFFFFFFFFu || pick[0] == 0xFFFFFFFFu) break;
    fq[cnt] = fq[pick[0]] + fq[pick[1]];
    par[pick[0]] = cnt; par[pick[1]] = cnt;
    cnt++;
  }
  u32 root = cnt - 1;
  // depths top down: a node's parent has a larger index
  u32 dep[1024];
  dep[root] = 0;
  for (u32 k = root; k-- > 0;) if (k >= n || f0[k]) dep[k] = dep[par[k]] + 1;
  for (u32 i = 0; i < n; i++) {
    lens[i] = f0[i] ? dep[i] : 0;
    if (lens[i] > mx) mx = lens[i];
  }
  return mx;
}

static void huff_lens(u32 *f0, u32 n, u32 limit, u32 *lens) {
  for (int round = 0; round < 31; round++) {
    if (build_once(f0, n, lens) <= limit) return;
    for (u32 i = 0; i < n; i++) f0[i] = (f0[i] >> 1) + (f0[i] & 1);
  }
}

// canonical codes: next[l] is the first code of length l
static void codes_of(const u32 *lens, u32 n, u32 *codes) {
  u32 cnt[16], next[16], code = 0;
  memset(cnt, 0, sizeof cnt);
  for (u32 i = 0; i < n; i++) cnt[lens[i]]++;
  cnt[0] = 0;
  for (u32 l = 0; l < 15; l++) { code = (code + cnt[l]) << 1; next[l + 1] = code; }
  for (u32 i = 0; i < n; i++) codes[i] = lens[i] ? rev_bits(next[lens[i]]++, lens[i]) : 0;
}

static u32 used(const u32 *lens, u32 n, u32 lo) {
  u32 last = 0;
  for (u32 i = 0; i < n; i++) if (lens[i]) last = i + 1;
  return last < lo ? lo : last;
}

// the run-length coding of the lengths: 16 repeats the previous 3-6
// times, 17 gives 3-10 zeros, 18 11-138 zeros
typedef struct { Tok *t; size_t n; u32 fc[19]; } Rle;

static void rpush(Rle *r, u32 sym, u32 ex, u32 eb) {
  Tok t = { sym, ex, eb, 0, 0, 0 };
  r->t[r->n++] = t;
  r->fc[sym]++;
}

static void rle(Rle *r, const u32 *all, u32 total) {
  for (u32 i = 0; i < total;) {
    u32 l = all[i], run = 1;
    while (i + run < total && all[i + run] == l) run++;
    i += run;
    if (l == 0) {
      for (;;) {
        if (run >= 11) { u32 m = run > 138 ? 138 : run; rpush(r, 18, m - 11, 7); run -= m; }
        else if (run >= 3) { rpush(r, 17, run - 3, 3); run = 0; }
        else if (run >= 1) { rpush(r, 0, 0, 0); run -= 1; }
        else break;
      }
    } else {
      rpush(r, l, 0, 0);
      run -= 1;
      for (;;) {
        if (run >= 3) { u32 m = run > 6 ? 6 : run; rpush(r, 16, m - 3, 2); run -= m; }
        else if (run >= 1) { rpush(r, l, 0, 0); run -= 1; }
        else break;
      }
    }
  }
}

static void bw_align(Bw *w) { bw_put(w, 0, (8 - w->cnt % 8) % 8); bw_flush(w); }

// the bytes [start, start+cov) as stored blocks of up to 65535 bytes,
// the final flag on the last when final; a size that is a multiple of
// 65535 gets an empty last block
static void stored_out(Bw *w, const u8 *p, u32 start, u32 cov, int final) {
  u32 count = cov / 65535 + 1;
  for (u32 k = 0; k < count; k++) {
    u32 at = k * 65535, len = cov - at > 65535 ? 65535 : cov - at;
    bw_put(w, final && k + 1 == count, 1);
    bw_put(w, 0, 2);
    bw_align(w);
    buf_push(&w->out, len & 255); buf_push(&w->out, len >> 8);
    buf_push(&w->out, (len ^ 65535) & 255); buf_push(&w->out, (len ^ 65535) >> 8);
    buf_append(&w->out, p + start + at, len);
  }
}

static void emit_tok(Bw *w, const Tok *t, const u32 *lc, const u32 *ll, const u32 *dc, const u32 *dl) {
  bw_code(w, lc[t->sym], ll[t->sym]);
  bw_put(w, t->ex, t->eb);
  if (t->sym >= 257) { bw_code(w, dc[t->ds], dl[t->ds]); bw_put(w, t->dx, t->db); }
}

// a block: the tables from the counts, the run-length coded lengths,
// and the choice: stored when its bytes cost less than the coded block
static void block_out(Lz *z, Bw *w, int final) {
  u32 ll[512], dl[32], all[512], lc[512], dc[32], cl[19], clc[19];
  u32 start = z->i - z->cov, cov = z->cov;
  if (z->ntok * 100 > cov * 99) {
    stored_out(w, z->inp, start, cov, final);
    goto reset;
  }
  z->fl[256]++;
  two_live(z->fl, 286);
  huff_lens(z->fl, 286, 15, ll);
  two_live(z->fd, 30);
  huff_lens(z->fd, 30, 15, dl);
  u32 hl = used(ll, 286, 257), hd = used(dl, 30, 1);
  memcpy(all, ll, hl * sizeof(u32));
  memcpy(all + hl, dl, hd * sizeof(u32));
  Rle r;
  memset(&r, 0, sizeof r);
  r.t = malloc((hl + hd) * sizeof(Tok));
  if (!r.t) oom();
  rle(&r, all, hl + hd);
  two_live(r.fc, 19);
  huff_lens(r.fc, 19, 7, cl);
  u32 hc = 0;
  for (u32 k = 0; k < 19; k++) if (cl[cl_order[k]]) hc = k + 1;
  if (hc < 4) hc = 4;
  u32 dyn = 17 + 3 * hc + ll[256];
  for (size_t k = 0; k < r.n; k++) dyn += cl[r.t[k].sym] + r.t[k].eb;
  for (size_t k = 0; k < z->ntok; k++) {
    const Tok *t = &z->toks[k];
    dyn += ll[t->sym] + t->eb + (t->sym >= 257 ? dl[t->ds] + t->db : 0);
  }
  if (8 * cov + 40 * (cov / 65535 + 1) + 8 < dyn) {
    stored_out(w, z->inp, start, cov, final);
  } else {
    codes_of(ll, 286, lc);
    codes_of(dl, 30, dc);
    codes_of(cl, 19, clc);
    bw_put(w, final, 1);
    bw_put(w, 2, 2);
    bw_put(w, hl - 257, 5);
    bw_put(w, hd - 1, 5);
    bw_put(w, hc - 4, 4);
    for (u32 k = 0; k < hc; k++) bw_put(w, cl[cl_order[k]], 3);
    for (size_t k = 0; k < r.n; k++) { bw_code(w, clc[r.t[k].sym], cl[r.t[k].sym]); bw_put(w, r.t[k].ex, r.t[k].eb); }
    for (size_t k = 0; k < z->ntok; k++) emit_tok(w, &z->toks[k], lc, ll, dc, dl);
    bw_code(w, lc[256], ll[256]);
  }
  free(r.t);
reset:
  z->ntok = 0; z->cov = 0;
  memset(z->fl, 0, sizeof z->fl);
  memset(z->fd, 0, sizeof z->fd);
  memset(z->ob, 0, sizeof z->ob); z->snap = 0;
  z->stop = z->done;
}

// Chunks
// ------
// Match Bend's 248 KiB payload and 32 KiB dictionary.
enum { CHUNK = 248 * 1024 };
typedef struct { u8 *p; u32 n, d; int last, level; Buf out; } Chunk;

// Reflected IEEE CRC polynomial, most significant bit represents one.
static u32 crc_mul(u32 a, u32 b) {
  u32 p = 0;
  for (; a; a <<= 1) {
    if (a >> 31) p ^= b;
    b = (b >> 1) ^ ((b & 1) * 0xEDB88320u);
  }
  return p;
}

static u32 crc_shift(u32 n) {
  u32 p = 1u << 31, q = 1u << 23; // 1 and x^8
  for (; n; n >>= 1) {
    if (n & 1) p = crc_mul(p, q);
    q = crc_mul(q, q);
  }
  return p;
}

static void chunk_run(Chunk *c, Lz *z) {
  memset(z->hd, 0, sizeof z->hd);
  memset(z->h3t, 0, sizeof z->h3t);
  // Only positions inserted since clearing the heads can reach prev.
  // block_out resets token counts and frequencies after the last block.
  z->inp = c->p; z->n = c->n;
  for (u32 j = 0; j < c->d; j++) ins_at(z, j);
  z->i = c->d; z->done = c->d >= c->n; z->stop = z->done;
  Bw w = { c->out, 0, 0 };
  Cf cf = cf_of(c->level);
  z->slow = cf.slow;
  for (int fin = 0; !fin;) {
    lz_block(z, cf);
    block_out(z, &w, z->done && c->last);
    fin = z->done;
  }
  if (!c->last) {
    bw_put(&w, 0, 1); bw_put(&w, 0, 2); bw_align(&w);
    buf_push(&w.out, 0); buf_push(&w.out, 0); buf_push(&w.out, 255); buf_push(&w.out, 255);
  }
  bw_fin(&w);
  c->out = w.out;
}

static void write_bytes(FILE *out, const u8 *p, size_t n) {
  if (fwrite(p, 1, n, out) != n) die("write", strerror(errno));
}

// One contiguous batch with shared dictionaries. Leaves own their encoded
// bytes. The last child to arrive reduces the pair, preserving stream order.
#ifndef TAR_BATCH_CHUNKS
#define TAR_BATCH_CHUNKS 60
#endif
#ifndef TAR_PAR_CRC
#define TAR_PAR_CRC 0
#endif
typedef struct Node {
  struct Node *parent, *left, *right;
  u32 crc, shift;
  int waiting;
} Node;

typedef struct {
  FILE *out;
  int level, stop, complete, parallel_crc;
  u32 crc, size, shift, cap, used, threads, limit, next, count, dict;
  u8 *data;
  Lz *scratch;
  Chunk chunks[TAR_BATCH_CHUNKS];
  Node nodes[2 * TAR_BATCH_CHUNKS];
  pthread_t ids[TAR_BATCH_CHUNKS];
  pthread_mutex_t lock;
  pthread_cond_t work, done;
} Stream;

static Node *build_tree(Stream *s, u32 count) {
  Node *row[TAR_BATCH_CHUNKS];
  for (u32 i = 0; i < count; i++) {
    row[i] = &s->nodes[i];
    *row[i] = (Node){0};
  }
  u32 next = count;
  while (count > 1) {
    u32 out = 0;
    for (u32 i = 0; i + 1 < count; i += 2) {
      Node *p = &s->nodes[next++];
      *p = (Node){.left = row[i], .right = row[i+1], .waiting = 2};
      p->left->parent = p->right->parent = p;
      row[out++] = p;
    }
    if (count & 1) row[out++] = row[count-1];
    count = out;
  }
  return row[0];
}

// Called with lock held. No batch storage is reused until the root is done.
static void take_chunk(Stream *s, Lz **scratch) {
  u32 i = s->next++;
  Chunk *c = &s->chunks[i];
  Node *node = &s->nodes[i];
  pthread_mutex_unlock(&s->lock);
  if (!*scratch && !(*scratch = calloc(1, sizeof(Lz)))) oom();
  if (s->parallel_crc) {
    u32 n = c->n - c->d;
    node->crc = chunk_crc(c->p + c->d, n);
    node->shift = n == CHUNK ? s->shift : crc_shift(n);
  }
  chunk_run(c, *scratch);
  pthread_mutex_lock(&s->lock);
  while (node->parent) {
    node = node->parent;
    if (--node->waiting) return;
    if (s->parallel_crc) {
      node->crc = crc_mul(node->right->shift, node->left->crc) ^ node->right->crc;
      node->shift = crc_mul(node->left->shift, node->right->shift);
    }
  }
  s->complete = 1;
  pthread_cond_signal(&s->done);
}

static void *worker(void *arg) {
  Stream *s = arg;
  Lz *scratch = NULL;
  pthread_mutex_lock(&s->lock);
  while (!s->stop) {
    if (s->next < s->count) take_chunk(s, &scratch);
    else pthread_cond_wait(&s->work, &s->lock);
  }
  pthread_mutex_unlock(&s->lock);
  free(scratch);
  return NULL;
}

static u32 worker_limit(void) {
  long cpus = sysconf(_SC_NPROCESSORS_ONLN);
  u32 workers = cpus < 1 ? 1 : (u32)cpus;
  const char *threads = getenv("TAR_C_THREADS");
  if (threads && *threads) {
    char *end;
    long limit = strtol(threads, &end, 10);
    if (*end || limit < 1 || limit > 256) die("TAR_C_THREADS", "expected 1 to 256");
    workers = (u32)limit;
  }
  return workers;
}

static void stream_open(Stream *s, const char *path, int level) {
  s->level = level;
  s->limit = worker_limit();
  s->out = !strcmp(path, "-") ? stdout : fopen(path, "wb");
  if (!s->out) die(path, strerror(errno));
  s->cap = CHUNK * (4 * s->limit > TAR_BATCH_CHUNKS ? TAR_BATCH_CHUNKS : 4 * s->limit);
  u8 *base = malloc(32768 + s->cap + 8);
  if (!base) oom();
  s->data = base + 32768;
  if (level < 0) return;
  pthread_mutex_init(&s->lock, NULL);
  pthread_cond_init(&s->work, NULL);
  pthread_cond_init(&s->done, NULL);
  s->shift = crc_shift(CHUNK);
  u8 head[] = {31, 139, 8, 0, 0, 0, 0, 0, level == 9 ? 2 : level == 1 ? 4 : 0, 3};
  write_bytes(s->out, head, sizeof head);
}

static void compress_batch(Stream *s, int last) {
  u32 count = s->used ? (s->used + CHUNK - 1) / CHUNK : 1;
  Node *root = build_tree(s, count);
  for (u32 i = 0; i < count; i++) {
    Chunk *c = &s->chunks[i];
    u32 start = i * CHUNK, n = s->used - start;
    c->d = i ? 32768 : s->dict;
    c->p = s->data + start - c->d;
    c->n = c->d + (n > CHUNK ? CHUNK : n);
    c->last = last && i + 1 == count;
    c->level = s->level;
    c->out.n = 0;
  }
  while (s->threads + 1 < count && s->threads + 1 < s->limit) {
    if (pthread_create(&s->ids[s->threads], NULL, worker, s)) break;
    s->threads++;
  }
  pthread_mutex_lock(&s->lock);
  s->next = s->complete = 0;
  s->count = count;
  pthread_cond_broadcast(&s->work);
  while (s->next < count) take_chunk(s, &s->scratch);
  while (!s->complete) pthread_cond_wait(&s->done, &s->lock);
  pthread_mutex_unlock(&s->lock);
  if (s->parallel_crc) s->crc = crc_mul(root->shift, s->crc) ^ root->crc;
  for (u32 i = 0; i < count; i++) {
    Buf b = s->chunks[i].out;
    write_bytes(s->out, b.p, b.n);
  }
}

static void flush_batch(Stream *s, int last) {
  u32 n = s->used;
  if (s->level < 0) {
    write_bytes(s->out, s->data, n);
    s->used = 0;
    return;
  }
  s->parallel_crc = TAR_PAR_CRC && s->level > 0 && n > CHUNK;
  if (!s->parallel_crc) s->crc = ~crc_update(~s->crc, s->data, n);
  s->size += n;
  if (s->level) {
    memset(s->data + n, 0, 8);
    compress_batch(s, last);
    if (!last) {
      s->dict = n < 32768 ? n : 32768;
      memcpy(s->data - s->dict, s->data + n - s->dict, s->dict);
    }
  } else {
    for (u32 i = 0; i <= n; i += 65535) {
      u32 len = n - i < 65535 ? n - i : 65535;
      u8 head[] = {last && len < 65535, len, len >> 8, ~len, ~len >> 8};
      write_bytes(s->out, head, sizeof head);
      write_bytes(s->out, s->data + i, len);
    }
  }
  s->used = 0;
}

static void feed(Stream *s, const u8 *p, size_t n) {
  while (n) {
    if (s->used == s->cap) flush_batch(s, 0);
    size_t room = s->cap - s->used;
    size_t k = n < room ? n : room;
    memcpy(s->data + s->used, p, k);
    s->used += k; p += k; n -= k;
  }
}

static void stream_close(Stream *s) {
  flush_batch(s, 1);
  if (s->level >= 0) {
    pthread_mutex_lock(&s->lock);
    s->stop = 1;
    pthread_cond_broadcast(&s->work);
    pthread_mutex_unlock(&s->lock);
    for (u32 i = 0; i < s->threads; i++) pthread_join(s->ids[i], NULL);
    pthread_mutex_destroy(&s->lock);
    pthread_cond_destroy(&s->work);
    pthread_cond_destroy(&s->done);
    for (u32 i = 0; i < TAR_BATCH_CHUNKS; i++) free(s->chunks[i].out.p);
    free(s->scratch);
    u32 c = s->crc, n = s->size;
    u8 tail[] = {c, c >> 8, c >> 16, c >> 24, n, n >> 8, n >> 16, n >> 24};
    write_bytes(s->out, tail, sizeof tail);
  }
  free(s->data - 32768);
  if (fclose(s->out)) die("write", strerror(errno));
}

// Command line
// ------------
// mode 0 none, 1 create, 2 extract, 3 list, 4 bad

typedef struct { int mode, gz, verbose, level; const char *file; } Opts;

static void usage(void) {
  fprintf(stderr, "usage: tar -{c|x|t}[zv0-9]f FILE [files..]   (or TAR_ARGS=\"...\" tar)\n");
  exit(1);
}

static int parse(int argc, char **argv, Opts *o, int *first_member) {
  memset(o, 0, sizeof *o);
  o->level = 6;
  if (argc < 1) { o->mode = 4; return 0; }
  const char *s = argv[0];
  if (*s == '-') s++;
  int wants = 0;
  for (; *s; s++) {
    switch (*s) {
      case 'c': o->mode = 1; break;
      case 'x': o->mode = 2; break;
      case 't': o->mode = 3; break;
      case 'z': o->gz = 1; break;
      case 'v': o->verbose = 1; break;
      case 'f': wants = 1; break;
      default:
        if (*s >= '0' && *s <= '9') o->level = *s - '0'; else o->mode = 4;
    }
  }
  int k = 1;
  if (wants) {
    if (k >= argc) { o->mode = 4; return 0; }
    o->file = argv[k++];
  }
  *first_member = k;
  return o->file != NULL;
}

// Tar creation
// ------------

typedef struct {
  const char *path, *link, *user, *group;
  mode_t type, mode;
  u32 uid, gid, maj, min;
  int hard;
  struct timespec time;
} Member;

typedef struct Link {
  dev_t dev;
  ino_t ino;
  struct Link *next;
  char name[];
} Link;

typedef struct {
  Stream *out;
  struct stat dest;
  int verbose, error;
  uint64_t bytes;
  Link *links[1024];
  u8 data[65537];
  char name[65538];
} Tree;

static void emit(Tree *t, const void *data, size_t n) {
  feed(t->out, data, n);
  t->bytes += n;
}

static const u8 zeros[10240];

static const char *hard_target(Tree *t, const struct stat *st, int remember) {
  if (st->st_nlink < 2 || S_ISDIR(st->st_mode)) return NULL;
  Link **head = &t->links[(st->st_ino ^ st->st_dev) % 1024];
  for (Link *p = *head; p; p = p->next)
    if (p->dev == st->st_dev && p->ino == st->st_ino) return p->name;
  if (!remember) return NULL;
  Link *p = malloc(sizeof *p + strlen(t->name) + 1);
  if (!p) oom();
  p->dev = st->st_dev;
  p->ino = st->st_ino;
  strcpy(p->name, t->name);
  p->next = *head;
  *head = p;
  return NULL;
}

// Ustar field encodings and pax record order follow bend2-libs/ustar/hdr.bend.
static void octal(u8 *p, int n, uint64_t v) {
  while (n) { p[--n] = '0' + (v & 7); v >>= 3; }
}

static void base256(u8 *p, int n, uint64_t v, int negative) {
  memset(p, negative ? 255 : 0, n);
  for (int i = 0; i < 8; i++) { p[--n] = v; v >>= 8; }
  p[0] |= 128;
}

static void id_field(u8 *p, u32 v, int strict) {
  if (strict && v > 0777777) v = 0777777;
  if (v <= 0777777) { octal(p, 6, v); p[6] = ' '; }
  else if (v < 1u << 21) octal(p, 7, v);
  else if (v < 1u << 24) octal(p, 8, v);
  else base256(p, 8, v, 0);
}

static int nonascii(const char *s) {
  while (*s) if ((u8)*s++ >= 128) return 1;
  return 0;
}

static int utf8_valid(const char *s) {
  const u8 *p = (const u8 *)s;
  while (*p) {
    u8 c = *p++;
    if (c < 128) continue;
    if (c < 0xc2 || c > 0xf4) return 0;
    if ((c == 0xe0 && *p < 0xa0) || (c == 0xed && *p > 0x9f) ||
        (c == 0xf0 && *p < 0x90) || (c == 0xf4 && *p > 0x8f)) return 0;
    int n = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
    while (n--) if ((*p++ & 0xc0) != 0x80) return 0;
  }
  return 1;
}

static void record(Buf *b, const char *key, const char *value) {
  size_t body = 3 + strlen(key) + strlen(value);
  size_t len = body + 1;
  for (size_t threshold = 10; len >= threshold; threshold *= 10) len++;
  buf_reserve(b, b->n + len + 1);
  snprintf((char *)b->p + b->n, len + 1, "%zu %s=%s\n", len, key, value);
  b->n += len;
}

static void numeric_record(Buf *b, const char *key, uint64_t v) {
  char text[32];
  snprintf(text, sizeof text, "%llu", (unsigned long long)v);
  record(b, key, text);
}

// Return the offset of the name after the prefix, or -1 if it cannot fit.
static int split_name(const char *s) {
  size_t n = strlen(s);
  if (n <= 100) return 0;
  if (n > 256) return -1;
  const char *p = strchr(s + (n == 101 ? 1 : n - 101), '/');
  return p && p[1] && p - s <= 155 ? (int)(p - s + 1) : -1;
}

static size_t trim_dir(const char *s, size_t n) {
  while (n) {
    if (s[n-1] == '/') n--;
    else if (n >= 2 && s[n-1] == '.' && s[n-2] == '/') n -= 2;
    else break;
  }
  return n;
}

// Keep whole directory components in the prefix and fit the basename
// in the remaining suffix budget. The pax record holds the full path.
static void short_name(char *out, const char *s, int extended) {
  size_t n = strlen(s), end = trim_dir(s, n);
  if (!extended && n < 100) { strcpy(out, s); return; }
  if (extended && !end) { strcpy(out, "/PaxHeader/rootdir"); return; }
  if (extended && end == 1 && *s == '.') { strcpy(out, "PaxHeader/currentdir"); return; }
  int slash = !extended && n != end;
  size_t start = end;
  while (start && s[start-1] != '/') start--;
  size_t budget = 98 - slash - (extended ? 11 : 0);
  size_t suffix = end - start < budget ? end - start : budget;
  size_t prefix = 0, keep = 0;
  for (size_t i = 0; i < start && i <= 155; i++)
    if (s[i] == '/') prefix = i + 1;
  keep = prefix;
  for (size_t i = prefix; i < start && i <= prefix + budget - suffix; i++)
    if (s[i] == '/') keep = i + 1;
  snprintf(out, 258, "%.*s%s%.*s%s", (int)keep, s, extended ? "PaxHeader/" : "",
           (int)suffix, s + start, slash ? "/" : "");
}

static char kind(const Member *m) {
  if (m->hard) return '1';
  switch (m->type) {
    case S_IFLNK: return '2';
    case S_IFCHR: return '3';
    case S_IFBLK: return '4';
    case S_IFDIR: return '5';
    case S_IFIFO: return '6';
    default: return '0';
  }
}

static void header(Tree *t, const Member *m, const char *name, uint64_t size, int x) {
  u8 h[512] = {0};
  int off = split_name(name);
  if (off < 0) die(name, "cannot split ustar name");
  if (x && !strncmp(name + off, "\037\213", 2)) {
    if (strlen(name) <= 98) snprintf((char *)h, 101, "./%s", name);
    else strcpy((char *)h, "./PaxHeader/gzip-magic");
  } else {
    memcpy(h, name + off, strlen(name + off));
    if (off) memcpy(h + 345, name, off - 1);
  }
  id_field(h + 100, m->mode & (x ? 0777 : 07777), x);
  id_field(h + 108, m->uid, x);
  id_field(h + 116, m->gid, x);
  if (size < 1ull << 33) { octal(h + 124, 11, size); h[135] = ' '; }
  else if (size < 1ull << 36) octal(h + 124, 12, size);
  else base256(h + 124, 12, size, 0);
  int64_t sec = m->time.tv_sec;
  if (x && sec < 0) sec = 0;
  if (x && sec >= 1ll << 33) sec = (1ll << 33) - 1;
  if ((uint64_t)sec < 1ull << 33) octal(h + 136, 11, sec);
  else base256(h + 136, 11, sec, sec < 0);
  h[147] = ' ';
  memset(h + 148, ' ', 8);
  h[156] = x ? 'x' : kind(m);
  const char *link = x ? "" : m->link;
  if (strlen(link) > 100) link = m->hard ? "././@LongHardLink" : "././@LongSymLink";
  memcpy(h + 157, link, strlen(link));
  memcpy(h + 257, "ustar\00000", 8);
  memcpy(h + 265, m->user, strnlen(m->user, 32));
  memcpy(h + 297, m->group, strnlen(m->group, 32));
  id_field(h + 329, x ? 0 : m->maj, x);
  id_field(h + 337, x ? 0 : m->min, x);
  u32 sum = 0;
  for (size_t i = 0; i < sizeof h; i++) sum += h[i];
  octal(h + 148, 6, sum);
  h[154] = 0;
  emit(t, h, sizeof h);
}

static void write_member(Tree *t, const Member *m, uint64_t size) {
  Buf b = {0};
  int extended = nonascii(m->path) || split_name(m->path) < 0;
  if (!utf8_valid(m->path) || !utf8_valid(m->link) || !utf8_valid(m->user) ||
      !utf8_valid(m->group)) record(&b, "hdrcharset", "BINARY");
  if (extended) record(&b, "path", m->path);
  if (strlen(m->link) > 100 || nonascii(m->link)) record(&b, "linkpath", m->link);
  if (m->gid > 0777777) numeric_record(&b, "gid", m->gid);
  if (strlen(m->group) > 31 || nonascii(m->group)) record(&b, "gname", m->group);
  if (m->uid > 0777777) numeric_record(&b, "uid", m->uid);
  if (strlen(m->user) > 31 || nonascii(m->user)) record(&b, "uname", m->user);
  if (m->maj > 0777777) numeric_record(&b, "SCHILY.devmajor", m->maj);
  if (m->min > 0777777) numeric_record(&b, "SCHILY.devminor", m->min);
  if ((uint64_t)m->time.tv_sec >= 1ull << 33 || (b.n && m->time.tv_nsec)) {
    char text[48];
    int n = snprintf(text, sizeof text, "%lld.%09ld", (long long)m->time.tv_sec, m->time.tv_nsec);
    while (text[n-1] == '0') n--;
    if (text[n-1] == '.') n--;
    text[n] = 0;
    record(&b, "mtime", text);
  }
  if (size >= 1ull << 33) numeric_record(&b, "size", size);
  size_t head = 512 + (b.n ? 512 + ((b.n + 511) & ~(size_t)511) : 0);
  Stream *s = t->out;
  if (s->used && head > s->cap - s->used) flush_batch(s, 0);
  char name[258];
  if (b.n) {
    short_name(name, m->path, 1);
    header(t, m, name, b.n, 1);
    emit(t, b.p, b.n);
    emit(t, zeros, -b.n & 511);
    free(b.p);
  }
  if (extended) short_name(name, m->path, 0);
  header(t, m, extended ? name : m->path, size, 0);
}

static int name_cmp(const void *a, const void *b) {
  return strcmp(*(const char *const *)a, *(const char *const *)b);
}

// Failures before a header is committed can skip the member and still
// leave a complete archive. Payload failures after that remain fatal.
static void skip_input(Tree *tree) {
  fprintf(stderr, "tar: %s: %s\n", tree->name, strerror(errno));
  tree->error = 2;
}

// Visit a directory's children immediately after its header. GNU tar
// restores directory times as soon as the stream leaves that subtree.
static void visit(Tree *tree, int parent, const char *leaf) {
  struct stat st;
  char *path = tree->name;
  if (fstatat(parent, leaf, &st, AT_SYMLINK_NOFOLLOW)) { skip_input(tree); return; }
  if (tree->dest.st_dev == st.st_dev && tree->dest.st_ino == st.st_ino) return;
  if (S_ISSOCK(st.st_mode)) {
    fprintf(stderr, "tar: %s: socket ignored\n", path);
    return;
  }
  size_t path_len = strlen(path);
  if (S_ISDIR(st.st_mode) && path_len && path[path_len-1] != '/') {
    if (path_len == 65536) die(path, "a name longer than 65536 bytes");
    strcpy(path + path_len, "/");
  }
  const char *hard = hard_target(tree, &st, 0);
  const char *link = hard ? hard : "";
  if (S_ISLNK(st.st_mode) && !hard) {
    ssize_t n = readlinkat(parent, leaf, (char *)tree->data, sizeof tree->data - 1);
    if (n < 0) { skip_input(tree); return; }
    tree->data[n] = 0;
    link = (char *)tree->data;
  }
  struct passwd *pw = getpwuid(st.st_uid);
  struct group *gr = getgrgid(st.st_gid);
  Member m = {.path = path, .type = st.st_mode & S_IFMT, .mode = st.st_mode & 07777,
              .uid = st.st_uid, .gid = st.st_gid, .link = link, .hard = hard != NULL,
              .user = pw ? pw->pw_name : "", .group = gr ? gr->gr_name : ""};
#ifdef __APPLE__
  m.time = st.st_mtimespec;
#else
  m.time = st.st_mtim;
#endif
  if (!hard && (S_ISBLK(st.st_mode) || S_ISCHR(st.st_mode))) {
    m.maj = major(st.st_rdev);
    m.min = minor(st.st_rdev);
  }
  uint64_t size = S_ISREG(st.st_mode) && !hard ? st.st_size : 0;
  int fd = -1;
  DIR *dir = NULL;
  if (size || S_ISDIR(st.st_mode)) {
    int flags = O_RDONLY | O_NOFOLLOW | (S_ISDIR(st.st_mode) ? O_DIRECTORY : O_NONBLOCK);
    fd = openat(parent, leaf, flags);
    if (fd < 0) { skip_input(tree); return; }
    struct stat now;
    if (fstat(fd, &now) || now.st_dev != st.st_dev || now.st_ino != st.st_ino)
      die(path, "file changed while opening");
    if (S_ISDIR(st.st_mode) && !(dir = fdopendir(fd))) {
      skip_input(tree);
      close(fd);
      return;
    }
  }
  if (!hard) hard_target(tree, &st, 1);
  if (tree->verbose) fprintf(stderr, "a %s\n", path);
  write_member(tree, &m, size);
  path[path_len] = 0;
  uint64_t left = size;
  if (left > 0) {
    while (left) {
      Stream *s = tree->out;
      if (s->used == s->cap) flush_batch(s, 0);
      size_t room = s->cap - s->used;
      size_t want = left > room ? room : (size_t)left;
      ssize_t n = pread(fd, s->data + s->used, want, size - left);
      if (n < 0 && errno == EINTR) continue;
      if (n < 0) die(path, strerror(errno));
      if (!n) die(path, "file shrank while reading");
      s->used += n;
      tree->bytes += n;
      left -= n;
    }
    close(fd);
  }
  emit(tree, zeros, -size & 511);
  if (!dir) return;
  size_t count = 0, cap = 0;
  char **names = NULL;
  size_t end = strlen(path);
  for (;;) {
    errno = 0;
    struct dirent *child = readdir(dir);
    if (!child) {
      if (errno) die(path, strerror(errno));
      break;
    }
    const char *name = child->d_name;
    if (!strcmp(name, ".") || !strcmp(name, "..")) continue;
    if (count == cap) {
      cap = cap ? cap * 2 : 32;
      names = realloc(names, cap * sizeof *names);
      if (!names) oom();
    }
    names[count] = strdup(name);
    if (!names[count++]) oom();
  }
  if (count > 1) qsort(names, count, sizeof *names, name_cmp);
  for (size_t i = 0; i < count; i++) {
    char *name = names[i];
    size_t off = end + (end && path[end - 1] != '/');
    if (off + strlen(name) >= sizeof tree->name) die(path, "a name longer than 65536 bytes");
    if (off > end) path[end] = '/';
    strcpy(path + off, name);
    visit(tree, fd, name);
    free(name);
    path[end] = 0;
  }
  free(names);
  closedir(dir);
}

static int create(const Opts *o, char **paths, int count) {
  // Reject an explicitly named input alias before fopen can truncate it.
  struct stat existing;
  int named = strcmp(o->file, "-") != 0;
  if (named && stat(o->file, &existing)) {
    if (errno != ENOENT) die(o->file, strerror(errno));
  } else if (named) {
    for (int i = 0; i < count; i++) {
      struct stat input;
      if (!lstat(paths[i], &input) && input.st_dev == existing.st_dev &&
          input.st_ino == existing.st_ino) die(paths[i], "also the output archive");
    }
  }
  Stream stream = {0};
  stream_open(&stream, o->file, o->gz ? o->level : -1);
  struct stat dest;
  if (fstat(fileno(stream.out), &dest)) die(o->file, strerror(errno));
  int warned = 0;
  Tree tree = {.out = &stream, .dest = dest, .verbose = o->verbose};
  for (int i = 0; i < count; i++) {
    const char *name = paths[i];
    if (*name == '/' && !warned++) fprintf(stderr, "tar: Removing leading '/' from member names\n");
    while (*name == '/') name++;
    if (!*name) name = ".";
    size_t len = strlen(name);
    while (len && name[len-1] == '/') len--;
    if (len > 65536) die("tar", "a name longer than 65536 bytes");
    memcpy(tree.name, name, len);
    tree.name[len] = 0;
    visit(&tree, AT_FDCWD, paths[i]);
  }
  for (size_t i = 0; i < sizeof tree.links / sizeof *tree.links; i++) {
    Link *p = tree.links[i];
    while (p) { Link *next = p->next; free(p); p = next; }
  }
  emit(&tree, zeros, 1024);
  if (stream.out == stdout && !o->gz && tree.bytes % sizeof zeros)
    emit(&tree, zeros, sizeof zeros - tree.bytes % sizeof zeros);
  stream_close(&stream);
  return tree.error;
}

// Match gzip-frame/reader.bend and deflate/window.bend. A refill keeps
// the last 32 KiB of output as history for the next slice of matches.
enum { WINDOW = 1 << 20, HISTORY = 32768, MAX_MATCH = 258 };
typedef struct { u32 count[16], symbol[288], fast[512]; } Codes;
typedef struct {
  FILE *file;
  u8 *input, *data;
  size_t next, limit;
  size_t pos, end, history;
  off_t seek_end;
  int gzip, last;
  enum { HEADER, BLOCK, STORED, HUFFMAN, TRAILER, FINISHED } state;
  u32 bits, used, left, crc, size;
  Codes lit, dist;
  const char *error;
  jmp_buf failed;
} Reader;

// Unwind only the current refill. The caller must receive any prefix
// already decoded before seeing a damaged stream or a late CRC error.
static _Noreturn void bad_gzip(Reader *r, const char *error) {
  r->error = error;
  longjmp(r->failed, 1);
}

static void refill(Reader *r) {
  size_t keep = r->limit - r->next;
  if (keep) memmove(r->input, r->input + r->next, keep);
  r->next = 0;
  r->limit = keep + fread(r->input + keep, 1, WINDOW - keep, r->file);
  if (ferror(r->file)) die("read", strerror(errno));
}

static u32 byte_in(Reader *r) {
  if (r->next == r->limit) {
    refill(r);
    if (!r->limit) bad_gzip(r, "bad gzip data");
  }
  return r->input[r->next++];
}

// br_ready refills to 25..32 bits on a miss. br_readyx reads only the
// requested bytes at stored-block and gzip framing boundaries.
static void ready(Reader *r, unsigned n, int exact) {
  if (r->used >= n) return;
  do {
    r->bits |= byte_in(r) << r->used;
    r->used += 8;
  } while (r->used < (exact ? n : 25));
}

static u32 take_bits(Reader *r, unsigned n) {
  u32 v = r->bits & ((1u << n) - 1);
  r->bits >>= n;
  r->used -= n;
  return v;
}

static u32 bits(Reader *r, unsigned n) {
  ready(r, n, 0);
  return take_bits(r, n);
}

static u32 exact_bits(Reader *r, unsigned n) {
  ready(r, n, 1);
  return take_bits(r, n);
}

// Prefix lookup can prefetch whole bytes of the next stored block or
// trailer. Drop only the alignment padding and read those bytes first.
static u32 little32(Reader *r) {
  u32 v = 0;
  for (int i = 0; i < 32; i += 8) v |= exact_bits(r, 8) << i;
  return v;
}

static u32 header_byte(Reader *r) {
  u32 b = byte_in(r);
  r->crc = crc_tab[0][(r->crc ^ b) & 255] ^ (r->crc >> 8);
  return b;
}

static void gzip_header(Reader *r) {
  if (r->next == r->limit) refill(r);
  if (!r->limit) { r->state = FINISHED; return; }
  if (byte_in(r) != 31 || byte_in(r) != 139) bad_gzip(r, "bad gzip data");
  r->crc = crc_update(~0u, (const u8 *)"\037\213", 2);
  if (header_byte(r) != 8) bad_gzip(r, "bad gzip data");
  u32 flags = header_byte(r);
  if (flags & 224) bad_gzip(r, "bad gzip data");
  for (int i = 0; i < 6; i++) header_byte(r);
  if (flags & 4) {
    u32 n = header_byte(r);
    n |= header_byte(r) << 8;
    while (n--) header_byte(r);
  }
  if (flags & 8) while (header_byte(r)) {}
  if (flags & 16) while (header_byte(r)) {}
  if ((flags & 2) && exact_bits(r, 16) != (~r->crc & 65535)) bad_gzip(r, "bad gzip data");
  r->size = r->history = 0;
  r->crc = ~0u;
  r->state = BLOCK;
}

// Canonical codes, indexed by bit length then symbol order.
static void codes(Reader *r, Codes *c, const u8 *length, u32 n, int complete) {
  u32 offset[16] = {0};
  memset(c->count, 0, sizeof c->count);
  for (u32 i = 0; i < n; i++) c->count[length[i]]++;
  int space = 1;
  for (int i = 1; i <= 15; i++) {
    space = 2 * space - (int)c->count[i];
    if (space < 0) bad_gzip(r, "bad gzip data");
    if (i > 1) offset[i] = offset[i-1] + c->count[i-1];
  }
  if (space && (complete || c->count[0] + c->count[1] != n)) bad_gzip(r, "bad gzip data");
  // Same nine-bit prefix table as Bend's huf_fast_at. The low bits
  // select a replicated short code. Zero means use the canonical walk.
  u32 next[10] = {0};
  for (int i = 2; i <= 9; i++) next[i] = (next[i-1] + c->count[i-1]) << 1;
  memset(c->fast, 0, sizeof c->fast);
  for (u32 i = 0; i < n; i++) {
    u32 len = length[i];
    if (!len) continue;
    c->symbol[offset[len]++] = i;
    if (len <= 9) {
      u32 prefix = rev_bits(next[len]++, len);
      for (u32 j = prefix; j < 512; j += 1u << len) c->fast[j] = len << 16 | i;
    }
  }
}

#if defined(__GNUC__)
__attribute__((always_inline))
#endif
static inline u32 symbol(Reader *r, const Codes *c) {
  ready(r, 15, 0);
  u32 hit = c->fast[r->bits & 511];
  if (hit) {
    r->bits >>= hit >> 16;
    r->used -= hit >> 16;
    return hit & 65535;
  }
  u32 code = 0, base = 0;
  for (int i = 1; i <= 15; i++) {
    code = (code << 1) | take_bits(r, 1);
    if (code < c->count[i]) return c->symbol[base + code];
    code -= c->count[i];
    base += c->count[i];
  }
  bad_gzip(r, "bad gzip data");
}

// Bend's hs_rich: the literal/length and distance tables' entries carry
// what the block loop needs. A fast entry is payload << 4 | length; the
// canonical walk's symbol is mapped to its payload. A literal/length
// payload is the literal, 256 for the end of block, or 4096 | extra << 9 |
// base for a length (8192: no such code); a distance's is base | extra << 16
// (1 << 20: no such code).
static u32 rich(u32 s, int dist) {
  if (dist) return s < 30 ? dist_base[s] | dist_extra[s] << 16 : 1u << 20;
  if (s < 257) return s;
  return s <= 285 ? 4096 | len_extra[s-257] << 9 | len_base[s-257] : 8192;
}

static void make_rich(Codes *c, int dist) {
  for (u32 j = 0; j < 512; j++)
    if (c->fast[j]) c->fast[j] = rich(c->fast[j] & 65535, dist) << 4 | c->fast[j] >> 16;
}

// symbol() over local state, on a rich table: the 9-bit fast table, else
// the canonical walk; the payload
#if defined(__GNUC__)
__attribute__((always_inline))
#endif
static inline u32 rsym_local(const Codes *c, int dist, u32 *bits, u32 *used, int *bad) {
  u32 hit = c->fast[*bits & 511];
  if (hit) { *bits >>= hit & 15; *used -= hit & 15; return hit >> 4; }
  u32 code = 0, base = 0;
  for (int i = 1; i <= 15; i++) {
    code = (code << 1) | (*bits & 1); *bits >>= 1; *used -= 1;
    if (code < c->count[i]) return rich(c->symbol[base + code], dist);
    code -= c->count[i];
    base += c->count[i];
  }
  *bad = 1;
  return 0;
}

static u32 rsymbol(Reader *r, const Codes *c, int dist) {
  ready(r, 15, 0);
  int bad = 0;
  u32 p = rsym_local(c, dist, &r->bits, &r->used, &bad);
  if (bad) bad_gzip(r, "bad gzip data");
  return p;
}

static void begin_block(Reader *r) {
  u32 head = bits(r, 3);
  r->last = head & 1;
  u32 kind = head >> 1;
  if (kind == 3) bad_gzip(r, "bad gzip data");
  if (!kind) {
    take_bits(r, r->used & 7);
    r->left = exact_bits(r, 16);
    if (exact_bits(r, 16) != (65535 ^ r->left)) bad_gzip(r, "bad gzip data");
    r->state = STORED;
    return;
  }
  u8 lengths[320];
  u32 nl = 288, nd = 32;
  if (kind == 1) {
    for (u32 i = 0; i < nl; i++) lengths[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
    memset(lengths + nl, 5, nd);
  } else {
    nl = bits(r, 5) + 257;
    nd = bits(r, 5) + 1;
    if (nl > 286 || nd > 30) bad_gzip(r, "bad gzip data");
    u32 nc = bits(r, 4) + 4;
    u8 cl[19] = {0};
    for (u32 i = 0; i < nc; i++) cl[cl_order[i]] = bits(r, 3);
    Codes repeats;
    codes(r, &repeats, cl, 19, 1);
    for (u32 i = 0; i < nl + nd;) {
      u32 s = symbol(r, &repeats);
      if (s < 16) { lengths[i++] = s; continue; }
      if (!i && s == 16) bad_gzip(r, "bad gzip data");
      u32 count = s == 16 ? bits(r, 2) + 3 : s == 17 ? bits(r, 3) + 3 : bits(r, 7) + 11;
      if (count > nl + nd - i) bad_gzip(r, "bad gzip data");
      memset(lengths + i, s == 16 ? lengths[i-1] : 0, count);
      i += count;
    }
    if (!lengths[256]) bad_gzip(r, "bad gzip data");
  }
  codes(r, &r->lit, lengths, nl, 0);
  codes(r, &r->dist, lengths + nl, nd, 0);
  make_rich(&r->lit, 0);
  make_rich(&r->dist, 1);
  r->state = HUFFMAN;
}

static void decode_token(Reader *r) {
  u32 p = rsymbol(r, &r->lit, 0);
  if (p < 256) { r->data[r->end++] = p; return; }
  if (p == 256) { r->state = r->last ? TRAILER : BLOCK; return; }
  if (p >= 8192) bad_gzip(r, "bad gzip data");
  u32 n = (p & 511) + bits(r, p >> 9 & 7);
  u32 q = rsymbol(r, &r->dist, 1);
  if (q >> 20) bad_gzip(r, "bad gzip data");
  u32 back = (q & 65535) + bits(r, q >> 16);
  if (back > r->history + r->end - r->pos) bad_gzip(r, "bad gzip data");
  // copy_pick: overlapping matches must see each just-written word.
  if (back >= 4) {
    while (n >= 4) {
      memcpy(r->data + r->end, r->data + r->end - back, 4);
      r->end += 4;
      n -= 4;
    }
  }
  while (n--) {
    r->data[r->end] = r->data[r->end - back];
    r->end++;
  }
}

// sl_huf / codes: budget six input bytes and 258 output bytes per
// symbol, then stay in the Huffman loop until the slice or block ends.
static void huffman_slice(Reader *r) {
  if (r->limit - r->next < 22 && !feof(r->file)) refill(r);
  size_t avail = r->limit - r->next;
  if (feof(r->file)) avail += 64; // byte_in still checks every actual read
  size_t count = (WINDOW - r->end) / MAX_MATCH;
  size_t input_count = (avail - 16) / 6;
  if (input_count < count) count = input_count;
  // The same decoder over local state, as Bend passes its reader and
  // window by value (no reloads of r's fields after each output store).
  // It stops 16 input bytes short of the buffered end; decode_token
  // finishes the slice from there.
  const u8 *in = r->input;
  u8 *data = r->data;
  const Codes *lit = &r->lit, *dist = &r->dist;
  size_t next = r->next, limit = r->limit, end = r->end, floor = r->pos - r->history;
  u32 bits = r->bits, used = r->used;
  const char *error = 0;
#define REFILL(need) if (used < (need)) do { bits |= (u32)in[next++] << used; used += 8; } while (used < 25)
#define TAKE(n) (bits >>= (n), used -= (n))
  while (count && limit - next >= 16) {
    count--;
    int bad = 0;
    REFILL(15);
    u32 p = rsym_local(lit, 0, &bits, &used, &bad);
    if (bad) { error = "bad gzip data"; break; }
    if (p < 256) { data[end++] = p; continue; }
    if (p == 256) { r->state = r->last ? TRAILER : BLOCK; break; }
    if (p >= 8192) { error = "bad gzip data"; break; }
    u32 extra = p >> 9 & 7;
    REFILL(extra);
    u32 n = (p & 511) + (bits & ((1u << extra) - 1));
    TAKE(extra);
    REFILL(15);
    u32 q = rsym_local(dist, 1, &bits, &used, &bad);
    if (bad || q >> 20) { error = "bad gzip data"; break; }
    extra = q >> 16;
    REFILL(extra);
    u32 back = (q & 65535) + (bits & ((1u << extra) - 1));
    TAKE(extra);
    if (back > end - floor) { error = "bad gzip data"; break; }
    // copy_pick: overlapping matches must see each just-written word.
    if (back >= 4) for (; n >= 4; n -= 4, end += 4) memcpy(data + end, data + end - back, 4);
    for (; n; n--, end++) data[end] = data[end - back];
  }
#undef REFILL
#undef TAKE
  r->next = next; r->end = end; r->bits = bits; r->used = used;
  if (error) bad_gzip(r, error);
  while (count-- && r->state == HUFFMAN) decode_token(r);
}

static void reader_open(Reader *r, const Opts *o) {
  r->file = strcmp(o->file, "-") ? fopen(o->file, "rb") : stdin;
  if (!r->file) die(o->file, strerror(errno));
  r->data = malloc(WINDOW);
  if (!r->data) oom();
  r->end = fread(r->data, 1, 2, r->file);
  r->gzip = o->gz || (r->end == 2 && r->data[0] == 31 && r->data[1] == 139);
  struct stat st;
  if (!r->gzip && o->mode == 3 && !o->verbose && r->file != stdin &&
      !fstat(fileno(r->file), &st) && S_ISREG(st.st_mode)) r->seek_end = st.st_size;
  if (r->gzip) {
    if (r->end != 2) die("gzip", "bad gzip data");
    r->input = malloc(WINDOW);
    if (!r->input) oom();
    memcpy(r->input, r->data, 2);
    r->limit = 2;
    r->end = 0;
  }
}

static int available(Reader *r) {
  if (r->pos < r->end) return 1;
  if (!r->gzip) {
    r->pos = 0;
    r->end = fread(r->data, 1, WINDOW, r->file);
    if (ferror(r->file)) die("read", strerror(errno));
    return r->end != 0;
  }
  if (r->error) die("gzip", r->error);
  // A tar ending on an exact record boundary can probe EOF twice, once
  // in the header loop and once while draining gzip trailers.
  if (r->state == FINISHED) return 0;
  if (r->history) memmove(r->data, r->data + r->end - r->history, r->history);
  r->pos = r->end = r->history;
  if (setjmp(r->failed)) {
    if (r->end > r->pos) return 1;
    die("gzip", r->error);
  }
  while (r->end <= WINDOW - MAX_MATCH) {
    if (r->state == HEADER) {
      gzip_header(r);
      r->pos = r->end = 0;
    } else if (r->state == BLOCK) {
      if (r->limit - r->next < 1024 && !feof(r->file)) refill(r);
      begin_block(r);
    } else if (r->state == STORED) {
      size_t n = WINDOW - r->end;
      if (n > r->left) n = r->left;
      if (n && r->next == r->limit) refill(r);
      if (n && !r->limit) bad_gzip(r, "bad gzip data");
      if (n > r->limit - r->next) n = r->limit - r->next;
      memcpy(r->data + r->end, r->input + r->next, n);
      r->end += n;
      r->next += n;
      r->left -= n;
      if (!r->left) r->state = r->last ? TRAILER : BLOCK;
    } else if (r->state == HUFFMAN) {
      huffman_slice(r);
    } else if (r->state == TRAILER) {
      if (r->end > r->pos) break;
      take_bits(r, r->used & 7);
      if (little32(r) != ~r->crc) bad_gzip(r, "gzip CRC mismatch");
      if (little32(r) != r->size) bad_gzip(r, "gzip length mismatch");
      r->state = HEADER;
    } else return 0;
  }
  size_t n = r->end - r->pos;
  r->crc = crc_update(r->crc, r->data + r->pos, n);
  r->size += n;
  r->history = r->end < HISTORY ? r->end : HISTORY;
  return 1;
}

// A null destination skips bytes, including arbitrarily large pax comments.
static void consume(Reader *r, void *dst, uint64_t n) {
  u8 *out = dst;
  while (n) {
    if (!available(r)) die("tar", "unexpected end of archive");
    size_t k = r->end - r->pos;
    if (k > n) k = n;
    if (out) { memcpy(out, r->data + r->pos, k); out += k; }
    r->pos += k; n -= k;
  }
}

static uint64_t number(const u8 *p, size_t n) {
  uint64_t v = 0;
  if (*p & 128) {
    for (size_t i = 0; i < n; i++) v = (v << 8) | (i ? p[i] : p[i] & 127);
    return v;
  }
  while (n && (!*p || *p == ' ')) { p++; n--; }
  while (n && *p >= '0' && *p <= '7') { v = v * 8 + *p++ - '0'; n--; }
  return v;
}

enum { PATH, LINK, USER, GROUP, UID, GID, MTIME, SIZE, MAJOR, MINOR, FIELDS };
static const char *keys[] = {"path", "linkpath", "uname", "gname", "uid", "gid",
  "mtime", "size", "SCHILY.devmajor", "SCHILY.devminor"};
typedef struct { char *v[FIELDS]; int invalid; } Fields;

static void clear_fields(Fields *f) {
  for (int i = 0; i < FIELDS; i++) free(f->v[i]);
  memset(f, 0, sizeof *f);
}

static void field(Reader *r, Fields *f, int key, uint64_t len, int gnu) {
  if (len > 65536ull + gnu) die("tar", "a name longer than 65536 bytes");
  char *v = malloc(len + 1);
  if (!v) oom();
  consume(r, v, len);
  // A GNU name ends at its first NUL (the rest is padding), as in Bend's
  // MName/MLink reads; a NUL in a pax value makes the member invalid.
  if (gnu) {
    u8 *z = memchr(v, 0, len);
    if (z) len = z - (u8 *)v;
  }
  if (len > 65536) die("tar", "a name longer than 65536 bytes");
  if (!gnu && memchr(v, 0, len)) f->invalid = 1;
  v[len] = 0;
  free(f->v[key]);
  f->v[key] = v;
}

static void pax(Reader *r, Fields *f, uint64_t left, int global) {
  while (left) {
    uint64_t len = 0, used = 0;
    char c, key[32];
    do {
      if (used == left) die("pax", "short record");
      consume(r, &c, 1); used++;
      if (c == ' ') break;
      if (c < '0' || c > '9' || len > (UINT64_MAX - 9) / 10) die("pax", "bad length");
      len = len * 10 + c - '0';
    } while (1);
    if (len > left || len <= used + 1) die("pax", "bad record");
    size_t k = 0;
    do {
      if (++used >= len) die("pax", "missing value");
      consume(r, &c, 1);
      if (c == '=') break;
      if (k < sizeof key - 1) key[k++] = c;
    } while (1);
    key[k] = 0;
    int i = 0;
    while (i < FIELDS && strcmp(keys[i], key)) i++;
    if (global && (i == PATH || i == LINK || i == SIZE)) i = FIELDS;
    if (i < FIELDS && len > used + 1) field(r, f, i, len - used - 1, 0);
    else consume(r, NULL, len - used - 1);
    consume(r, &c, 1);
    if (c != '\n') die("pax", "bad terminator");
    left -= len;
  }
}

static uint64_t decimal(const char *v) {
  uint64_t n = 0;
  for (; *v; v++) {
    unsigned d = *v - '0';
    if (d > 9 || n > (UINT64_MAX - d) / 10) die("tar", "bad pax size record");
    n = 10 * n + d;
  }
  return n;
}

// The tar and pax strings are borrowed until the next member. Directory
// metadata kept for the final pass gets its own copy of the owner names.
typedef struct { char name[258], link[101], user[33], group[33]; } HeaderText;

static Member member(const u8 *h, Fields *local, Fields *global, HeaderText *text) {
  char *v[FIELDS];
  for (int i = 0; i < FIELDS; i++) v[i] = local->v[i] ? local->v[i] : global->v[i];
  int prefix = !memcmp(h + 257, "ustar", 6) && h[345];
  if (prefix) snprintf(text->name, sizeof text->name, "%.155s/%.100s", h + 345, h);
  else snprintf(text->name, sizeof text->name, "%.100s", h);
  snprintf(text->link, sizeof text->link, "%.100s", h + 157);
  snprintf(text->user, sizeof text->user, "%.32s", h + 265);
  snprintf(text->group, sizeof text->group, "%.32s", h + 297);
  Member m = {.path = v[PATH] ? v[PATH] : text->name,
              .link = v[LINK] ? v[LINK] : text->link,
              .user = v[USER] ? v[USER] : text->user,
              .group = v[GROUP] ? v[GROUP] : text->group,
              .uid = v[UID] ? decimal(v[UID]) : number(h + 108, 8),
              .gid = v[GID] ? decimal(v[GID]) : number(h + 116, 8),
              .maj = v[MAJOR] ? decimal(v[MAJOR]) : number(h + 329, 8),
              .min = v[MINOR] ? decimal(v[MINOR]) : number(h + 337, 8),
              .mode = number(h + 100, 8) & 07777, .hard = h[156] == '1'};
  int64_t sec = number(h + 136, 12);
  long ns = 0;
  if (v[MTIME]) {
    char *tail;
    sec = strtoll(v[MTIME], &tail, 10);
    if (*tail == '.') {
      tail++;
      for (int i = 0; i < 9; i++) ns = ns * 10 + (*tail >= '0' && *tail <= '9' ? *tail++ - '0' : 0);
    }
  }
  m.time = (struct timespec){sec, ns};
  switch (h[156]) {
    case '2': m.type = S_IFLNK; break;
    case '3': m.type = S_IFCHR; break;
    case '4': m.type = S_IFBLK; break;
    case '5': m.type = S_IFDIR; break;
    case '6': m.type = S_IFIFO; break;
    default: m.type = S_IFREG;
  }
  return m;
}

static void list_member(const Member *e, uint64_t size, int verbose) {
  const char *path = e->path;
  if (!verbose) { puts(path); return; }
  static int uw = 6, gw = 13;
  char uid[32], gid[32], bytes[64], date[64], mode[12];
  const char *u = e->user, *g = e->group;
  snprintf(uid, sizeof uid, "%lld ", (long long)e->uid);
  snprintf(gid, sizeof gid, "%lld", (long long)e->gid);
  if (!u || !*u) u = uid;
  if (!g || !*g) g = gid;
  mode[0] = "-hlcbdp"[kind(e) - '0'];
  for (int i = 0; i < 9; i++) mode[i+1] = e->mode & (0400 >> i) ? "rwx"[i%3] : '-';
  for (int i = 0; i < 3; i++)
    if (e->mode & (04000 >> i)) mode[3*i+3] = mode[3*i+3] == 'x' ? "sst"[i] : "SST"[i];
  mode[10] = 0;
  if (mode[0] == 'b' || mode[0] == 'c')
    snprintf(bytes, sizeof bytes, "%u,%u", (unsigned)e->maj, (unsigned)e->min);
  else snprintf(bytes, sizeof bytes, "%llu", (unsigned long long)size);
  if ((int)strlen(u) > uw) uw = strlen(u);
  int width = strlen(g) + strlen(bytes) + 1;
  if (gw < width) gw = width;
  time_t when = e->time.tv_sec;
  double age = difftime(time(NULL), when);
  struct tm tm;
  if (!localtime_r(&when, &tm)) die(path, "invalid timestamp");
  strftime(date, sizeof date, age > 15768000 || age < -15768000 ? "%b %e  %Y" : "%b %e %H:%M", &tm);
  printf("%s  0 %-*s %s%*s %s %s", mode, uw, u, g, gw - (int)strlen(g), bytes, date, path);
  if (e->type == S_IFLNK) printf(" -> %s", e->link);
  if (e->hard) printf(" link to %s", e->link);
  putchar('\n');
}

// Normalize before comparing hard links. Resolve each parent relative to
// an open directory, never following an archive-provided symlink.
static char *clean_path(const char *path) {
  char *out = strdup(path);
  if (!out) oom();
  size_t used = 0;
  while (*path) {
    path += strspn(path, "/");
    size_t n = strcspn(path, "/");
    if (n == 2 && !memcmp(path, "..", 2)) { free(out); return NULL; }
    if (n && !(n == 1 && *path == '.')) {
      if (used) out[used++] = '/';
      memcpy(out + used, path, n);
      used += n;
    }
    path += n;
  }
  out[used] = 0;
  return out;
}

static int parent_fd(char *path, int create, char **leaf) {
  int dir = open(".", O_RDONLY | O_DIRECTORY);
  char *sep;
  while (dir >= 0 && (sep = strchr(path, '/'))) {
    *sep = 0;
    int next = openat(dir, path, O_RDONLY | O_NOFOLLOW | O_DIRECTORY);
    if (next < 0 && errno == ENOENT && create && mkdirat(dir, path, 0755) == 0)
      next = openat(dir, path, O_RDONLY | O_NOFOLLOW | O_DIRECTORY);
    *sep = '/';
    close(dir);
    dir = next;
    path = sep + 1;
  }
  *leaf = path;
  return dir;
}

typedef struct Directory {
  char *path;
  Member entry;
  dev_t dev;
  ino_t ino;
  struct Directory *next;
} Directory;

static void metadata(const Member *e, int dir, const char *leaf, int fd) {
  struct timespec times[] = {{0, UTIME_OMIT}, {e->time.tv_sec, e->time.tv_nsec}};
  if (!geteuid()) {
    const char *user = e->user, *group = e->group;
    struct passwd *pw = user && *user ? getpwnam(user) : NULL;
    uid_t uid = pw ? pw->pw_uid : (uid_t)e->uid;
    struct group *gr = group && *group ? getgrnam(group) : NULL;
    gid_t gid = gr ? gr->gr_gid : (gid_t)e->gid;
    if ((fd >= 0 ? fchown(fd, uid, gid) : fchownat(dir, leaf, uid, gid, AT_SYMLINK_NOFOLLOW)))
      die(leaf, strerror(errno));
  }
  if (e->type != S_IFLNK) {
    mode_t mode = e->mode;
    if ((fd >= 0 ? fchmod(fd, mode) : fchmodat(dir, leaf, mode, AT_SYMLINK_NOFOLLOW)))
      die(leaf, strerror(errno));
  }
  if ((fd >= 0 ? futimens(fd, times) : utimensat(dir, leaf, times, AT_SYMLINK_NOFOLLOW)))
    die(leaf, strerror(errno));
}

static void finish_dirs(Directory *dirs) {
  while (dirs) {
    Directory *d = dirs;
    dirs = d->next;
    char *leaf;
    int dir = parent_fd(d->path, 0, &leaf);
    if (dir >= 0) {
      int fd = openat(dir, leaf, O_RDONLY | O_NOFOLLOW | O_DIRECTORY);
      struct stat st;
      if (fd >= 0) {
        if (!fstat(fd, &st) && d->dev == st.st_dev && d->ino == st.st_ino)
          metadata(&d->entry, dir, leaf, fd);
        close(fd);
      }
      close(dir);
    }
    free(d->path);
    free(d);
  }
}

// Returns a file descriptor for payload data, -1 for a completed member,
// or -2 for a skipped entry. A skipped member still consumes its payload.
static int extract_header(Directory **dirs, const Member *e, int invalid) {
  const char *name = e->path, *hard = e->hard ? e->link : NULL;
  mode_t type = e->type;
  if (invalid) return -2;
  if ((type == S_IFBLK || type == S_IFCHR) && geteuid() != 0) {
    fprintf(stderr, "%s: Cannot mknod: Operation not permitted\n", name);
    return -2;
  }
  char *path = clean_path(name), *target = hard ? clean_path(hard) : NULL;
  int dir = -1, src = -1, result = -2;
  char *leaf, *from;
  struct stat st;
  if (!path || !*path) {
    if (path && type == S_IFDIR) result = -1;
    goto end;
  }
  if (hard) {
    if (!target || !*target || *hard == '/') goto end;
    if (!strcmp(path, target)) {
      fprintf(stderr, "%s: Skipping hardlink pointing to itself: %s\n", name, hard);
      goto end;
    }
    src = parent_fd(target, 0, &from);
    if (src < 0 || fstatat(src, from, &st, AT_SYMLINK_NOFOLLOW) || S_ISDIR(st.st_mode)) goto end;
  }
  dir = parent_fd(path, 1, &leaf);
  if (dir < 0) goto end;
  int exists = !fstatat(dir, leaf, &st, AT_SYMLINK_NOFOLLOW);
  int keep = exists && S_ISDIR(st.st_mode) && type == S_IFDIR;
  if (exists && !keep && unlinkat(dir, leaf, S_ISDIR(st.st_mode) ? AT_REMOVEDIR : 0)) goto end;
  if (hard) {
    if (linkat(src, from, dir, leaf, 0)) goto end;
  } else if (type == S_IFREG) {
    result = openat(dir, leaf, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
    if (result < 0) result = -2;
    goto end;
  } else if (type == S_IFDIR) {
    if (!keep && mkdirat(dir, leaf, 0700)) goto end;
    if (fstatat(dir, leaf, &st, AT_SYMLINK_NOFOLLOW) || !S_ISDIR(st.st_mode)) goto end;
    size_t u = strlen(e->user) + 1, g = strlen(e->group) + 1;
    Directory *d = malloc(sizeof *d + u + g);
    if (!d) oom();
    *d = (Directory){path, *e, st.st_dev, st.st_ino, *dirs};
    d->entry.path = path;
    d->entry.link = "";
    d->entry.user = memcpy(d + 1, e->user, u);
    d->entry.group = memcpy((char *)(d + 1) + u, e->group, g);
    *dirs = d;
    path = NULL;
  } else {
    if (type == S_IFLNK) {
      if (symlinkat(e->link, dir, leaf)) goto end;
    } else if (type == S_IFIFO) {
      if (mkfifoat(dir, leaf, 0600)) goto end;
    } else {
      if (mknodat(dir, leaf, type | 0600, makedev(e->maj, e->min))) goto end;
    }
    metadata(e, dir, leaf, -1);
  }
  result = -1;
end:
  if (result == -2) fprintf(stderr, "tar: skipping %s\n", name);
  if (dir >= 0) close(dir);
  if (src >= 0) close(src);
  free(path); free(target);
  return result;
}

static int walk(const Opts *o) {
  Reader r = {0};
  reader_open(&r, o);
  Directory *dirs = NULL;
  int status = 0;
  Fields local = {0}, global = {0};
  // meta: the last header read was a pax or GNU one, so a member's header
  // must follow (Bend's MHead: the archive ending there is cut short)
  int meta = 0;
  while (meta || available(&r)) {
    u8 h[512];
    consume(&r, h, sizeof h);
    unsigned sum = 0;
    for (int i = 0; i < 512; i++) sum += h[i];
    if (!sum) break;
    for (int i = 148; i < 156; i++) sum += 32 - h[i];
    if (sum != number(h + 148, 8)) die("tar", "bad header checksum");
    uint64_t n = number(h + 124, 12);
    int kind = h[156];
    // A global record that cannot fit with its own and the following
    // header takes Bend's streaming skip path (wcap = 1 MiB - 16).
    meta = kind == 'x' || kind == 'g' || kind == 'L' || kind == 'K';
    if (kind == 'g' && n > ((WINDOW - 16 - 1024) & ~511)) consume(&r, NULL, n);
    else if (kind == 'x' || kind == 'g') pax(&r, kind == 'x' ? &local : &global, n, kind == 'g');
    else if (kind == 'L' || kind == 'K') field(&r, &local, kind == 'L' ? PATH : LINK, n, 1);
    else {
      if (local.v[SIZE]) n = decimal(local.v[SIZE]);
      HeaderText text;
      Member entry = member(h, &local, &global, &text);
      Member *e = &entry;
      int fd = -1;
      if (o->mode == 3) list_member(e, n, o->verbose);
      else {
        if (o->verbose) fprintf(stderr, "x %s\n", e->path);
        fd = extract_header(&dirs, e, local.invalid || global.invalid);
        if (fd == -2) status = 2;
      }
      uint64_t left = n;
      if (r.seek_end && left > r.end - r.pos) {
        off_t at = ftello(r.file);
        left -= r.end - r.pos;
        if (at < 0 || at > r.seek_end || left > (uint64_t)(r.seek_end - at))
          die("tar", "unexpected end of archive");
        if (fseeko(r.file, left, SEEK_CUR)) die("seek", strerror(errno));
        r.pos = r.end;
        left = 0;
      }
      while (left) {
        if (!available(&r)) die("tar", "unexpected end of archive");
        size_t k = r.end - r.pos;
        if (k > left) k = left;
        if (fd >= 0) {
          size_t off = 0;
          while (off < k) {
            ssize_t nout = write(fd, r.data + r.pos + off, k - off);
            if (nout < 0 && errno == EINTR) continue;
            if (nout <= 0) die(e->path, "short write");
            off += nout;
          }
        }
        r.pos += k; left -= k;
      }
      if (fd >= 0) {
        metadata(e, -1, e->path, fd);
        if (close(fd)) die(e->path, strerror(errno));
      }
      clear_fields(&local);
    }
    consume(&r, NULL, -n & 511);
  }
  finish_dirs(dirs);
  clear_fields(&local);
  clear_fields(&global);
  if (r.gzip) {
    while (available(&r)) r.pos = r.end;
  }
  free(r.input);
  free(r.data);
  fclose(r.file);
  return status;
}

int main(int argc, char **argv) {
  static char *words[4096];
  int wc = 0;
  char **args = argv + 1;
  int argn = argc - 1;
  if (argn == 0) {
    char *line = getenv("TAR_ARGS");
    if (!line) usage();
    line = strdup(line);
    for (char *w = strtok(line, " "); w && wc < 4096; w = strtok(NULL, " ")) words[wc++] = w;
    args = words; argn = wc;
  }
  Opts o;
  int first;
  setlocale(LC_CTYPE, "");
  crc_init();
  if (!parse(argn, args, &o, &first) || o.mode == 0 || o.mode == 4) usage();
  if (o.mode == 1) return create(&o, args + first, argn - first);
  else return walk(&o);
  return 0;
}
