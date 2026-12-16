# tar_gz_bad, layer 3: the window's array comes back. tar walks a window
# (an array the gzip source handed out, toArr(T) for a tree T: WB.MIR)
# reading it with Array.get only, so every read hands back the same
# toArr(T) (WB.GG), and so does every Ustar read tar x makes of it:
# byte_at, bytes_str, the header reads header_at / header_at_x (every
# Hdr they give holds toArr(T)), and core's mx_scan (its Ms). The facts
# are stated as "the result holds toArr(T)" (pa, ha, ...) and turned into
# equations with the result's other fields as projections (BAE, BSE, HXE,
# HAE, MSE), so the walk's lemmas (gzr4) rewrite a read into a value
# whose array is toArr(T) again, never naming the array as a variable.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/u64/u64.bend as U64

# Holding toArr(T)
# ----------------

def pa(-X: Type, p: Array<U32> & X, +T: Arr.D.BT) -> Type:
  match p:
    case (a, x):
      {a == Arr.AR.toArr(T) : Array<U32>}

def ha(h: Ustar.Hdr, +T: Arr.D.BT) -> Type:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      {a == Arr.AR.toArr(T) : Array<U32>}

def xa(h: Ustar.Hx, +T: Arr.D.BT) -> Type:
  match h:
    case Ustar.Hx{x, g, a, name, size, kind, off, end}:
      {a == Arr.AR.toArr(T) : Array<U32>}

def za(h: Ustar.Hz, +T: Arr.D.BT) -> Type:
  match h:
    case Ustar.Hz{a, z}:
      {a == Arr.AR.toArr(T) : Array<U32>}

def ka(h: Ustar.Hk, +T: Arr.D.BT) -> Type:
  match h:
    case Ustar.Hk{a, s}:
      {a == Arr.AR.toArr(T) : Array<U32>}

def sa(h: Ustar.Hs2, +T: Arr.D.BT) -> Type:
  match h:
    case Ustar.Hs2{a, s}:
      {a == Arr.AR.toArr(T) : Array<U32>}

def msa(s: Tar.Ms, +T: Arr.D.BT) -> Type:
  match s:
    case Tar.Ms{m, a, go}:
      {a == Arr.AR.toArr(T) : Array<U32>}

def ma(r: Tar.Ms & U32, +T: Arr.D.BT) -> Type:
  match r:
    case (s, t):
      msa(s, T)

# Reads
# -----

# a byte of toArr(T)
def BA(+T: Arr.D.BT, +j: U32) -> pa(U32, Words.byte_at(Arr.AR.toArr(T), j), T):
  %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(T), (j >> 2n : U32)), (Arr.AR.toArr(T), Arr.D.bt.get(T, (j >> 2n : U32))), WB.GG(T, (j >> 2n : U32))) : pa(U32, Words.wb_of(_, ((j .&. 3) << 3n : U32)), T)
  {==}

# a pair holding toArr(T) is (toArr(T), its second part)
def PE(-X: Type, r: Array<U32> & X, +T: Arr.D.BT, h: pa(X, r, T)) -> {r == (Arr.AR.toArr(T), Pair.snd(Array<U32>, X, r)) : Array<U32> & X}:
  match r:
    case (a, x):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : {(_, x) == (Arr.AR.toArr(T), x) : Array<U32> & X}
      {==}

def BAE(+T: Arr.D.BT, +j: U32) -> {Words.byte_at(Arr.AR.toArr(T), j) == (Arr.AR.toArr(T), Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), j))) : Array<U32> & U32}:
  PE(U32, Words.byte_at(Arr.AR.toArr(T), j), T, BA(T, j))

def HSA(k: Nat, st: Ustar.Hs2, +j: U32, +T: Arr.D.BT, h: sa(st, T)) -> sa(Ustar.hs_loop(k, st, j), T):
  match k, st:
    case 0n, r:
      h
    case 1n+p, Ustar.Hs2{a, +s}:
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : sa(Ustar.hs_loop(p, Ustar.hs_cons(Words.byte_at(_, j), s), (j + 1 : U32)), T)
      %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), j), (Arr.AR.toArr(T), Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), j))), BAE(T, j)) : sa(Ustar.hs_loop(p, Ustar.hs_cons(_, s), (j + 1 : U32)), T)
      HSA(p, Ustar.Hs2{Arr.AR.toArr(T), SCon{Chr{Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), j))}, s}}, (j + 1 : U32), T, {==})

def HSO(st: Ustar.Hs2, +T: Arr.D.BT, h: sa(st, T)) -> pa(String, Ustar.hs_of(st), T):
  match st:
    case Ustar.Hs2{a, s}:
      h

def BS(+T: Arr.D.BT, +off: U32, +n: U32) -> pa(String, Ustar.bytes_str(Arr.AR.toArr(T), off, n), T):
  HSO(Ustar.hs_loop(U32.to_nat(n), Ustar.Hs2{Arr.AR.toArr(T), ""}, off), T, HSA(U32.to_nat(n), Ustar.Hs2{Arr.AR.toArr(T), ""}, off, T, {==}))

def BSE(+T: Arr.D.BT, +off: U32, +n: U32) -> {Ustar.bytes_str(Arr.AR.toArr(T), off, n) == (Arr.AR.toArr(T), Pair.snd(Array<U32>, String, Ustar.bytes_str(Arr.AR.toArr(T), off, n))) : Array<U32> & String}:
  PE(String, Ustar.bytes_str(Arr.AR.toArr(T), off, n), T, BS(T, off, n))

def HZA(k: Nat, st: Ustar.Hz, +q: U32, +T: Arr.D.BT, h: za(st, T)) -> za(Ustar.hz_loop(k, st, q), T):
  match k, st:
    case 0n, r:
      h
    case 1n+p, Ustar.Hz{a, +z}:
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : za(Ustar.hz_loop(p, Ustar.hz_at(Array.get(U32, _, q), z), (q + 1 : U32)), T)
      %Equal.sym(Array<U32> & U32, Array.get(U32, Arr.AR.toArr(T), q), (Arr.AR.toArr(T), Arr.D.bt.get(T, q)), WB.GG(T, q)) : za(Ustar.hz_loop(p, Ustar.hz_at(_, z), (q + 1 : U32)), T)
      HZA(p, Ustar.hz_at((Arr.AR.toArr(T), Arr.D.bt.get(T, q)), z), (q + 1 : U32), T, {==})

def HZO(st: Ustar.Hz, +T: Arr.D.BT, h: za(st, T)) -> pa(Bool, Ustar.hz_of(st), T):
  match st:
    case Ustar.Hz{a, z}:
      h

def HKA(k: Nat, st: Ustar.Hk, +j: U32, +T: Arr.D.BT, h: ka(st, T)) -> ka(Ustar.hk_loop(k, st, j), T):
  match k, st:
    case 0n, r:
      h
    case 1n+p, Ustar.Hk{a, +s}:
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ka(Ustar.hk_loop(p, Ustar.hk_add(Words.byte_at(_, j), s), (j + 1 : U32)), T)
      %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), j), (Arr.AR.toArr(T), Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), j))), BAE(T, j)) : ka(Ustar.hk_loop(p, Ustar.hk_add(_, s), (j + 1 : U32)), T)
      HKA(p, Ustar.hk_add((Arr.AR.toArr(T), Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), j))), s), (j + 1 : U32), T, {==})

def HKF(st: Ustar.Hk, +T: Arr.D.BT, h: ka(st, T)) -> ka(Ustar.hk_field(st), T):
  match st:
    case Ustar.Hk{a, s}:
      h

def HKO(st: Ustar.Hk, +T: Arr.D.BT, h: ka(st, T)) -> pa(U32, Ustar.hk_of(st), T):
  match st:
    case Ustar.Hk{a, s}:
      h

# The header at off
# -----------------

def HKD(r: Array<U32> & U32, +name: String, +size: U64.U64, +off: U32, +T: Arr.D.BT, h: pa(U32, r, T)) -> ha(Ustar.hdr_kind(r, name, size, off), T):
  match r:
    case (a, k):
      h

def HSZ(r: Array<U32> & String, +name: String, +off: U32, +T: Arr.D.BT, h: pa(String, r, T)) -> ha(Ustar.hdr_size(r, name, off), T):
  match r:
    case (a, +d):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_kind(Words.byte_at(_, (off + 156 : U32)), name, Ustar.size_num(Ustar.head_digit(d), d), off), T)
      HKD(Words.byte_at(Arr.AR.toArr(T), (off + 156 : U32)), name, Ustar.size_num(Ustar.head_digit(d), d), off, T, BA(T, (off + 156 : U32)))

def HPR(r: Array<U32> & String, +name: String, +off: U32, +T: Arr.D.BT, h: pa(String, r, T)) -> ha(Ustar.hdr_pre(r, name, off), T):
  match r:
    case (a, +p):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_size(Ustar.bytes_str(_, (off + 124 : U32), 12), Ustar.hdr_path(name, Ustar.cstr(p, "", Ustar.head_is(p, 0))), off), T)
      HSZ(Ustar.bytes_str(Arr.AR.toArr(T), (off + 124 : U32), 12), Ustar.hdr_path(name, Ustar.cstr(p, "", Ustar.head_is(p, 0))), off, T, BS(T, (off + 124 : U32), 12))

def HP0(z: Bool, +name: String, +off: U32, +T: Arr.D.BT) -> ha(Ustar.hdr_pre0(z, Arr.AR.toArr(T), name, off), T):
  match z:
    case True{}:
      HSZ(Ustar.bytes_str(Arr.AR.toArr(T), (off + 124 : U32), 12), name, off, T, BS(T, (off + 124 : U32), 12))
    case False{}:
      HPR(Ustar.bytes_str(Arr.AR.toArr(T), (off + 345 : U32), 155), name, off, T, BS(T, (off + 345 : U32), 155))

def HPF(r: Array<U32> & U32, +name: String, +off: U32, +T: Arr.D.BT, h: pa(U32, r, T)) -> ha(Ustar.hdr_pfx(r, name, off), T):
  match r:
    case (a, +b):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_pre0(U32.is_eq(b, 0), _, name, off), T)
      HP0(U32.is_eq(b, 0), name, off, T)

def HNM(r: Array<U32> & String, +off: U32, +T: Arr.D.BT, h: pa(String, r, T)) -> ha(Ustar.hdr_name(r, off), T):
  match r:
    case (a, +s):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_pfx(Words.byte_at(_, (off + 345 : U32)), Ustar.cstr(s, "", Ustar.head_is(s, 0)), off), T)
      HPF(Words.byte_at(Arr.AR.toArr(T), (off + 345 : U32)), Ustar.cstr(s, "", Ustar.head_is(s, 0)), off, T, BA(T, (off + 345 : U32)))

def HOK(ok: Bool, +off: U32, +T: Arr.D.BT) -> ha(Ustar.hdr_ok(ok, Arr.AR.toArr(T), off), T):
  match ok:
    case True{}:
      HNM(Ustar.bytes_str(Arr.AR.toArr(T), off, 100), off, T, BS(T, off, 100))
    case False{}:
      {==}

def HCM(r: Array<U32> & String, +sum: U32, +off: U32, +T: Arr.D.BT, h: pa(String, r, T)) -> ha(Ustar.hdr_cmp(r, sum, off), T):
  match r:
    case (a, +f):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_ok(Ustar.sum_ok(f, sum), _, off), T)
      HOK(Ustar.sum_ok(f, sum), off, T)

def HSM(r: Array<U32> & U32, +off: U32, +T: Arr.D.BT, h: pa(U32, r, T)) -> ha(Ustar.hdr_sum(r, off), T):
  match r:
    case (a, +sum):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_cmp(Ustar.bytes_str(_, (off + 148 : U32), 8), sum, off), T)
      HCM(Ustar.bytes_str(Arr.AR.toArr(T), (off + 148 : U32), 8), sum, off, T, BS(T, (off + 148 : U32), 8))

def HLV(r: Array<U32> & Bool, +off: U32, +T: Arr.D.BT, h: pa(Bool, r, T)) -> ha(Ustar.hdr_live(r, off), T):
  match r:
    case (a, zero):
      match zero:
        case True{}:
          h
        case False{}:
          %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hdr_sum(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(Ustar.hk_loop(148n, Ustar.Hk{_, 0}, off)), (off + 156 : U32))), off), T)
          HSM(Ustar.hk_of(Ustar.hk_loop(356n, Ustar.hk_field(Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(T), 0}, off)), (off + 156 : U32))), off, T, HKO(Ustar.hk_loop(356n, Ustar.hk_field(Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(T), 0}, off)), (off + 156 : U32)), T, HKA(356n, Ustar.hk_field(Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(T), 0}, off)), (off + 156 : U32), T, HKF(Ustar.hk_loop(148n, Ustar.Hk{Arr.AR.toArr(T), 0}, off), T, HKA(148n, Ustar.Hk{Arr.AR.toArr(T), 0}, off, T, {==})))))

def HGO(past: Bool, +off: U32, +T: Arr.D.BT) -> ha(Ustar.hdr_go(Arr.AR.toArr(T), off, past), T):
  match past:
    case True{}:
      {==}
    case False{}:
      HLV(Ustar.hz_of(Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(T), True{}}, (off >> 2n : U32))), off, T, HZO(Ustar.hz_loop(128n, Ustar.Hz{Arr.AR.toArr(T), True{}}, (off >> 2n : U32)), T, HZA(128n, Ustar.Hz{Arr.AR.toArr(T), True{}}, (off >> 2n : U32), T, {==})))

def HAT(+T: Arr.D.BT, +off: U32, +n: U32) -> ha(Ustar.header_at(Arr.AR.toArr(T), off, n), T):
  HGO(U32.is_ge((off + 512 : U32), (n + 1 : U32)), off, T)

# The pax-aware header at off
# ---------------------------

def HXC(h: Ustar.Hdr, +T: Arr.D.BT, hh: ha(h, T)) -> xa(Ustar.hx_class(h), T):
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      hh

def HRN(+p: String, h: Ustar.Hdr, +T: Arr.D.BT, hh: ha(h, T)) -> ha(Ustar.hx_rename(p, h), T):
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      hh

def HRS(v: U64.U64 & Bool, h: Ustar.Hdr, +T: Arr.D.BT, hh: ha(h, T)) -> ha(Ustar.hx_resize(v, h), T):
  match v:
    case (z, ov):
      match ov:
        case False{}:
          match h:
            case Ustar.Hdr{a, name, size, kind, off, end}:
              hh
        case True{}:
          match h:
            case Ustar.Hdr{a, name, size, kind, off, end}:
              hh

def HSI(empty: Bool, +z: String, h: Ustar.Hdr, +T: Arr.D.BT, hh: ha(h, T)) -> ha(Ustar.hx_size_if(empty, z, h), T):
  match empty:
    case True{}:
      hh
    case False{}:
      HRS(Ustar.undec(z, U64.zero(), False{}, Ustar.head_digit_dec(z)), h, T, hh)

def HXN(r: Array<U32> & String, +next: U32, +n: U32, +T: Arr.D.BT, h: pa(String, r, T)) -> ha(Ustar.hx_name(r, next, n), T):
  match r:
    case (a, +s):
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hx_size(Ustar.pax_size(String.length(s), s, ""), Ustar.hx_rename(Ustar.pax_path(String.length(s), s, ""), Ustar.header_at(_, next, n))), T)
      HSI(String.eq(Ustar.pax_size(String.length(s), s, ""), ""), Ustar.pax_size(String.length(s), s, ""), Ustar.hx_rename(Ustar.pax_path(String.length(s), s, ""), Ustar.header_at(Arr.AR.toArr(T), next, n)), T, HRN(Ustar.pax_path(String.length(s), s, ""), Ustar.header_at(Arr.AR.toArr(T), next, n), T, HAT(T, next, n)))

def HCT(c: Bool, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +xoff: U32, +T: Arr.D.BT) -> ha(Ustar.hx_cut(c, Arr.AR.toArr(T), name, size, kind, off, end, xoff), T):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def HPS(+xoff: U32, h: Ustar.Hdr, +T: Arr.D.BT, hh: ha(h, T)) -> ha(Ustar.hx_post(xoff, h), T):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, +end}:
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), hh) : ha(Ustar.hx_cut(end || U32.is_eq(kind, 120) || U32.is_eq(kind, 103), _, name, size, kind, off, end, xoff), T)
      HCT(end || U32.is_eq(kind, 120) || U32.is_eq(kind, 103), name, size, kind, off, end, xoff, T)

def HGN(past: Bool, +nx: U32, +off: U32, +n: U32, +T: Arr.D.BT) -> xa(Ustar.hx_gnext(past, Arr.AR.toArr(T), nx, off, n), T):
  match past:
    case True{}:
      {==}
    case False{}:
      HXC(Ustar.header_at(Arr.AR.toArr(T), nx, n), T, HAT(T, nx, n))

def HXK(fuel: Nat, c: Ustar.Hx, +n: U32, +T: Arr.D.BT, h: xa(c, T)) -> ha(Ustar.hx_kind(fuel, c, n), T):
  match fuel, c:
    case 0n, Ustar.Hx{x, g, a, name, size, kind, off, end}:
      h
    case 1n+p, Ustar.Hx{x, g, a, name, +size, kind, +off, end}:
      match x:
        case True{}:
          %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hx_post(off, Ustar.hx_name(Ustar.bytes_str(_, (off + 512 : U32), Ustar.pick(U64.le(size, U64.from_u32((n - (off + 512) : U32))), U64.clamp(size, n), 0)), Ustar.hx_next(off, U64.clamp(size, n)), n)), T)
          HPS(off, Ustar.hx_name(Ustar.bytes_str(Arr.AR.toArr(T), (off + 512 : U32), Ustar.pick(U64.le(size, U64.from_u32((n - (off + 512) : U32))), U64.clamp(size, n), 0)), Ustar.hx_next(off, U64.clamp(size, n)), n), T, HXN(Ustar.bytes_str(Arr.AR.toArr(T), (off + 512 : U32), Ustar.pick(U64.le(size, U64.from_u32((n - (off + 512) : U32))), U64.clamp(size, n), 0)), Ustar.hx_next(off, U64.clamp(size, n)), n, T, BS(T, (off + 512 : U32), Ustar.pick(U64.le(size, U64.from_u32((n - (off + 512) : U32))), U64.clamp(size, n), 0))))
        case False{}:
          match g:
            case True{}:
              %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ha(Ustar.hx_kind(p, Ustar.hx_gnext(U32.is_ge((Ustar.hx_next(off, U64.clamp(size, n)) + 512 : U32), (n + 1 : U32)), _, Ustar.hx_next(off, U64.clamp(size, n)), off, n), n), T)
              HXK(p, Ustar.hx_gnext(U32.is_ge((Ustar.hx_next(off, U64.clamp(size, n)) + 512 : U32), (n + 1 : U32)), Arr.AR.toArr(T), Ustar.hx_next(off, U64.clamp(size, n)), off, n), n, T, HGN(U32.is_ge((Ustar.hx_next(off, U64.clamp(size, n)) + 512 : U32), (n + 1 : U32)), Ustar.hx_next(off, U64.clamp(size, n)), off, n, T))
            case False{}:
              h

def HXA(+T: Arr.D.BT, +off: U32, +n: U32) -> ha(Ustar.header_at_x(Arr.AR.toArr(T), off, n), T):
  HXK(1n+U32.to_nat((n / 512 : U32)), Ustar.hx_class(Ustar.header_at(Arr.AR.toArr(T), off, n)), n, T, HXC(Ustar.header_at(Arr.AR.toArr(T), off, n), T, HAT(T, off, n)))

# A header holding toArr(T) as an equation
# ----------------------------------------

def hname(h: Ustar.Hdr) -> String:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      name

def hsize(h: Ustar.Hdr) -> U64.U64:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      size

def hkind(h: Ustar.Hdr) -> U32:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      kind

def hoff(h: Ustar.Hdr) -> U32:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      off

def hend(h: Ustar.Hdr) -> Bool:
  match h:
    case Ustar.Hdr{a, name, size, kind, off, end}:
      end

def HE(h: Ustar.Hdr, +T: Arr.D.BT, hh: ha(h, T)) -> {h == Ustar.Hdr{Arr.AR.toArr(T), hname(h), hsize(h), hkind(h), hoff(h), hend(h)} : Ustar.Hdr}:
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, +end}:
      %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), hh) : {Ustar.Hdr{_, name, size, kind, off, end} == Ustar.Hdr{Arr.AR.toArr(T), name, size, kind, off, end} : Ustar.Hdr}
      {==}

def HXE(+T: Arr.D.BT, +off: U32, +n: U32) -> {Ustar.header_at_x(Arr.AR.toArr(T), off, n) == Ustar.Hdr{Arr.AR.toArr(T), hname(Ustar.header_at_x(Arr.AR.toArr(T), off, n)), hsize(Ustar.header_at_x(Arr.AR.toArr(T), off, n)), hkind(Ustar.header_at_x(Arr.AR.toArr(T), off, n)), hoff(Ustar.header_at_x(Arr.AR.toArr(T), off, n)), hend(Ustar.header_at_x(Arr.AR.toArr(T), off, n))} : Ustar.Hdr}:
  HE(Ustar.header_at_x(Arr.AR.toArr(T), off, n), T, HXA(T, off, n))

def HAE(+T: Arr.D.BT, +off: U32, +n: U32) -> {Ustar.header_at(Arr.AR.toArr(T), off, n) == Ustar.Hdr{Arr.AR.toArr(T), hname(Ustar.header_at(Arr.AR.toArr(T), off, n)), hsize(Ustar.header_at(Arr.AR.toArr(T), off, n)), hkind(Ustar.header_at(Arr.AR.toArr(T), off, n)), hoff(Ustar.header_at(Arr.AR.toArr(T), off, n)), hend(Ustar.header_at(Arr.AR.toArr(T), off, n))} : Ustar.Hdr}:
  HE(Ustar.header_at(Arr.AR.toArr(T), off, n), T, HAT(T, off, n))

# core's mx_scan
# --------------

def MSA(k: Nat, st: Tar.Ms, +t: U32, +T: Arr.D.BT, h: msa(st, T)) -> ma(Tar.mx_scan(k, st, t), T):
  match k, st:
    case 0n, s:
      h
    case 1n+p, Tar.Ms{+m, a, go}:
      match go:
        case False{}:
          h
        case True{}:
          %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : ma(Tar.mx_scan(p, Tar.ms_byte(Words.byte_at(_, t), m), (t + 1 : U32)), T)
          %Equal.sym(Array<U32> & U32, Words.byte_at(Arr.AR.toArr(T), t), (Arr.AR.toArr(T), Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), t))), BAE(T, t)) : ma(Tar.mx_scan(p, Tar.ms_byte(_, m), (t + 1 : U32)), T)
          MSA(p, Tar.ms_byte((Arr.AR.toArr(T), Pair.snd(Array<U32>, U32, Words.byte_at(Arr.AR.toArr(T), t))), m), (t + 1 : U32), T, {==})

def msm(r: Tar.Ms & U32) -> Tar.Mx:
  match r:
    case (s, t):
      match s:
        case Tar.Ms{m, a, go}:
          m

def msg(r: Tar.Ms & U32) -> Bool:
  match r:
    case (s, t):
      match s:
        case Tar.Ms{m, a, go}:
          go

def mst(r: Tar.Ms & U32) -> U32:
  match r:
    case (s, t):
      t

def ME(r: Tar.Ms & U32, +T: Arr.D.BT, h: ma(r, T)) -> {r == (Tar.Ms{msm(r), Arr.AR.toArr(T), msg(r)}, mst(r)) : Tar.Ms & U32}:
  match r:
    case (s, +t):
      match s:
        case Tar.Ms{+m, a, +go}:
          %Equal.sym(Array<U32>, a, Arr.AR.toArr(T), h) : {(Tar.Ms{m, _, go}, t) == (Tar.Ms{m, Arr.AR.toArr(T), go}, t) : Tar.Ms & U32}
          {==}

def MSE(+k: Nat, +m: Tar.Mx, +g: Bool, +t: U32, +T: Arr.D.BT) -> {Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t) == (Tar.Ms{msm(Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t)), Arr.AR.toArr(T), msg(Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t))}, mst(Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t))) : Tar.Ms & U32}:
  ME(Tar.mx_scan(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t), T, MSA(k, Tar.Ms{m, Arr.AR.toArr(T), g}, t, T, {==}))
