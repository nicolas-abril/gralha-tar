# tar_entries, create half, gzip (bridge-gzo, CE_GZ): the gzip stream's
# algebra, as tar cz builds it batch by batch. npl(level, bs, h): the
# bytes of the parts of the non-final batches bs (h: every byte before
# them, most recent first); hist(bs, h): h with bs's bytes pushed. SPF:
# the stream of bs then a last batch c is npl's bytes, then c's final
# parts (deflate's stream_cons, batch by batch). GZF: the whole member
# (gzip-frame's member law). GZE: the member of batches whose bytes are
# P (all bytes, P < 256 each) is a gzip of P (conforms_u64).
import Base
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/deflate.bend as D
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/deflate/LAWS.bend as DL
import ../../bend2-libs/deflate/PROOF.bend as DP
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP

# The non-final batches
# ---------------------

# a batch's parts' bytes, final or not, with the dictionary the last 32 KiB of h
def bpb(+level: U32, +h: List<&2, U32>, +b: List<&2, U32>, fin: Bool) -> List<&2, U32>:
  Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, fin), []), [])

def npl(+level: U32, bs: List<&2, List<&2, U32>>, +h: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      []
    case Con{+b, t}:
      Lk.lapp(bpb(level, h, b, False{}), npl(level, t, R.push_bytes(b, h)))

def hist(bs: List<&2, List<&2, U32>>, +h: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      h
    case Con{+b, t}:
      hist(t, R.push_bytes(b, h))

# bs then c
def snoc(bs: List<&2, List<&2, U32>>, +c: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match bs:
    case Nil{}:
      [c]
    case Con{+b, +t}:
      Con{b, snoc(t, c)}

# The stream, split
# -----------------

def SPF(+level: U32, +bs: List<&2, List<&2, U32>>, +c: List<&2, U32>, +h: List<&2, U32>)
    -> {Lk.catb(R.stream_parts(level, Lk.up(snoc(bs, c)), h, []), []) == Lk.lapp(npl(level, bs, h), bpb(level, hist(bs, h), c, True{})) : List<&2, U32>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, Nil{}}:
      -L = List<&2, U32>
      +P = bpb(level, h, b, False{})
      +F = bpb(level, R.push_bytes(b, h), c, True{})
      Equal.trans(L, Lk.catb(R.stream_parts(level, Lk.up(Con{b, Con{c, []}}), h, []), []), Lk.lapp(P, F), Lk.lapp(Lk.lapp(P, []), F),
        DL.stream_cons(level, b, c, [], h),
        Equal.cong(L, L, z => Lk.lapp(z, F), P, Lk.lapp(P, []), Equal.sym(L, Lk.lapp(P, []), P, Lk.lapp.nil(P))))
    case Con{+b, Con{+x, +u}}:
      -L = List<&2, U32>
      +h2 = R.push_bytes(b, h)
      +P = bpb(level, h, b, False{})
      +N = npl(level, Con{x, u}, h2)
      +F = bpb(level, hist(Con{x, u}, h2), c, True{})
      Equal.trans(L, Lk.catb(R.stream_parts(level, Lk.up(Con{b, Con{x, snoc(u, c)}}), h, []), []), Lk.lapp(P, Lk.catb(R.stream_parts(level, Lk.up(Con{x, snoc(u, c)}), h2, []), [])), Lk.lapp(Lk.lapp(P, N), F),
        DL.stream_cons(level, b, x, Lk.up(snoc(u, c)), h),
        Equal.trans(L, Lk.lapp(P, Lk.catb(R.stream_parts(level, Lk.up(Con{x, snoc(u, c)}), h2, []), [])), Lk.lapp(P, Lk.lapp(N, F)), Lk.lapp(Lk.lapp(P, N), F),
          Equal.cong(L, L, z => Lk.lapp(P, z), Lk.catb(R.stream_parts(level, Lk.up(Con{x, snoc(u, c)}), h2, []), []), Lk.lapp(N, F), SPF(level, Con{x, u}, c, h2)),
          Equal.sym(L, Lk.lapp(Lk.lapp(P, N), F), Lk.lapp(P, Lk.lapp(N, F)), Lk.lapp.assoc(P, N, F))))

# The member
# ----------

def hdb(+level: U32) -> List<&2, U32>:
  BL.sink_onto(Gz.header(Words.sink_new(), level), [])

def trb(+crc: U32, +n: U32) -> List<&2, U32>:
  BL.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])

# the member of bs then c: header, npl's bytes, c's final parts, trailer
def GZF(+level: U32, +crc: U32, +bs: List<&2, List<&2, U32>>, +c: List<&2, U32>, +n: U32)
    -> {GR.gz_stream(level, crc, Lk.up(snoc(bs, c)), n) == List.append(&2, U32, hdb(level), List.append(&2, U32, Lk.lapp(npl(level, bs, []), bpb(level, hist(bs, []), c, True{})), trb(crc, n))) : List<&2, U32>}:
  -L = List<&2, U32>
  +S = R.stream_bytes(level, Lk.up(snoc(bs, c)))
  +X = Lk.lapp(npl(level, bs, []), bpb(level, hist(bs, []), c, True{}))
  +es = Equal.trans(L, S, Lk.catb(R.stream_parts(level, Lk.up(snoc(bs, c)), [], []), []), X,
    Lk.sb.cat(R.stream_parts(level, Lk.up(snoc(bs, c)), [], [])),
    SPF(level, bs, c, []))
  Equal.trans(L, GR.gz_stream(level, crc, Lk.up(snoc(bs, c)), n), List.append(&2, U32, hdb(level), List.append(&2, U32, S, trb(crc, n))), List.append(&2, U32, hdb(level), List.append(&2, U32, X, trb(crc, n))),
    GzL.member(level, crc, Lk.up(snoc(bs, c)), n),
    Equal.cong(L, L, z => List.append(&2, U32, hdb(level), List.append(&2, U32, z, trb(crc, n))), S, X, es))

# The gzip
# --------

def BOK(xs: List<&2, U32>, +h: {BL.bytes_ok(xs) == True{} : Bool}) -> {BL.bytes(xs) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +e1 = Nt.M255(x, Arr.BP.and.l(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      +e2 = BOK(t, Arr.BP.and.r(U32.is_lt(x, 256), BL.bytes_ok(t), h))
      Equal.trans(List<&2, U32>, Con{BL.byte(x), BL.bytes(t)}, Con{x, BL.bytes(t)}, Con{x, t}, Equal.cong(U32, List<&2, U32>, z => Con{z, BL.bytes(t)}, BL.byte(x), x, e1), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, BL.bytes(t), t, e2))

def gzt(+level: U32, -bs: List<&1, List<&2, U32>>, -P: List<&2, U32>, +e: {R.all_bytes(bs) == P : List<&2, U32>}, +eb: {BL.bytes(P) == P : List<&2, U32>},
    v: G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, U32.from_nat(Pk.lenn(R.all_bytes(bs)))), BL.bytes(R.all_bytes(bs))>) -> G.Gzip<GR.gz_stream(level, Crc32.list(0, P), bs, U32.from_nat(Pk.lenn(P))), P>:
  %eb : G.Gzip<GR.gz_stream(level, Crc32.list(0, P), bs, U32.from_nat(Pk.lenn(P))), _>
  %e : G.Gzip<GR.gz_stream(level, Crc32.list(0, _), bs, U32.from_nat(Pk.lenn(_))), BL.bytes(_)>
  v

# tar cz's member of batches bs whose bytes are P, every one a byte: a
# gzip of P, its CRC P's and its ISIZE P's length mod 2^32
def GZE(+level: U32, bs: List<&1, List<&2, U32>>, +P: List<&2, U32>, +e: {R.all_bytes(bs) == P : List<&2, U32>}, +bok: {BL.bytes_ok(P) == True{} : Bool},
    +fit: {Bt.batches_fit(bs) == True{} : Bool}, +ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool})
    -> G.Gzip<GR.gz_stream(level, Crc32.list(0, P), bs, U32.from_nat(Pk.lenn(P))), P>:
  gzt(level, bs, P, e, BOK(P, bok), GzL.conforms_u64(level, bs, fit, ne))
