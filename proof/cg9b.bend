# tar_entries, create half, gzip (bridge-gzo 23), step 9b: the end's facts
# (cg8g0 ENDF) to CE24.CEZ of the gz output SE (cg8h SE, unfolded here as
# SEB). The batches' bytes are the history (AB: all_bytes(up B) is
# hist(B, []) reversed), so they are the plain archive P; the trailer's
# CRC / ISIZE are P's (CRB, TOB); the run's stream is gzip-frame's member
# (CG1.GZF) and a gzip of P (CG1.GZE). The stream's U64 size bound (CEZ's
# last field) is not in ENDF's text: ECP takes it as the premise T2 / hT2,
# and cg9b1 derives it (bridge-gzo 25: GF's bmf and GK True's pinned T).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/crc32/LAWS.bend as CrcL
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/gzip-frame/proof/gsy.bend as Sy
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./ce24.bend as CE24
import ./ls22.bend as LS22
import ./cg1.bend as CG1
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0

# Lists
# -----

def PB(xs: List<&2, U32>, +h: List<&2, U32>) -> {R.push_bytes(xs, h) == Lk.rev_onto(xs, h) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      PB(t, Con{x, h})

def RA(ys: List<&2, U32>, +a: List<&2, U32>, +h: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(ys, a), h) == Lk.rev_onto(a, List.append(&2, U32, ys, h)) : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      RA(t, Con{y, a}, h)

def RAP(b: List<&2, U32>, +a: List<&2, U32>, +h: List<&2, U32>) -> {List.append(&2, U32, Lk.rev_onto(b, a), h) == Lk.rev_onto(b, List.append(&2, U32, a, h)) : List<&2, U32>}:
  match b:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      RAP(t, Con{x, a}, h)

def APN(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.append(&2, U32, t, []), t, APN(t))

def APA(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, xs, ys), zs) == List.append(&2, U32, xs, List.append(&2, U32, ys, zs)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.append(&2, U32, List.append(&2, U32, t, ys), zs), List.append(&2, U32, t, List.append(&2, U32, ys, zs)), APA(t, ys, zs))

def LNA(xs: List<&2, U32>, +ys: List<&2, U32>) -> {Pk.lenn(List.append(&2, U32, xs, ys)) == Nat.add(Pk.lenn(xs), Pk.lenn(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.cong(Nat, Nat, n => 1n+n, Pk.lenn(List.append(&2, U32, t, ys)), Nat.add(Pk.lenn(t), Pk.lenn(ys)), LNA(t, ys))

# cat_bytes is append
def CAP(+b: List<&2, U32>, +a: List<&2, U32>) -> {R.cat_bytes(b, a) == List.append(&2, U32, b, a) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, R.cat_bytes(b, a), Lk.rev_onto(Lk.rev_onto(b, []), a), List.append(&2, U32, b, a),
    Equal.trans(L, R.push_bytes(R.push_bytes(b, []), a), R.push_bytes(Lk.rev_onto(b, []), a), Lk.rev_onto(Lk.rev_onto(b, []), a),
      Equal.cong(L, L, z => R.push_bytes(z, a), R.push_bytes(b, []), Lk.rev_onto(b, []), PB(b, [])),
      PB(Lk.rev_onto(b, []), a)),
    RA(b, [], a))

# The batches' bytes
# -----------------

def AL(B: List<&2, List<&2, U32>>) -> List<&2, U32>:
  R.all_bytes(Lk.up(B))

# the history after B is B's bytes pushed
def HA(B: List<&2, List<&2, U32>>, +h: List<&2, U32>) -> {CG1.hist(B, h) == Lk.rev_onto(AL(B), h) : List<&2, U32>}:
  match B:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      -L = List<&2, U32>
      +A = AL(t)
      +ih = HA(t, R.push_bytes(b, h))
      +e1 = Equal.cong(L, L, z => Lk.rev_onto(A, z), R.push_bytes(b, h), Lk.rev_onto(b, h), PB(b, h))
      +e2 = Equal.cong(L, L, z => Lk.rev_onto(A, z), Lk.rev_onto(b, h), List.append(&2, U32, Lk.rev_onto(b, []), h), Equal.sym(L, List.append(&2, U32, Lk.rev_onto(b, []), h), Lk.rev_onto(b, h), RAP(b, [], h)))
      +e3 = Equal.sym(L, Lk.rev_onto(Lk.rev_onto(Lk.rev_onto(b, []), A), h), Lk.rev_onto(A, List.append(&2, U32, Lk.rev_onto(b, []), h)), RA(Lk.rev_onto(b, []), A, h))
      +e4 = Equal.cong(L, L, z => Lk.rev_onto(z, h), Lk.rev_onto(Lk.rev_onto(b, []), A), R.cat_bytes(b, A),
        Equal.trans(L, Lk.rev_onto(Lk.rev_onto(b, []), A), List.append(&2, U32, b, A), R.cat_bytes(b, A), RA(b, [], A), Equal.sym(L, R.cat_bytes(b, A), List.append(&2, U32, b, A), CAP(b, A))))
      Equal.trans(L, CG1.hist(t, R.push_bytes(b, h)), Lk.rev_onto(A, R.push_bytes(b, h)), Lk.rev_onto(R.cat_bytes(b, A), h), ih,
        Equal.trans(L, Lk.rev_onto(A, R.push_bytes(b, h)), Lk.rev_onto(A, Lk.rev_onto(b, h)), Lk.rev_onto(R.cat_bytes(b, A), h), e1,
          Equal.trans(L, Lk.rev_onto(A, Lk.rev_onto(b, h)), Lk.rev_onto(A, List.append(&2, U32, Lk.rev_onto(b, []), h)), Lk.rev_onto(R.cat_bytes(b, A), h), e2,
            Equal.trans(L, Lk.rev_onto(A, List.append(&2, U32, Lk.rev_onto(b, []), h)), Lk.rev_onto(Lk.rev_onto(Lk.rev_onto(b, []), A), h), Lk.rev_onto(R.cat_bytes(b, A), h), e3, e4))))

# AB: the batches' bytes are the history, in order
def AB(+B: List<&2, List<&2, U32>>) -> {AL(B) == Lk.rev_onto(CG1.hist(B, []), []) : List<&2, U32>}:
  -L = List<&2, U32>
  +A = AL(B)
  Equal.sym(L, Lk.rev_onto(CG1.hist(B, []), []), A,
    Equal.trans(L, Lk.rev_onto(CG1.hist(B, []), []), Lk.rev_onto(Lk.rev_onto(A, []), []), A,
      Equal.cong(L, L, z => Lk.rev_onto(z, []), CG1.hist(B, []), Lk.rev_onto(A, []), HA(B, [])),
      Equal.trans(L, Lk.rev_onto(Lk.rev_onto(A, []), []), List.append(&2, U32, A, []), A, RA(A, [], []), APN(A))))

# The trailer's CRC
# -----------------

def CRG(B: List<&2, List<&2, U32>>, +c: U32, +ys: List<&2, U32>) -> {G0.crcs.go(B, Crc32.list(c, ys)) == Crc32.list(c, List.append(&2, U32, ys, AL(B))) : U32}:
  match B:
    case Nil{}:
      Equal.cong(List<&2, U32>, U32, z => Crc32.list(c, z), ys, List.append(&2, U32, ys, []), Equal.sym(List<&2, U32>, List.append(&2, U32, ys, []), ys, APN(ys)))
    case Con{+b, +t}:
      -L = List<&2, U32>
      +A = AL(t)
      +e1 = Equal.cong(U32, U32, z => G0.crcs.go(t, z), Crc32.list(Crc32.list(c, ys), b), Crc32.list(c, List.append(&2, U32, ys, b)), Equal.sym(U32, Crc32.list(c, List.append(&2, U32, ys, b)), Crc32.list(Crc32.list(c, ys), b), CrcL.append(c, ys, b)))
      +ih = CRG(t, c, List.append(&2, U32, ys, b))
      +e3 = Equal.cong(L, U32, z => Crc32.list(c, z), List.append(&2, U32, List.append(&2, U32, ys, b), A), List.append(&2, U32, ys, R.cat_bytes(b, A)),
        Equal.trans(L, List.append(&2, U32, List.append(&2, U32, ys, b), A), List.append(&2, U32, ys, List.append(&2, U32, b, A)), List.append(&2, U32, ys, R.cat_bytes(b, A)), APA(ys, b, A),
          Equal.cong(L, L, z => List.append(&2, U32, ys, z), List.append(&2, U32, b, A), R.cat_bytes(b, A), Equal.sym(L, R.cat_bytes(b, A), List.append(&2, U32, b, A), CAP(b, A)))))
      Equal.trans(U32, G0.crcs.go(t, Crc32.list(Crc32.list(c, ys), b)), G0.crcs.go(t, Crc32.list(c, List.append(&2, U32, ys, b))), Crc32.list(c, List.append(&2, U32, ys, R.cat_bytes(b, A))), e1,
        Equal.trans(U32, G0.crcs.go(t, Crc32.list(c, List.append(&2, U32, ys, b))), Crc32.list(c, List.append(&2, U32, List.append(&2, U32, ys, b), A)), Crc32.list(c, List.append(&2, U32, ys, R.cat_bytes(b, A))), ih, e3))

def CR1(+b: List<&2, U32>, +t: List<&2, List<&2, U32>>) -> {G0.crcs.go(t, Crc32.list(0, b)) == Crc32.list(0, R.cat_bytes(b, AL(t))) : U32}:
  -L = List<&2, U32>
  Equal.trans(U32, G0.crcs.go(t, Crc32.list(0, b)), Crc32.list(0, List.append(&2, U32, b, AL(t))), Crc32.list(0, R.cat_bytes(b, AL(t))), CRG(t, 0, b),
    Equal.cong(L, U32, z => Crc32.list(0, z), List.append(&2, U32, b, AL(t)), R.cat_bytes(b, AL(t)), Equal.sym(L, R.cat_bytes(b, AL(t)), List.append(&2, U32, b, AL(t)), CAP(b, AL(t)))))

# CRB: the CRC of tar cz's batches is the CRC of all their bytes
def CRB(+bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>) -> {G0.crcs(0, CG1.snoc(bs, xs)) == Crc32.list(0, AL(CG1.snoc(bs, xs))) : U32}:
  match bs:
    case Nil{}:
      CR1(xs, [])
    case Con{+b, +t}:
      CR1(b, CG1.snoc(t, xs))

# The trailer's size
# ------------------

def TOG(B: List<&2, List<&2, U32>>, +a: Nat, +fit: {Bt.batches_fit(Lk.up(B)) == True{} : Bool}) -> {G0.tots.go(B, U32.from_nat(a)) == U32.from_nat(Nat.add(a, Pk.lenn(AL(B)))) : U32}:
  match B:
    case Nil{}:
      Equal.cong(Nat, U32, z => U32.from_nat(z), a, Nat.add(a, 0n), Equal.sym(Nat, Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)))
    case Con{+b, +t}:
      -L = List<&2, U32>
      +A = AL(t)
      +n = BL.len(b)
      +f1 = Arr.BP.and.l(Bool.and(Nat.is_eq(U32.to_nat(n), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(Lk.up(t)), fit)
      +f2 = Arr.BP.and.r(Bool.and(Nat.is_eq(U32.to_nat(n), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(Lk.up(t)), fit)
      +en = Pk.eq.true(U32.to_nat(n), Pk.lenn(b), Arr.BP.and.l(Nat.is_eq(U32.to_nat(n), Pk.lenn(b)), R.batch_ok(b), f1))
      +ek = Equal.trans(U32, U32.from_nat(Pk.lenn(b)), U32.from_nat(U32.to_nat(n)), n, Equal.cong(Nat, U32, z => U32.from_nat(z), Pk.lenn(b), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), Pk.lenn(b), en)), Nt.fn.tn(n))
      +e1 = Equal.trans(U32, (U32.from_nat(a) + U32.from_nat(Pk.lenn(b)) : U32), (U32.from_nat(a) + n : U32), U32.from_nat(Nat.add(a, Pk.lenn(b))),
        Equal.cong(U32, U32, z => (U32.from_nat(a) + z : U32), U32.from_nat(Pk.lenn(b)), n, ek),
        Equal.trans(U32, (U32.from_nat(a) + n : U32), U32.from_nat(Nat.add(a, U32.to_nat(n))), U32.from_nat(Nat.add(a, Pk.lenn(b))), Sy.CNT.r(a, n),
          Equal.cong(Nat, U32, z => U32.from_nat(Nat.add(a, z)), U32.to_nat(n), Pk.lenn(b), en)))
      +e2 = Equal.cong(U32, U32, z => G0.tots.go(t, z), (U32.from_nat(a) + U32.from_nat(Pk.lenn(b)) : U32), U32.from_nat(Nat.add(a, Pk.lenn(b))), e1)
      +ih = TOG(t, Nat.add(a, Pk.lenn(b)), f2)
      +e3 = Equal.trans(Nat, Nat.add(Nat.add(a, Pk.lenn(b)), Pk.lenn(A)), Nat.add(a, Nat.add(Pk.lenn(b), Pk.lenn(A))), Nat.add(a, Pk.lenn(R.cat_bytes(b, A))),
        Arr.C4.Nat.add_assoc(a, Pk.lenn(b), Pk.lenn(A)),
        Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(Pk.lenn(b), Pk.lenn(A)), Pk.lenn(R.cat_bytes(b, A)),
          Equal.trans(Nat, Nat.add(Pk.lenn(b), Pk.lenn(A)), Pk.lenn(List.append(&2, U32, b, A)), Pk.lenn(R.cat_bytes(b, A)), Equal.sym(Nat, Pk.lenn(List.append(&2, U32, b, A)), Nat.add(Pk.lenn(b), Pk.lenn(A)), LNA(b, A)),
            Equal.cong(L, Nat, z => Pk.lenn(z), List.append(&2, U32, b, A), R.cat_bytes(b, A), Equal.sym(L, R.cat_bytes(b, A), List.append(&2, U32, b, A), CAP(b, A))))))
      Equal.trans(U32, G0.tots.go(t, (U32.from_nat(a) + U32.from_nat(Pk.lenn(b)) : U32)), G0.tots.go(t, U32.from_nat(Nat.add(a, Pk.lenn(b)))), U32.from_nat(Nat.add(a, Pk.lenn(R.cat_bytes(b, A)))), e2,
        Equal.trans(U32, G0.tots.go(t, U32.from_nat(Nat.add(a, Pk.lenn(b)))), U32.from_nat(Nat.add(Nat.add(a, Pk.lenn(b)), Pk.lenn(A))), U32.from_nat(Nat.add(a, Pk.lenn(R.cat_bytes(b, A)))), ih,
          Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(Nat.add(a, Pk.lenn(b)), Pk.lenn(A)), Nat.add(a, Pk.lenn(R.cat_bytes(b, A))), e3)))

# TOB: the total of tar cz's batches is the length of all their bytes, mod 2^32
def TOB(+B: List<&2, List<&2, U32>>, +fit: {Bt.batches_fit(Lk.up(B)) == True{} : Bool}) -> {G0.tots(0, B) == U32.from_nat(Pk.lenn(AL(B))) : U32}:
  TOG(B, 0n, fit)

# The member
# ----------

# cg8h SE, unfolded
def SEB(+level: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>) -> List<&2, U32>:
  Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(G0.crcs(0, CG1.snoc(bs, xs)), G0.tots(0, CG1.snoc(bs, xs))))

# the run's stream is gzip-frame's member at its CRC / total
def SEM(+level: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +crc: U32, +n: U32)
    -> {GR.gz_stream(level, crc, Lk.up(CG1.snoc(bs, xs)), n) == Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(crc, n)) : List<&2, U32>}:
  -L = List<&2, U32>
  +H = CG1.hdb(level)
  +X = Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, True{}))
  +Z = CG1.trb(crc, n)
  Equal.trans(L, GR.gz_stream(level, crc, Lk.up(CG1.snoc(bs, xs)), n), List.append(&2, U32, H, List.append(&2, U32, X, Z)), Lk.lapp(Lk.lapp(H, X), Z),
    CG1.GZF(level, crc, bs, xs, n),
    Equal.trans(L, List.append(&2, U32, H, List.append(&2, U32, X, Z)), Lk.lapp(H, Lk.lapp(X, Z)), Lk.lapp(Lk.lapp(H, X), Z),
      Equal.trans(L, List.append(&2, U32, H, List.append(&2, U32, X, Z)), Lk.lapp(H, List.append(&2, U32, X, Z)), Lk.lapp(H, Lk.lapp(X, Z)),
        CG8F.APL(H, List.append(&2, U32, X, Z)),
        Equal.cong(L, L, z => Lk.lapp(H, z), List.append(&2, U32, X, Z), Lk.lapp(X, Z), CG8F.APL(X, Z))),
      Equal.sym(L, Lk.lapp(Lk.lapp(H, X), Z), Lk.lapp(H, Lk.lapp(X, Z)), Lk.lapp.assoc(H, X, Z))))

# snoc is never empty
def NE(+bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>) -> {Nat.is_lt(0n, Bt.batch_count(Lk.up(CG1.snoc(bs, xs)))) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      {==}

# the run's stream is a gzip of P, once the batches' bytes are P
def SEG(+level: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +P: List<&2, U32>, +eP: {AL(CG1.snoc(bs, xs)) == P : List<&2, U32>},
    +bok: {BL.bytes_ok(P) == True{} : Bool}, +fit: {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}) -> G.Gzip<SEB(level, bs, xs), P>:
  -L = List<&2, U32>
  +B = CG1.snoc(bs, xs)
  +ec = Equal.trans(U32, G0.crcs(0, B), Crc32.list(0, AL(B)), Crc32.list(0, P), CRB(bs, xs), Equal.cong(L, U32, z => Crc32.list(0, z), AL(B), P, eP))
  +et = Equal.trans(U32, G0.tots(0, B), U32.from_nat(Pk.lenn(AL(B))), U32.from_nat(Pk.lenn(P)), TOB(B, fit), Equal.cong(L, U32, z => U32.from_nat(Pk.lenn(z)), AL(B), P, eP))
  +g = CG1.GZE(level, Lk.up(B), P, eP, bok, fit, NE(bs, xs))
  +es = Equal.trans(L, GR.gz_stream(level, Crc32.list(0, P), Lk.up(B), U32.from_nat(Pk.lenn(P))), Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(Crc32.list(0, P), U32.from_nat(Pk.lenn(P)))), SEB(level, bs, xs),
    SEM(level, bs, xs, Crc32.list(0, P), U32.from_nat(Pk.lenn(P))),
    Equal.trans(L, Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(Crc32.list(0, P), U32.from_nat(Pk.lenn(P)))), Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(G0.crcs(0, B), U32.from_nat(Pk.lenn(P)))), SEB(level, bs, xs),
      Equal.cong(U32, L, z => Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(z, U32.from_nat(Pk.lenn(P)))), Crc32.list(0, P), G0.crcs(0, B), Equal.sym(U32, G0.crcs(0, B), Crc32.list(0, P), ec)),
      Equal.cong(U32, L, z => Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(G0.crcs(0, B), z)), U32.from_nat(Pk.lenn(P)), G0.tots(0, B), Equal.sym(U32, G0.tots(0, B), U32.from_nat(Pk.lenn(P)), et))))
  CG8F.TRG(L, GR.gz_stream(level, Crc32.list(0, P), Lk.up(B), U32.from_nat(Pk.lenn(P))), SEB(level, bs, xs), es, z => G.Gzip<z, P>, g)

# The end
# -------

# ENDF's GK True fields, with the history's facts, to CEZ (T2 / hT2: the
# stream's U64 size bound, NOT in ENDF)
def ECK(+level: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +acc0: List<&2, U32>, +vo0: List<&2, U32>,
    +fit: {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, +hH: {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, acc0, vo0) : List<&2, U32>},
    gk: Sigma<&1, &1, List<&2, CE1.Mm>, ms =>
      Sigma<&1, &1, {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, 1024n) : List<&2, U32>}, _ =>
      Sigma<&1, &1, {CE2.rdall(ms) == M.entries(w, roots0) : List<&2, Fs.Xe>}, _ =>
      Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
      Sigma<&1, &1, U64.U64, T => Sigma<&1, &1, {T == U64.add(Tar.arch_cap(), U64.U64{1, 0}) : U64.U64}, _ => {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool}>>>>>>,
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(SEB(level, bs, xs)), 1n+U64.to_nat(T2)) == True{} : Bool}) -> CE24.CEZ(w, roots0, SEB(level, bs, xs)):
  match gk:
    case (+ms, (+hP, (+hrd, (+hok, (+T, (+eT, +hT)))))):
      -L = List<&2, U32>
      +B = CG1.snoc(bs, xs)
      +P = CE2.plain(ms, 1024n)
      +eP = Equal.trans(L, AL(B), Lk.rev_onto(CG1.hist(B, []), []), P, AB(B),
        Equal.trans(L, Lk.rev_onto(CG1.hist(B, []), []), Lk.rev_onto(List.append(&2, U32, acc0, vo0), []), P,
          Equal.cong(L, L, z => Lk.rev_onto(z, []), CG1.hist(B, []), List.append(&2, U32, acc0, vo0), hH), hP))
      (ms, (SEG(level, bs, xs, P, eP, LS22.PBO(ms, 1024n, hok), fit), (hrd, (hok, (T, (hT, (T2, hT2)))))))

# ECP: ENDCT with the stream's size bound as a premise
def ECP(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    endf: G0.ENDF(level, threads, bs, xs, w, roots0, L), +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(SEB(level, bs, xs)), 1n+U64.to_nat(T2)) == True{} : Bool})
    -> CE24.CEZ(w, roots0, SEB(level, bs, xs)):
  match endf:
    case (+sc, (+bx, (+ps, (+inp, (+th, (+tr, (+ms, (+log, gf)))))))):
      match gf:
        case (+hcfg, (+hcrc, (+htot, (+fit, (+hbm, (+acc0, (+vo0, (+hH, (+bxi, (+fds, (+hps, gk))))))))))):
          ECK(level, bs, xs, w, roots0, acc0, vo0, fit, hH, gk, T2, hT2)
