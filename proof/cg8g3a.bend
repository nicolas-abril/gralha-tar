# tar_entries, create half, gzip (bridge-gzo 22), step 8g3a: the batch
# out's CORE, shared by TB (cg8g3) and TL (cg8g4). At a gz Bx (cfg Cz) whose
# sink holds a = rev_onto(xs, rc) (the dictionary rc, then the payload xs),
# the real move TBG(src, packr(D, a), 2^D, pp, fin, sc, Bx{dd, cc, tt, bb,
# bad, Cz}) lands in cg8f PI with S = SB(bs, xs, fin) and the facts GF:
#   cg2 BEF (the CRC over xs), cc2 D1 (a non-final batch carries its last
#   32 KiB), cg2 BPM (compress is the model's batch_parts) and cg8f CBF;
#   GF's history by cg8g1 HS, crc / total by CRS / TTS, batches_fit by BFS
#   (the batch's length exact, at most PMAX's 15237120 bytes: BOK2), and
#   (REVISION 3) bmf by cg8g1 BMS from 182 < |xs| (XBIG: a non-final batch
#   ends past L - 266241, with the payload past 266423: PBIG).
# Closed powers are never unfolded: Bd(e) and 2^(2+e) meet by B2's
# symbolic {==}, then a transport.
# TBP(a, ..): the core's claim as a function of the sink a, so a caller
# moves it along a == rev_onto(xs, rc) in one transport. TBPF / TBCF: fin
# False (KaNext, GK False with the image's OS and ZX supplied); TBPT /
# TBCT: fin True (KaTrailer, GK True supplied).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/deflate.bend as Df
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ./ce1.bend as CE1
import ./cg1.bend as CG1
import ./cg2.bend as CG2
import ./cc2.bend as CC2
import ./cg3.bend as CG3
import ./ce9.bend as CE9
import ./ce19.bend as CE19
import ./cg5c.bend as CG5C
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8g1.bend as G1

# The depth at tar cz's configuration
# -----------------------------------

def H23(+level: U32, +threads: U32) -> {Nat.is_lt(G0.DD(level, threads), 23n) == True{} : Bool}:
  +d = Tar.cfg_depth(CE19.C0(level, threads))
  +h = Nt.u.lt(d, 23, Arr.BP.and.l(U32.is_lt(d, 23), Bool.not(U32.is_lt(CE19.L0(level, threads), 299009)), G1.CKN(level, threads)))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(d), 23n), Nat.is_lt(U32.to_nat(d), U32.to_nat(23)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(d), z), 23n, U32.to_nat(23), Equal.sym(Nat, U32.to_nat(23), 23n, Pk.eq.true(U32.to_nat(23), 23n, {==}))), h)

def HD12(+level: U32, +threads: U32) -> {Nat.is_lt(12n, G0.DD(level, threads)) == True{} : Bool}:
  +d = Tar.cfg_depth(CE19.C0(level, threads))
  +L1 = CG5C.L1(level, threads)
  +h1 = Arr.BP.and.r(CE19.cfgok(d, L1), Bool.and(Bool.not(U32.is_lt(L1, 32768)), U32.is_lt(12, d)), CG5C.CK1(level, threads))
  +h = Nt.u.lt(12, d, Arr.BP.and.r(Bool.not(U32.is_lt(L1, 32768)), U32.is_lt(12, d), h1))
  Equal.trans(Bool, Nat.is_lt(12n, U32.to_nat(d)), Nat.is_lt(U32.to_nat(12), U32.to_nat(d)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(d)), 12n, U32.to_nat(12), Equal.sym(Nat, U32.to_nat(12), 12n, Pk.eq.true(U32.to_nat(12), 12n, {==}))), h)

# The payload
# -----------

# a batch's payload at tar c's configuration (cfg_payload of C0 / Cz)
def PY(+th: U32) -> U32:
  (Tar.batch_chunk_budget(th) * 253952 : U32)

def pkc(+c: U32) -> Bool:
  Bool.and(U32.is_le((c * 253952 : U32), 15237120), Bool.and(U32.is_lt((32768 + (c * 253952 : U32) : U32), Arr.AR.A.pow(24n)), U32.is_lt((c * 253952 : U32), Arr.AR.A.pow(24n))))

def pkb(+c: U32) -> Bool:
  Bool.and(U32.is_lt(266423, (c * 253952 : U32)), pkc(c))

def pkt(+th: U32) -> Bool:
  pkb(Tar.batch_chunk_budget(th))

def PTK(+th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {pkt(k) == True{} : Bool}) -> {pkt(th) == True{} : Bool}:
  Equal.trans(Bool, pkt(th), pkt(k), True{}, Equal.cong(U32, Bool, t => pkt(t), th, k, Nt.uinj(th, k, e)), hk)

def PLO(n: Nat, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {pkt(th) == True{} : Bool}:
  match n:
    case 0n:
      PTK(th, 0, e, {==})
    case 1n:
      PTK(th, 1, e, {==})
    case 2n:
      PTK(th, 2, e, {==})
    case 3n:
      PTK(th, 3, e, {==})
    case 4n:
      PTK(th, 4, e, {==})
    case 5n:
      PTK(th, 5, e, {==})
    case 6n:
      PTK(th, 6, e, {==})
    case 7n:
      PTK(th, 7, e, {==})
    case 8n:
      PTK(th, 8, e, {==})
    case 9n:
      PTK(th, 9, e, {==})
    case 10n:
      PTK(th, 10, e, {==})
    case 11n:
      PTK(th, 11, e, {==})
    case 12n:
      PTK(th, 12, e, {==})
    case 13n:
      PTK(th, 13, e, {==})
    case 14n:
      PTK(th, 14, e, {==})
    case 15n:
      PTK(th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({pkt(th) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def PSP(b: Bool, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {pkt(th) == True{} : Bool}:
  match b:
    case True{}:
      PLO(U32.to_nat(th), th, {==}, hb)
    case False{}:
      Equal.trans(Bool, pkt(th), pkb(60), True{}, Equal.cong(U32, Bool, c => pkb(c), Tar.batch_chunk_budget(th), 60, CE19.B60(th, hb)), {==})

def PKT(+th: U32) -> {pkt(th) == True{} : Bool}:
  PSP(Nat.is_lt(U32.to_nat(th), 16n), th, {==})

def PK(+th: U32) -> {pkc(Tar.batch_chunk_budget(th)) == True{} : Bool}:
  Arr.BP.and.r(U32.is_lt(266423, PY(th)), pkc(Tar.batch_chunk_budget(th)), PKT(th))

# a batch's payload is over a head's most bytes plus 183
def PBIG(+th: U32) -> {Nat.is_lt(266423n, U32.to_nat(PY(th))) == True{} : Bool}:
  +h = Nt.u.lt(266423, PY(th), Arr.BP.and.l(U32.is_lt(266423, PY(th)), pkc(Tar.batch_chunk_budget(th)), PKT(th)))
  Equal.trans(Bool, Nat.is_lt(266423n, U32.to_nat(PY(th))), Nat.is_lt(U32.to_nat(266423), U32.to_nat(PY(th))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(PY(th))), 266423n, U32.to_nat(266423), Equal.sym(Nat, U32.to_nat(266423), 266423n, Pk.eq.true(U32.to_nat(266423), 266423n, {==}))), h)

def PMAX(+th: U32) -> {U32.is_le(PY(th), 15237120) == True{} : Bool}:
  Arr.BP.and.l(U32.is_le(PY(th), 15237120), Bool.and(U32.is_lt((32768 + PY(th) : U32), Arr.AR.A.pow(24n)), U32.is_lt(PY(th), Arr.AR.A.pow(24n))), PK(th))

def lts(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lts(p)

# x < k as Nats
def ULT(+x: U32, +k: U32, +K: Nat, +ek: {U32.to_nat(k) == K : Nat}, +h: {U32.is_lt(x, k) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), K) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), U32.is_lt(x, k), True{}, Lk.u.lt(x, k), h)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), K), Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(x), z), K, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), K, ek)), h1)

# x < 2^e as Nats
def BLW(+x: U32, +e: Nat, +he: {Nat.is_lt(e, 32n) == True{} : Bool}, +h: {U32.is_lt(x, Arr.AR.A.pow(e)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(e)) == True{} : Bool}:
  ULT(x, Arr.AR.A.pow(e), Arr.AR.P2(e), Arr.AR.pow.val(e, he), h)

# a + b, both below 2^24, does not wrap
def ADD24(+a: U32, +b: U32, +A: Nat, +B: Nat, +ea: {U32.to_nat(a) == A : Nat}, +eb: {U32.to_nat(b) == B : Nat}, +ha: {U32.is_lt(a, Arr.AR.A.pow(24n)) == True{} : Bool}, +hb: {U32.is_lt(b, Arr.AR.A.pow(24n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(A, B) : Nat}:
  +hA = Equal.trans(Bool, Nat.is_lt(A, Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(a), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), A, U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), A, ea)), BLW(a, 24n, {==}, ha))
  +hB = Equal.trans(Bool, Nat.is_lt(B, Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat(b), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), B, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), B, eb)), BLW(b, 24n, {==}, hb))
  +hA1 = Arr.BP.lt.trans(A, Arr.AR.P2(24n), 1n+Arr.AR.P2(24n), hA, lts(Arr.AR.P2(24n)))
  +hs = Nt.addlt(A, B, Arr.AR.P2(24n), hA1, hB)
  +hu = Arr.BP.lt.trans(Nat.add(A, B), Arr.AR.P2(1n+24n), Arr.C4.Nat.up(32n, 1n), Nt.dbl.p2(24n, Nat.add(A, B), hs), Nt.p2up(1n+24n, 32n, {==}))
  +eAB = Equal.trans(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, U32.to_nat(b)), Nat.add(A, B), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(b)), U32.to_nat(a), A, ea), Equal.cong(Nat, Nat, z => Nat.add(A, z), U32.to_nat(b), B, eb))
  +hab = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(A, B), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), eAB), hu)
  Equal.trans(Nat, U32.to_nat((a + b : U32)), Nat.add(U32.to_nat(a), U32.to_nat(b)), Nat.add(A, B), Arr.BP.U.add(a, b, hab), eAB)

# 32768 + pay <= 2^24
def P24T(+th: U32) -> {Nat.is_lt(Nat.add(32768n, U32.to_nat(PY(th))), 1n+Arr.AR.P2(24n)) == True{} : Bool}:
  +p = PY(th)
  +hr = Arr.BP.and.r(U32.is_le(p, 15237120), Bool.and(U32.is_lt((32768 + p : U32), Arr.AR.A.pow(24n)), U32.is_lt(p, Arr.AR.A.pow(24n))), PK(th))
  +h4 = Arr.BP.and.l(U32.is_lt((32768 + p : U32), Arr.AR.A.pow(24n)), U32.is_lt(p, Arr.AR.A.pow(24n)), hr)
  +h6 = Arr.BP.and.r(U32.is_lt((32768 + p : U32), Arr.AR.A.pow(24n)), U32.is_lt(p, Arr.AR.A.pow(24n)), hr)
  +Q = U32.to_nat(32768)
  +P = U32.to_nat(p)
  +eX = ADD24(32768, p, Q, P, {==}, {==}, {==}, h6)
  +hx = BLW((32768 + p : U32), 24n, {==}, h4)
  +hy = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, P), Arr.AR.P2(24n)), Nat.is_lt(U32.to_nat((32768 + p : U32)), Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(24n)), Nat.add(Q, P), U32.to_nat((32768 + p : U32)), Equal.sym(Nat, U32.to_nat((32768 + p : U32)), Nat.add(Q, P), eX)), hx)
  +hz = Arr.BP.lt.trans(Nat.add(Q, P), Arr.AR.P2(24n), 1n+Arr.AR.P2(24n), hy, lts(Arr.AR.P2(24n)))
  Equal.trans(Bool, Nat.is_lt(Nat.add(32768n, P), 1n+Arr.AR.P2(24n)), Nat.is_lt(Nat.add(Q, P), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, P), 1n+Arr.AR.P2(24n)), 32768n, Q, Pk.eq.true(32768n, Q, {==})), hz)

# pay < 2^25 (Bd(23)), from cf p24: 32768 + pay <= 2^24
# 2^(2+e) is Bd(e), symbolically (no closed power is ever unfolded)
def B2(+e: Nat) -> {Arr.AR.P2(2n+e) == Lk.Bd(e) : Nat}:
  {==}

def PYB(+threads: U32, +a: Nat, +ha: {Nat.is_lt(a, 1n+32768n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, U32.to_nat(PY(threads))), Lk.Bd(23n)) == True{} : Bool}:
  +P = U32.to_nat(PY(threads))
  Nt.lelt(Nat.add(a, P), Arr.AR.P2(24n), Lk.Bd(23n),
    Nt.le.trans(Nat.add(a, P), Nat.add(32768n, P), Arr.AR.P2(24n), Nt.add.le.l(a, 32768n, P, ha), P24T(threads)),
    CG8F.TRG(Nat, Arr.AR.P2(2n+23n), Lk.Bd(23n), B2(23n), z => {Nat.is_lt(Arr.AR.P2(24n), z) == True{} : Bool}, Arr.AR.p2.lt(24n, 2n+23n, {==})))

# the limit is the dictionary's length plus the payload
def HLIM(+threads: U32, +d0: U32, +rc: List<&2, U32>, +hd0: {U32.to_nat(d0) == Pk.lenn(rc) : Nat}, +hr: {Nat.is_lt(Pk.lenn(rc), 1n+32768n) == True{} : Bool})
    -> {U32.to_nat((d0 + PY(threads) : U32)) == Nat.add(Pk.lenn(rc), U32.to_nat(PY(threads))) : Nat}:
  Lk.uadd(23n, {==}, d0, PY(threads), Pk.lenn(rc), U32.to_nat(PY(threads)), hd0, {==}, PYB(threads, Pk.lenn(rc), hr))

# |xs| <= pay when |rc| + |xs| = pp <= L = |rc| + pay
def HPAY(+threads: U32, +rc: List<&2, U32>, +xs: List<&2, U32>, +pp: U32, +L: U32,
    +hL: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(PY(threads))) : Nat},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool}:
  +P = U32.to_nat(PY(threads))
  +A = Pk.lenn(rc)
  +X = Pk.lenn(xs)
  +e1 = Equal.trans(Nat, U32.to_nat(pp), Pk.lenn(Lk.rev_onto(xs, rc)), Nat.add(A, X), hP, Equal.trans(Nat, Pk.lenn(Lk.rev_onto(xs, rc)), Nat.add(X, A), Nat.add(A, X), Lk.ro.len(xs, rc), Nt.add.comm(X, A)))
  +h1 = Nt.le.rw(Nat.add(A, X), U32.to_nat(pp), Nat.add(A, P), Equal.sym(Nat, U32.to_nat(pp), Nat.add(A, X), e1), Nt.le.rwb(U32.to_nat(pp), U32.to_nat(L), Nat.add(A, P), hL, hpl))
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(A, X), Nat.add(A, 1n+P)), Nat.is_lt(Nat.add(A, X), 1n+Nat.add(A, P)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A, X), z), Nat.add(A, 1n+P), 1n+Nat.add(A, P), Arr.C4.Nat.add_succ(A, P)), h1)
  Equal.trans(Bool, Nat.is_lt(X, 1n+P), Nat.is_lt(Nat.add(A, X), Nat.add(A, 1n+P)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(A, X), Nat.add(A, 1n+P)), Nat.is_lt(X, 1n+P), Arr.V.Lt.sh(A, X, 1n+P)), h2)

# u <= p <= c as U32s, c abstract
def BOK2(+u: U32, +p: U32, +c: U32, +hu: {Nat.is_lt(U32.to_nat(u), 1n+U32.to_nat(p)) == True{} : Bool}, +hp: {U32.is_le(p, c) == True{} : Bool}) -> {U32.is_le(u, c) == True{} : Bool}:
  +hq = CE19.NOTT(Nat.is_lt(U32.to_nat(c), U32.to_nat(p)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(p))), U32.is_le(p, c), True{}, Equal.sym(Bool, U32.is_le(p, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(p))), Arr.BP.U.le(p, c)), hp))
  +h1 = Nt.le.trans(U32.to_nat(u), U32.to_nat(p), U32.to_nat(c), hu, Nt.nlt.le(U32.to_nat(p), U32.to_nat(c), hq))
  Equal.trans(Bool, U32.is_le(u, c), Bool.not(Nat.is_lt(U32.to_nat(c), U32.to_nat(u))), True{}, Arr.BP.U.le(u, c),
    Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(U32.to_nat(c), U32.to_nat(u)), False{}, Nt.le.flip(U32.to_nat(u), U32.to_nat(c), h1)))

# batches_fit after one more batch
def BFS(bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +h: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +hx: {Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)) == True{} : Bool})
    -> {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}:
  match bs:
    case Nil{}:
      Equal.cong(Bool, Bool, z => Bool.and(z, True{}), Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)), True{}, hx)
    case Con{+b, +t}:
      +Y = Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b))
      +hl = Arr.BP.and.l(Y, Bt.batches_fit(Lk.up(t)), h)
      +hr = Arr.BP.and.r(Y, Bt.batches_fit(Lk.up(t)), h)
      Equal.trans(Bool, Bool.and(Y, Bt.batches_fit(Lk.up(CG1.snoc(t, xs)))), Bool.and(True{}, Bt.batches_fit(Lk.up(CG1.snoc(t, xs)))), True{},
        Equal.cong(Bool, Bool, z => Bool.and(z, Bt.batches_fit(Lk.up(CG1.snoc(t, xs)))), Y, True{}, hl),
        BFS(t, xs, hr, hx))

# The stream: the batch's compressed parts are the model's
# --------------------------------------------------------

def HSC(+level: U32, +bs: List<&2, List<&2, U32>>, +out: List<&2, U32>, +rc: List<&2, U32>, +xs: List<&2, U32>, +fin: Bool, +dd: U32, +nn: U32, +D: Nat,
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hn: {U32.to_nat(nn) == Pk.lenn(xs) : Nat},
    +h23: {Nat.is_lt(D, 23n) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(Lk.rev_onto(xs, rc))) == True{} : Bool},
    +hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(D)) == True{} : Bool})
    -> {Lk.rev_onto(out, Lk.catb(Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, rc))), dd, nn, level, fin), []), [])) == Lk.lapp(CG1.hdb(level), Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, fin))) : List<&2, U32>}:
  -L = List<&2, U32>
  -S = List<&1, Words.Sink>
  +c = R.carry(CG1.hist(bs, []))
  +rc2 = Lk.rev_onto(c, [])
  +T = Lk.rev_onto(xs, rc2)
  +RHS = Lk.lapp(CG1.hdb(level), Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, fin)))
  +eTs = Equal.cong(L, L, z => Lk.rev_onto(xs, z), rc, rc2, Equal.sym(L, rc2, rc, hC))
  +hneT = CG8F.TRG(L, Lk.rev_onto(xs, rc), T, eTs, z => {Nat.is_lt(0n, Pk.lenn(z)) == True{} : Bool}, hne)
  +hlaT = CG8F.TRG(L, Lk.rev_onto(xs, rc), T, eTs, z => {Nat.is_lt(Nat.add(Pk.lenn(z), 16n), Lk.Bd(D)) == True{} : Bool}, hla)
  +hlT = Arr.V.Lt.mono(Pk.lenn(T), 16n, Lk.Bd(D), hlaT)
  +eTl = Lk.ro.len(xs, rc2)
  +elc = Lk.ro.len0(c)
  +hsum = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(xs), Pk.lenn(rc2)), Lk.Bd(D)), Nat.is_lt(Pk.lenn(T), Lk.Bd(D)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(Pk.lenn(xs), Pk.lenn(rc2)), Pk.lenn(T), Equal.sym(Nat, Pk.lenn(T), Nat.add(Pk.lenn(xs), Pk.lenn(rc2)), eTl)), hlT)
  +hxB = Arr.V.Lt.mono(Pk.lenn(xs), Pk.lenn(rc2), Lk.Bd(D), hsum)
  +hcB = Equal.trans(Bool, Nat.is_lt(Pk.lenn(c), Lk.Bd(D)), Nat.is_lt(Pk.lenn(rc2), Lk.Bd(D)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Pk.lenn(c), Pk.lenn(rc2), Equal.sym(Nat, Pk.lenn(rc2), Pk.lenn(c), elc)), Nt.lt.k(Pk.lenn(xs), Pk.lenn(rc2), Lk.Bd(D), hsum))
  +h2 = Arr.BP.lt.trans(D, 23n, 30n, h23, {==})
  +evc = Lk.len.vd(c, D, h2, hcB)
  +evx = Lk.len.vd(xs, D, h2, hxB)
  +elr = Equal.cong(L, Nat, z => Pk.lenn(z), rc2, rc, hC)
  +ed = Nt.uinj(BL.len(c), dd, Equal.trans(Nat, U32.to_nat(BL.len(c)), Pk.lenn(c), U32.to_nat(dd), evc,
    Equal.trans(Nat, Pk.lenn(c), Pk.lenn(rc2), U32.to_nat(dd), Equal.sym(Nat, Pk.lenn(rc2), Pk.lenn(c), elc), Equal.trans(Nat, Pk.lenn(rc2), Pk.lenn(rc), U32.to_nat(dd), elr, Equal.sym(Nat, U32.to_nat(dd), Pk.lenn(rc), hdd)))))
  +en = Nt.uinj(BL.len(xs), nn, Equal.trans(Nat, U32.to_nat(BL.len(xs)), Pk.lenn(xs), U32.to_nat(nn), evx, Equal.sym(Nat, U32.to_nat(nn), Pk.lenn(xs), hn)))
  +NC = U32.to_nat(BL.len(c))
  +NX = U32.to_nat(BL.len(xs))
  +hL = Equal.trans(Nat, Nat.add(NC, NX), Nat.add(Pk.lenn(c), NX), Pk.lenn(T),
    Equal.cong(Nat, Nat, z => Nat.add(z, NX), NC, Pk.lenn(c), evc),
    Equal.trans(Nat, Nat.add(Pk.lenn(c), NX), Nat.add(Pk.lenn(c), Pk.lenn(xs)), Pk.lenn(T),
      Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(c), z), NX, Pk.lenn(xs), evx),
      Equal.trans(Nat, Nat.add(Pk.lenn(c), Pk.lenn(xs)), Nat.add(Pk.lenn(xs), Pk.lenn(c)), Pk.lenn(T), Nt.add.comm(Pk.lenn(c), Pk.lenn(xs)),
        Equal.trans(Nat, Nat.add(Pk.lenn(xs), Pk.lenn(c)), Nat.add(Pk.lenn(xs), Pk.lenn(rc2)), Pk.lenn(T),
          Equal.cong(Nat, Nat, z => Nat.add(Pk.lenn(xs), z), Pk.lenn(c), Pk.lenn(rc2), Equal.sym(Nat, Pk.lenn(rc2), Pk.lenn(c), elc)),
          Equal.sym(Nat, Pk.lenn(T), Nat.add(Pk.lenn(xs), Pk.lenn(rc2)), eTl)))))
  +hBD24 = CG8F.TRG(Nat, Arr.AR.P2(2n+D), Lk.Bd(D), B2(D), z => {Nat.is_lt(z, 1n+Arr.AR.P2(24n)) == True{} : Bool}, G1.P2LE(2n+D, 24n, h23))
  +hDN = Nt.le.rw(Nat.add(NC, NX), Pk.lenn(T), Arr.AR.P2(24n), hL, Arr.V.Lt.succ(Pk.lenn(T), Arr.AR.P2(24n), Nt.lt.le(Lk.Bd(D), Pk.lenn(T), Arr.AR.P2(24n), hlT, hBD24)))
  +hBDa = CG8F.TRG(Nat, Arr.AR.P2(2n+D), Lk.Bd(D), B2(D), z => {Nat.is_lt(z, 1n+Arr.AR.P2(2n+23n)) == True{} : Bool}, G1.P2LE(2n+D, 2n+23n, Arr.BP.lt.trans(D, 23n, 24n, h23, {==})))
  +hBD = CG8F.TRG(Nat, Arr.AR.P2(2n+23n), Lk.Bd(23n), B2(23n), z => {Nat.is_lt(Lk.Bd(D), 1n+z) == True{} : Bool}, hBDa)
  +hP = Nt.lt.le(Lk.Bd(D), Pk.lenn(T), Lk.Bd(23n), hlT, hBD)
  +hB23 = Nt.lt.le(Lk.Bd(D), Nat.add(Pk.lenn(T), 16n), Lk.Bd(23n), hlaT, hBD)
  +E1 = CG2.BPM(level, c, xs, fin, [], D, Arr.BP.lt.trans(D, 23n, 29n, h23, {==}), hneT, hL, hDN, hP, hlaT, hB23)
  +P = CG1.bpb(level, CG1.hist(bs, []), xs, fin)
  +HSP = Equal.trans(L, Lk.rev_onto(out, P), Lk.lapp(Lk.rev_onto(out, []), P), RHS, CG8F.ROL(out, [], P),
    Equal.trans(L, Lk.lapp(Lk.rev_onto(out, []), P), Lk.lapp(Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])), P), RHS,
      Equal.cong(L, L, z => Lk.lapp(z, P), Lk.rev_onto(out, []), Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])), hO),
      Lk.lapp.assoc(CG1.hdb(level), CG1.npl(level, bs, []), P)))
  %ed : {Lk.rev_onto(out, Lk.catb(Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, rc))), _, nn, level, fin), []), [])) == RHS : L}
  %en : {Lk.rev_onto(out, Lk.catb(Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, rc))), BL.len(c), _, level, fin), []), [])) == RHS : L}
  %hC : {Lk.rev_onto(out, Lk.catb(Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, _))), BL.len(c), BL.len(xs), level, fin), []), [])) == RHS : L}
  Equal.trans(L, Lk.rev_onto(out, Lk.catb(Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, T)), BL.len(c), BL.len(xs), level, fin), []), [])), Lk.rev_onto(out, P), RHS,
    Equal.cong(S, L, z => Lk.rev_onto(out, Lk.catb(z, [])), Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, T)), BL.len(c), BL.len(xs), level, fin), []), Df.parts_list(R.batch_parts(level, c, xs, fin), []),
      Equal.sym(S, Df.parts_list(R.batch_parts(level, c, xs, fin), []), Df.parts_list(Df.compress(Arr.AR.toArr(Pk.packr(D, T)), BL.len(c), BL.len(xs), level, fin), []), E1)),
    HSP)

# The core
# --------

def CZB(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +level: U32, +threads: U32) -> Tar.Bx:
  Tar.Bx{dd, cc, tt, bb, bad, CG5C.Cz(level, threads)}

# the image's facts after its batch out (GK False's OS, with its fds)
def OSI(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32, src: Tar.Cs, +sc: Tar.Sc, +bxi: Tar.Bx, +a: List<&2, U32>, +vo: List<&2, U32>, +ps: M.Ps) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, fds => Sigma<&1, &1, {ps == M.Ps{w, fds} : M.Ps}, _ =>
  CE9.OS(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.SCPlain{src, False{}, sc, bxi}, Tar.AArr{Array.new(U32, 2n, 0)}, List.append(&2, U32, a, vo), fds)>>

# GK True's facts, with the fds
def GKI(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32, +sc: Tar.Sc, +bxi: Tar.Bx, +a: List<&2, U32>, +vo: List<&2, U32>, +ps: M.Ps) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, fds => Sigma<&1, &1, {ps == M.Ps{w, fds} : M.Ps}, _ =>
  G0.GK(True{}, Tar.KaTrailer{}, sc, bxi, a, vo, fds, w, roots0, level, threads, L)>>

def TGO(src: Tar.Cs, +a: List<&2, U32>, +pp: U32, fin: Bool, +sc: Tar.Sc, +BX: Tar.Bx, +level: U32, +threads: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), a), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, BX), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})

# fin False, as a function of the sink a
def TBPF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    src: Tar.Cs, +a: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +BX: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +bxi: Tar.Bx) -> Type:
  {U32.to_nat(pp) == Pk.lenn(a) : Nat} ->
  {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool} ->
  {Nat.is_lt(Pk.lenn(a), 32768n) == False{} : Bool} ->
  {BL.bytes_ok(a) == True{} : Bool} ->
  OSI(w, roots0, level, threads, L, src, sc, bxi, a, vo, ps) ->
  G0.ZX(src, a, vo, w, roots0, sc) ->
  CG8F.PI(TGO(src, a, pp, False{}, sc, BX, level, threads, ps, inp, out, th, tr, ms, log), G0.SB(level, bs, xs, False{}), G0.GF(level, threads, bs, xs, False{}, w, roots0, L))

# fin True, as a function of the sink a
def TBPT(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    src: Tar.Cs, +a: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +BX: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +bxi: Tar.Bx) -> Type:
  {U32.to_nat(pp) == Pk.lenn(a) : Nat} ->
  {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool} ->
  {Nat.is_lt(0n, Pk.lenn(a)) == True{} : Bool} ->
  GKI(w, roots0, level, threads, L, sc, bxi, a, vo, ps) ->
  CG8F.PI(TGO(src, a, pp, True{}, sc, BX, level, threads, ps, inp, out, th, tr, ms, log), G0.SB(level, bs, xs, True{}), G0.GF(level, threads, bs, xs, True{}, w, roots0, L))

# the numbers shared by both: |xs| = pp - dd, |rc| + |xs| < Bd(D), the batch fits
def NUMT(+level: U32, +threads: U32, +rc: List<&2, U32>, +xs: List<&2, U32>, +pp: U32, +dd: U32) -> Type:
  Sigma<&1, &1, {U32.to_nat((pp - dd : U32)) == Pk.lenn(xs) : Nat}, _ =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(Pk.lenn(rc), Pk.lenn(xs)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}, _ =>
  {Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)) == True{} : Bool}>>

def NUMN(+level: U32, +threads: U32, +rc: List<&2, U32>, +xs: List<&2, U32>, +pp: U32, +dd: U32,
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat}, +hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool})
    -> {U32.to_nat((pp - dd : U32)) == Pk.lenn(xs) : Nat}:
  +D = G0.DD(level, threads)
  +Rr = Lk.rev_onto(xs, rc)
  +X = Pk.lenn(xs)
  +Ac = Pk.lenn(rc)
  +eR = Equal.trans(Nat, Pk.lenn(Rr), Nat.add(X, Ac), Nat.add(Ac, X), Lk.ro.len(xs, rc), Nt.add.comm(X, Ac))
  +ePP = Equal.trans(Nat, U32.to_nat(pp), Pk.lenn(Rr), Nat.add(Ac, X), hP, eR)
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pp), U32.to_nat(dd)), Nat.is_lt(Nat.add(Ac, X), U32.to_nat(dd)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(dd)), U32.to_nat(pp), Nat.add(Ac, X), ePP),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Ac, X), U32.to_nat(dd)), Nat.is_lt(Nat.add(Ac, X), Ac), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Ac, X), z), U32.to_nat(dd), Ac, hdd),
      Nt.le.flip(Ac, Nat.add(Ac, X), Nt.le.addr(Ac, X))))
  +hn = Equal.trans(Nat, U32.to_nat((pp - dd : U32)), Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), X, Arr.BP.U.sub(pp, dd, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), Ac), X,
      Equal.trans(Nat, Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), Ac),
        Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(dd)), U32.to_nat(pp), Nat.add(Ac, X), ePP),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Ac, X), z), U32.to_nat(dd), Ac, hdd)),
      Arr.V.Sub.add(Ac, X)))
  +hlt = Arr.V.Lt.mono(Pk.lenn(Rr), 16n, Lk.Bd(D), hla)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(Ac, X), Lk.Bd(D)), Nat.is_lt(Pk.lenn(Rr), Lk.Bd(D)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(Ac, X), Pk.lenn(Rr), Equal.sym(Nat, Pk.lenn(Rr), Nat.add(Ac, X), eR)), hlt)
  +h2 = Arr.BP.lt.trans(D, 23n, 30n, H23(level, threads), {==})
  +evx = Lk.len.vd(xs, D, h2, Nt.lt.k(Ac, X, Lk.Bd(D), hb))
  +hok = BOK2(BL.len(xs), PY(threads), 15237120, Nt.le.rw(U32.to_nat(BL.len(xs)), X, U32.to_nat(PY(threads)), evx, hpay), PMAX(threads))
  +hx = Equal.trans(Bool, Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), X), R.batch_ok(xs)), Bool.and(True{}, R.batch_ok(xs)), True{},
    Equal.cong(Bool, Bool, z => Bool.and(z, R.batch_ok(xs)), Nat.is_eq(U32.to_nat(BL.len(xs)), X), True{},
      Equal.trans(Bool, Nat.is_eq(U32.to_nat(BL.len(xs)), X), Nat.is_eq(X, X), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, X), U32.to_nat(BL.len(xs)), X, evx), Pk.eq.refl(X))),
    hok)

  hn

def NUMB(+level: U32, +threads: U32, +rc: List<&2, U32>, +xs: List<&2, U32>, +pp: U32, +dd: U32,
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat}, +hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Pk.lenn(rc), Pk.lenn(xs)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}:
  +D = G0.DD(level, threads)
  +Rr = Lk.rev_onto(xs, rc)
  +X = Pk.lenn(xs)
  +Ac = Pk.lenn(rc)
  +eR = Equal.trans(Nat, Pk.lenn(Rr), Nat.add(X, Ac), Nat.add(Ac, X), Lk.ro.len(xs, rc), Nt.add.comm(X, Ac))
  +ePP = Equal.trans(Nat, U32.to_nat(pp), Pk.lenn(Rr), Nat.add(Ac, X), hP, eR)
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pp), U32.to_nat(dd)), Nat.is_lt(Nat.add(Ac, X), U32.to_nat(dd)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(dd)), U32.to_nat(pp), Nat.add(Ac, X), ePP),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Ac, X), U32.to_nat(dd)), Nat.is_lt(Nat.add(Ac, X), Ac), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Ac, X), z), U32.to_nat(dd), Ac, hdd),
      Nt.le.flip(Ac, Nat.add(Ac, X), Nt.le.addr(Ac, X))))
  +hn = Equal.trans(Nat, U32.to_nat((pp - dd : U32)), Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), X, Arr.BP.U.sub(pp, dd, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), Ac), X,
      Equal.trans(Nat, Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), Ac),
        Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(dd)), U32.to_nat(pp), Nat.add(Ac, X), ePP),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Ac, X), z), U32.to_nat(dd), Ac, hdd)),
      Arr.V.Sub.add(Ac, X)))
  +hlt = Arr.V.Lt.mono(Pk.lenn(Rr), 16n, Lk.Bd(D), hla)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(Ac, X), Lk.Bd(D)), Nat.is_lt(Pk.lenn(Rr), Lk.Bd(D)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(Ac, X), Pk.lenn(Rr), Equal.sym(Nat, Pk.lenn(Rr), Nat.add(Ac, X), eR)), hlt)
  +h2 = Arr.BP.lt.trans(D, 23n, 30n, H23(level, threads), {==})
  +evx = Lk.len.vd(xs, D, h2, Nt.lt.k(Ac, X, Lk.Bd(D), hb))
  +hok = BOK2(BL.len(xs), PY(threads), 15237120, Nt.le.rw(U32.to_nat(BL.len(xs)), X, U32.to_nat(PY(threads)), evx, hpay), PMAX(threads))
  +hx = Equal.trans(Bool, Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), X), R.batch_ok(xs)), Bool.and(True{}, R.batch_ok(xs)), True{},
    Equal.cong(Bool, Bool, z => Bool.and(z, R.batch_ok(xs)), Nat.is_eq(U32.to_nat(BL.len(xs)), X), True{},
      Equal.trans(Bool, Nat.is_eq(U32.to_nat(BL.len(xs)), X), Nat.is_eq(X, X), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, X), U32.to_nat(BL.len(xs)), X, evx), Pk.eq.refl(X))),
    hok)

  hb

def NUMX(+level: U32, +threads: U32, +rc: List<&2, U32>, +xs: List<&2, U32>, +pp: U32, +dd: U32,
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat}, +hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool})
    -> {Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)) == True{} : Bool}:
  +D = G0.DD(level, threads)
  +Rr = Lk.rev_onto(xs, rc)
  +X = Pk.lenn(xs)
  +Ac = Pk.lenn(rc)
  +eR = Equal.trans(Nat, Pk.lenn(Rr), Nat.add(X, Ac), Nat.add(Ac, X), Lk.ro.len(xs, rc), Nt.add.comm(X, Ac))
  +ePP = Equal.trans(Nat, U32.to_nat(pp), Pk.lenn(Rr), Nat.add(Ac, X), hP, eR)
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pp), U32.to_nat(dd)), Nat.is_lt(Nat.add(Ac, X), U32.to_nat(dd)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(dd)), U32.to_nat(pp), Nat.add(Ac, X), ePP),
    Equal.trans(Bool, Nat.is_lt(Nat.add(Ac, X), U32.to_nat(dd)), Nat.is_lt(Nat.add(Ac, X), Ac), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Ac, X), z), U32.to_nat(dd), Ac, hdd),
      Nt.le.flip(Ac, Nat.add(Ac, X), Nt.le.addr(Ac, X))))
  +hn = Equal.trans(Nat, U32.to_nat((pp - dd : U32)), Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), X, Arr.BP.U.sub(pp, dd, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), Ac), X,
      Equal.trans(Nat, Nat.sub(U32.to_nat(pp), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), U32.to_nat(dd)), Nat.sub(Nat.add(Ac, X), Ac),
        Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(dd)), U32.to_nat(pp), Nat.add(Ac, X), ePP),
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(Ac, X), z), U32.to_nat(dd), Ac, hdd)),
      Arr.V.Sub.add(Ac, X)))
  +hlt = Arr.V.Lt.mono(Pk.lenn(Rr), 16n, Lk.Bd(D), hla)
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(Ac, X), Lk.Bd(D)), Nat.is_lt(Pk.lenn(Rr), Lk.Bd(D)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(Ac, X), Pk.lenn(Rr), Equal.sym(Nat, Pk.lenn(Rr), Nat.add(Ac, X), eR)), hlt)
  +h2 = Arr.BP.lt.trans(D, 23n, 30n, H23(level, threads), {==})
  +evx = Lk.len.vd(xs, D, h2, Nt.lt.k(Ac, X, Lk.Bd(D), hb))
  +hok = BOK2(BL.len(xs), PY(threads), 15237120, Nt.le.rw(U32.to_nat(BL.len(xs)), X, U32.to_nat(PY(threads)), evx, hpay), PMAX(threads))
  +hx = Equal.trans(Bool, Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), X), R.batch_ok(xs)), Bool.and(True{}, R.batch_ok(xs)), True{},
    Equal.cong(Bool, Bool, z => Bool.and(z, R.batch_ok(xs)), Nat.is_eq(U32.to_nat(BL.len(xs)), X), True{},
      Equal.trans(Bool, Nat.is_eq(U32.to_nat(BL.len(xs)), X), Nat.is_eq(X, X), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, X), U32.to_nat(BL.len(xs)), X, evx), Pk.eq.refl(X))),
    hok)

  hx

# GF's fields up to acc0 / vo0 / hist (fin either)
def GFHT(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +vo: List<&2, U32>, +xs: List<&2, U32>, +cc: U32, +tt: U32, +nn: U32) -> Type:
  Sigma<&1, &1, {Crc32.list(cc, xs) == G0.crcs(0, CG1.snoc(bs, xs)) : U32}, _ =>
  Sigma<&1, &1, {(tt + nn : U32) == G0.tots(0, CG1.snoc(bs, xs)) : U32}, _ =>
  Sigma<&1, &1, {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, _ =>
  {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, Lk.rev_onto(xs, rc), vo) : List<&2, U32>}>>>

def GFC(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +vo: List<&2, U32>, +xs: List<&2, U32>, +cc: U32, +tt: U32, +nn: U32,
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>}, +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32}, +hn: {U32.to_nat(nn) == Pk.lenn(xs) : Nat},
    +hx: {Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)) == True{} : Bool})
    -> {Crc32.list(cc, xs) == G0.crcs(0, CG1.snoc(bs, xs)) : U32}:
  -LU = List<&2, U32>
  +Rr = Lk.rev_onto(xs, rc)
  +ecrc = Equal.trans(U32, Crc32.list(cc, xs), Crc32.list(G0.crcs(0, bs), xs), G0.crcs(0, CG1.snoc(bs, xs)),
    Equal.cong(U32, U32, z => Crc32.list(z, xs), cc, G0.crcs(0, bs), ecc), G1.CRS(bs, 0, xs))
  +enn = Equal.sym(U32, U32.from_nat(Pk.lenn(xs)), nn, Nt.hfl(nn, Pk.lenn(xs), hn))
  +etot = Equal.trans(U32, (tt + nn : U32), (G0.tots(0, bs) + nn : U32), G0.tots(0, CG1.snoc(bs, xs)),
    Equal.cong(U32, U32, z => (z + nn : U32), tt, G0.tots(0, bs), ett),
    Equal.trans(U32, (G0.tots(0, bs) + nn : U32), (G0.tots(0, bs) + U32.from_nat(Pk.lenn(xs)) : U32), G0.tots(0, CG1.snoc(bs, xs)),
      Equal.cong(U32, U32, z => (G0.tots(0, bs) + z : U32), nn, U32.from_nat(Pk.lenn(xs)), enn), G1.TTS(bs, 0, xs)))
  +eh = Equal.trans(LU, CG1.hist(CG1.snoc(bs, xs), []), Lk.rev_onto(xs, CG1.hist(bs, [])), List.append(&2, U32, Rr, vo), G1.HS(bs, xs, []),
    Equal.trans(LU, Lk.rev_onto(xs, CG1.hist(bs, [])), Lk.rev_onto(xs, Lk.lapp(rc, vo)), List.append(&2, U32, Rr, vo),
      Equal.cong(LU, LU, z => Lk.rev_onto(xs, z), CG1.hist(bs, []), Lk.lapp(rc, vo), hH),
      Equal.trans(LU, Lk.rev_onto(xs, Lk.lapp(rc, vo)), Lk.lapp(Rr, vo), List.append(&2, U32, Rr, vo), CG8F.ROL(xs, rc, vo), Equal.sym(LU, List.append(&2, U32, Rr, vo), Lk.lapp(Rr, vo), CG8F.APL(Rr, vo)))))

  ecrc

def GFT(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +vo: List<&2, U32>, +xs: List<&2, U32>, +cc: U32, +tt: U32, +nn: U32,
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>}, +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32}, +hn: {U32.to_nat(nn) == Pk.lenn(xs) : Nat},
    +hx: {Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)) == True{} : Bool})
    -> {(tt + nn : U32) == G0.tots(0, CG1.snoc(bs, xs)) : U32}:
  -LU = List<&2, U32>
  +Rr = Lk.rev_onto(xs, rc)
  +ecrc = Equal.trans(U32, Crc32.list(cc, xs), Crc32.list(G0.crcs(0, bs), xs), G0.crcs(0, CG1.snoc(bs, xs)),
    Equal.cong(U32, U32, z => Crc32.list(z, xs), cc, G0.crcs(0, bs), ecc), G1.CRS(bs, 0, xs))
  +enn = Equal.sym(U32, U32.from_nat(Pk.lenn(xs)), nn, Nt.hfl(nn, Pk.lenn(xs), hn))
  +etot = Equal.trans(U32, (tt + nn : U32), (G0.tots(0, bs) + nn : U32), G0.tots(0, CG1.snoc(bs, xs)),
    Equal.cong(U32, U32, z => (z + nn : U32), tt, G0.tots(0, bs), ett),
    Equal.trans(U32, (G0.tots(0, bs) + nn : U32), (G0.tots(0, bs) + U32.from_nat(Pk.lenn(xs)) : U32), G0.tots(0, CG1.snoc(bs, xs)),
      Equal.cong(U32, U32, z => (G0.tots(0, bs) + z : U32), nn, U32.from_nat(Pk.lenn(xs)), enn), G1.TTS(bs, 0, xs)))
  +eh = Equal.trans(LU, CG1.hist(CG1.snoc(bs, xs), []), Lk.rev_onto(xs, CG1.hist(bs, [])), List.append(&2, U32, Rr, vo), G1.HS(bs, xs, []),
    Equal.trans(LU, Lk.rev_onto(xs, CG1.hist(bs, [])), Lk.rev_onto(xs, Lk.lapp(rc, vo)), List.append(&2, U32, Rr, vo),
      Equal.cong(LU, LU, z => Lk.rev_onto(xs, z), CG1.hist(bs, []), Lk.lapp(rc, vo), hH),
      Equal.trans(LU, Lk.rev_onto(xs, Lk.lapp(rc, vo)), Lk.lapp(Rr, vo), List.append(&2, U32, Rr, vo), CG8F.ROL(xs, rc, vo), Equal.sym(LU, List.append(&2, U32, Rr, vo), Lk.lapp(Rr, vo), CG8F.APL(Rr, vo)))))

  etot

def GFHI(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +vo: List<&2, U32>, +xs: List<&2, U32>, +cc: U32, +tt: U32, +nn: U32,
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>}, +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32}, +hn: {U32.to_nat(nn) == Pk.lenn(xs) : Nat},
    +hx: {Bool.and(Nat.is_eq(U32.to_nat(BL.len(xs)), Pk.lenn(xs)), R.batch_ok(xs)) == True{} : Bool})
    -> {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, Lk.rev_onto(xs, rc), vo) : List<&2, U32>}:
  -LU = List<&2, U32>
  +Rr = Lk.rev_onto(xs, rc)
  +ecrc = Equal.trans(U32, Crc32.list(cc, xs), Crc32.list(G0.crcs(0, bs), xs), G0.crcs(0, CG1.snoc(bs, xs)),
    Equal.cong(U32, U32, z => Crc32.list(z, xs), cc, G0.crcs(0, bs), ecc), G1.CRS(bs, 0, xs))
  +enn = Equal.sym(U32, U32.from_nat(Pk.lenn(xs)), nn, Nt.hfl(nn, Pk.lenn(xs), hn))
  +etot = Equal.trans(U32, (tt + nn : U32), (G0.tots(0, bs) + nn : U32), G0.tots(0, CG1.snoc(bs, xs)),
    Equal.cong(U32, U32, z => (z + nn : U32), tt, G0.tots(0, bs), ett),
    Equal.trans(U32, (G0.tots(0, bs) + nn : U32), (G0.tots(0, bs) + U32.from_nat(Pk.lenn(xs)) : U32), G0.tots(0, CG1.snoc(bs, xs)),
      Equal.cong(U32, U32, z => (G0.tots(0, bs) + z : U32), nn, U32.from_nat(Pk.lenn(xs)), enn), G1.TTS(bs, 0, xs)))
  +eh = Equal.trans(LU, CG1.hist(CG1.snoc(bs, xs), []), Lk.rev_onto(xs, CG1.hist(bs, [])), List.append(&2, U32, Rr, vo), G1.HS(bs, xs, []),
    Equal.trans(LU, Lk.rev_onto(xs, CG1.hist(bs, [])), Lk.rev_onto(xs, Lk.lapp(rc, vo)), List.append(&2, U32, Rr, vo),
      Equal.cong(LU, LU, z => Lk.rev_onto(xs, z), CG1.hist(bs, []), Lk.lapp(rc, vo), hH),
      Equal.trans(LU, Lk.rev_onto(xs, Lk.lapp(rc, vo)), Lk.lapp(Rr, vo), List.append(&2, U32, Rr, vo), CG8F.ROL(xs, rc, vo), Equal.sym(LU, List.append(&2, U32, Rr, vo), Lk.lapp(Rr, vo), CG8F.APL(Rr, vo)))))

  eh

# a non-final batch holds more than 182 bytes: it ends past L - 266241, and
# L = dd + payload with the payload past 266423
def XBIG(b: Bool, +level: U32, +threads: U32, +rc: List<&2, U32>, +xs: List<&2, U32>, +pp: U32, +L: U32, +eb: {Nat.is_lt(182n, Pk.lenn(xs)) == b : Bool},
    +hL: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(PY(threads))) : Nat}, +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat},
    +hbnd: {U32.is_lt(L, (pp + 266241 : U32)) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}) -> {Nat.is_lt(182n, Pk.lenn(xs)) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      +D = G0.DD(level, threads)
      +X = Pk.lenn(xs)
      +R = Pk.lenn(rc)
      +P = U32.to_nat(PY(threads))
      +TL = U32.to_nat(L)
      +Xp = U32.to_nat(pp)
      +eXp = Equal.trans(Nat, Xp, Pk.lenn(Lk.rev_onto(xs, rc)), Nat.add(X, R), hP, Lk.ro.len(xs, rc))
      +hX = Nt.nlt.le(X, 182n, eb)
      +h1 = Nt.add.le.l(X, 182n, 266241n, hX)
      +h2 = Nt.le.rwb(Nat.add(X, 266241n), Nat.add(182n, 266241n), 266423n, Pk.eq.true(Nat.add(182n, 266241n), 266423n, {==}), h1)
      +h3 = Nt.lelt(Nat.add(X, 266241n), 266423n, P, h2, PBIG(threads))
      +h4 = Equal.trans(Bool, Nat.is_lt(Nat.add(R, Nat.add(X, 266241n)), Nat.add(R, P)), Nat.is_lt(Nat.add(X, 266241n), P), True{}, Arr.V.Lt.sh(R, Nat.add(X, 266241n), P), h3)
      +eQ = Equal.trans(Nat, Nat.add(Xp, 266241n), Nat.add(Nat.add(R, X), 266241n), Nat.add(R, Nat.add(X, 266241n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, 266241n), Xp, Nat.add(R, X), Equal.trans(Nat, Xp, Nat.add(X, R), Nat.add(R, X), eXp, Nt.add.comm(X, R))),
        Arr.C4.Nat.add_assoc(R, X, 266241n))
      +hQ = Equal.trans(Bool, Nat.is_lt(Nat.add(Xp, 266241n), TL), Nat.is_lt(Nat.add(R, Nat.add(X, 266241n)), Nat.add(R, P)), True{},
        Equal.trans(Bool, Nat.is_lt(Nat.add(Xp, 266241n), TL), Nat.is_lt(Nat.add(R, Nat.add(X, 266241n)), TL), Nat.is_lt(Nat.add(R, Nat.add(X, 266241n)), Nat.add(R, P)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(z, TL), Nat.add(Xp, 266241n), Nat.add(R, Nat.add(X, 266241n)), eQ),
          Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(R, Nat.add(X, 266241n)), z), TL, Nat.add(R, P), hL)), h4)
      +hQB = Arr.BP.lt.trans(Nat.add(Xp, 266241n), TL, Lk.Bd(D), hQ, Nt.lt.k(16n, TL, Lk.Bd(D), hBL))
      +eU = Lk.uadd(D, Arr.BP.lt.trans(D, 23n, 30n, H23(level, threads), {==}), pp, 266241, Xp, 266241n, {==}, Pk.eq.true(U32.to_nat(266241), 266241n, {==}), hQB)
      +hb3 = Equal.trans(Bool, Nat.is_lt(TL, Nat.add(Xp, 266241n)), Nat.is_lt(TL, U32.to_nat((pp + 266241 : U32))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(TL, z), Nat.add(Xp, 266241n), U32.to_nat((pp + 266241 : U32)), Equal.sym(Nat, U32.to_nat((pp + 266241 : U32)), Nat.add(Xp, 266241n), eU)),
        Nt.u.lt(L, (pp + 266241 : U32), hbnd))
      Arr.C1.Bool.clash.tf({Nat.is_lt(182n, Pk.lenn(xs)) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(TL, Nat.add(Xp, 266241n)), False{}, Equal.sym(Bool, Nat.is_lt(TL, Nat.add(Xp, 266241n)), True{}, hb3), Arr.V.Lt.asym(Nat.add(Xp, 266241n), TL, hQ)))

# the core, fin False
def TBCF2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +xs: List<&2, U32>, src: Tar.Cs, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +bxi: Tar.Bx,
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hbm: {G0.bmin(bs) == True{} : Bool}, +hxb: {Nat.is_lt(182n, Pk.lenn(xs)) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat}, +hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}, +h32: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, rc)), 32768n) == False{} : Bool}, +hby: {BL.bytes_ok(Lk.rev_onto(xs, rc)) == True{} : Bool},
    o: OSI(w, roots0, level, threads, L, src, sc, bxi, Lk.rev_onto(xs, rc), vo, ps), zx: G0.ZX(src, Lk.rev_onto(xs, rc), vo, w, roots0, sc))
    -> CG8F.PI(TGO(src, Lk.rev_onto(xs, rc), pp, False{}, sc, CZB(dd, cc, tt, bb, bad, level, threads), level, threads, ps, inp, out, th, tr, ms, log), G0.SB(level, bs, xs, False{}), G0.GF(level, threads, bs, xs, False{}, w, roots0, L)):
  match o:
    case (+fds, (+eps, os)):
      -LU = List<&2, U32>
      +D = G0.DD(level, threads)
      +Rr = Lk.rev_onto(xs, rc)
      +cap = U32.shln(1, D)
      +nn = (pp - dd : U32)
      +BX = CZB(dd, cc, tt, bb, bad, level, threads)
      +BX2 = Tar.bx_after(BX, Crc32.list(cc, xs), nn)
      +h23 = H23(level, threads)
      +h30 = Arr.BP.lt.trans(D, 23n, 30n, h23, {==})
      +hn = NUMN(level, threads, rc, xs, pp, dd, hdd, hpay, hP, hla)
      +hb = NUMB(level, threads, rc, xs, pp, dd, hdd, hpay, hP, hla)
      +hx = NUMX(level, threads, rc, xs, pp, dd, hdd, hpay, hP, hla)
      +ecrc = GFC(level, threads, bs, rc, vo, xs, cc, tt, nn, hH, hfit, ecc, ett, hn, hx)
      +etot = GFT(level, threads, bs, rc, vo, xs, cc, tt, nn, hH, hfit, ecc, ett, hn, hx)
      +eh = GFHI(level, threads, bs, rc, vo, xs, cc, tt, nn, hH, hfit, ecc, ett, hn, hx)
      +hfit2 = BFS(bs, xs, hfit, hx)
      +S = G0.SB(level, bs, xs, False{})
      -F = G0.GF(level, threads, bs, xs, False{}, w, roots0, L)
      +eBEF = CG2.BEF(src, D, xs, rc, cap, pp, False{}, sc, BX, h30, hb, hdd, hn)
      +hs0 = HSC(level, bs, out, rc, xs, False{}, dd, nn, D, hO, hC, hdd, hn, h23, G1.NZ(Pk.lenn(Rr), h32), hla)
      +hS = Equal.trans(LU, Lk.rev_onto(out, Lk.catb(Df.parts_list(Df.compress((Arr.AR.toArr(Pk.packr(D, Rr))), dd, nn, level, False{}), []), [])),
        Lk.lapp(CG1.hdb(level), Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, False{}))), S, hs0,
        Equal.cong(LU, LU, z => Lk.lapp(CG1.hdb(level), z), Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, False{})), CG1.npl(level, CG1.snoc(bs, xs), []),
          Equal.sym(LU, CG1.npl(level, CG1.snoc(bs, xs), []), Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, False{})), G1.NPS(level, bs, xs, []))))
      CG8F.TRG(Tar.Go, Tar.cb_fin(False{}, (Arr.AR.toArr(Pk.packr(D, Rr))), src, dd, nn, pp, sc, BX2), Tar.cb_mode(True{}, src, Words.Sink{(Arr.AR.toArr(Pk.packr(D, Rr))), cap, pp}, False{}, sc, BX),
        Equal.sym(Tar.Go, Tar.cb_mode(True{}, src, Words.Sink{(Arr.AR.toArr(Pk.packr(D, Rr))), cap, pp}, False{}, sc, BX), Tar.cb_fin(False{}, (Arr.AR.toArr(Pk.packr(D, Rr))), src, dd, nn, pp, sc, BX2), eBEF),
        z => CG8F.PI(Tar.m_turn(z, (Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})), S, F), CG8F.TRG(Tar.Gc, Tar.Gc{(Arr.AR.toArr(Pk.packr(D, Rr))), (Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(Rr), []))))}, Tar.carry_copy((Arr.AR.toArr(Pk.packr(D, Rr))), (pp - 32768 : U32), Array.new(U32, 13n, 0)),
        Equal.sym(Tar.Gc, Tar.carry_copy((Arr.AR.toArr(Pk.packr(D, Rr))), (pp - 32768 : U32), Array.new(U32, 13n, 0)), Tar.Gc{(Arr.AR.toArr(Pk.packr(D, Rr))), (Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(Rr), []))))}, CC2.D1(D, HD12(level, threads), h30, Rr, pp, hP, h32, hla, hby)),
        g => CG8F.PI(Tar.m_turn(Tar.cb_carry(g, src, dd, nn, sc, BX2), (Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})), S, F), CG8F.CBF(Df.parts_list(Df.compress((Arr.AR.toArr(Pk.packr(D, Rr))), dd, nn, level, False{}), []), Tar.KaNext{src, (Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(Rr), []))))}, sc, BX2, ps, inp, out, th, tr, ms, log, S, F, hS, {==}, ({==}, (ecrc, (etot, (hfit2, (G1.BMS(bs, xs, hbm, hxb), (Rr, (vo, (eh, (bxi, (fds, (eps, ({==}, (h32, (hby, (os, zx))))))))))))))))))

def TBCF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +xs: List<&2, U32>, src: Tar.Cs, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +bxi: Tar.Bx,
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hbm: {G0.bmin(bs) == True{} : Bool}, +hxb: {Nat.is_lt(182n, Pk.lenn(xs)) == True{} : Bool})
    -> TBPF(level, threads, bs, xs, out, vo, w, roots0, L, src, Lk.rev_onto(xs, rc), pp, sc, CZB(dd, cc, tt, bb, bad, level, threads), ps, inp, th, tr, ms, log, bxi):
  hP => hla => h32 => hby => o => zx => TBCF2(level, threads, bs, rc, out, vo, w, roots0, L, xs, src, pp, sc, dd, cc, tt, bb, bad, ps, inp, th, tr, ms, log, bxi, hO, hH, hC, hfit, ecc, ett, hdd, hpay, hbm, hxb, hP, hla, h32, hby, o, zx)

# the core, fin True
def TBCT2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +xs: List<&2, U32>, src: Tar.Cs, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +bxi: Tar.Bx,
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hbm: {G0.bmin(bs) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat}, +hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(Lk.rev_onto(xs, rc))) == True{} : Bool},
    o: GKI(w, roots0, level, threads, L, sc, bxi, Lk.rev_onto(xs, rc), vo, ps))
    -> CG8F.PI(TGO(src, Lk.rev_onto(xs, rc), pp, True{}, sc, CZB(dd, cc, tt, bb, bad, level, threads), level, threads, ps, inp, out, th, tr, ms, log), G0.SB(level, bs, xs, True{}), G0.GF(level, threads, bs, xs, True{}, w, roots0, L)):
  match o:
    case (+fds, (+eps, gk)):
      -LU = List<&2, U32>
      +D = G0.DD(level, threads)
      +Rr = Lk.rev_onto(xs, rc)
      +cap = U32.shln(1, D)
      +nn = (pp - dd : U32)
      +BX = CZB(dd, cc, tt, bb, bad, level, threads)
      +BX2 = Tar.bx_after(BX, Crc32.list(cc, xs), nn)
      +h23 = H23(level, threads)
      +h30 = Arr.BP.lt.trans(D, 23n, 30n, h23, {==})
      +hn = NUMN(level, threads, rc, xs, pp, dd, hdd, hpay, hP, hla)
      +hb = NUMB(level, threads, rc, xs, pp, dd, hdd, hpay, hP, hla)
      +hx = NUMX(level, threads, rc, xs, pp, dd, hdd, hpay, hP, hla)
      +ecrc = GFC(level, threads, bs, rc, vo, xs, cc, tt, nn, hH, hfit, ecc, ett, hn, hx)
      +etot = GFT(level, threads, bs, rc, vo, xs, cc, tt, nn, hH, hfit, ecc, ett, hn, hx)
      +eh = GFHI(level, threads, bs, rc, vo, xs, cc, tt, nn, hH, hfit, ecc, ett, hn, hx)
      +hfit2 = BFS(bs, xs, hfit, hx)
      +S = G0.SB(level, bs, xs, True{})
      -F = G0.GF(level, threads, bs, xs, True{}, w, roots0, L)
      +eBEF = CG2.BEF(src, D, xs, rc, cap, pp, True{}, sc, BX, h30, hb, hdd, hn)
      +hS = HSC(level, bs, out, rc, xs, True{}, dd, nn, D, hO, hC, hdd, hn, h23, hne, hla)
      CG8F.TRG(Tar.Go, Tar.cb_fin(True{}, (Arr.AR.toArr(Pk.packr(D, Rr))), src, dd, nn, pp, sc, BX2), Tar.cb_mode(True{}, src, Words.Sink{(Arr.AR.toArr(Pk.packr(D, Rr))), cap, pp}, True{}, sc, BX),
        Equal.sym(Tar.Go, Tar.cb_mode(True{}, src, Words.Sink{(Arr.AR.toArr(Pk.packr(D, Rr))), cap, pp}, True{}, sc, BX), Tar.cb_fin(True{}, (Arr.AR.toArr(Pk.packr(D, Rr))), src, dd, nn, pp, sc, BX2), eBEF),
        z => CG8F.PI(Tar.m_turn(z, (Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})), S, F), CG8F.CBF(Df.parts_list(Df.compress((Arr.AR.toArr(Pk.packr(D, Rr))), dd, nn, level, True{}), []), Tar.KaTrailer{}, sc, BX2, ps, inp, out, th, tr, ms, log, S, F, hS, {==}, ({==}, (ecrc, (etot, (hfit2, (hbm, (Rr, (vo, (eh, (bxi, (fds, (eps, gk)))))))))))))

def TBCT(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +xs: List<&2, U32>, src: Tar.Cs, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +bxi: Tar.Bx,
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat}, +hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hbm: {G0.bmin(bs) == True{} : Bool})
    -> TBPT(level, threads, bs, xs, out, vo, w, roots0, L, src, Lk.rev_onto(xs, rc), pp, sc, CZB(dd, cc, tt, bb, bad, level, threads), ps, inp, th, tr, ms, log, bxi):
  hP => hla => hne => o => TBCT2(level, threads, bs, rc, out, vo, w, roots0, L, xs, src, pp, sc, dd, cc, tt, bb, bad, ps, inp, th, tr, ms, log, bxi, hO, hH, hC, hfit, ecc, ett, hdd, hpay, hbm, hP, hla, hne, o)
