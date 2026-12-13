# tar_entries, create half, gzip (bridge-gzo 27), step 8g5e: cg8g5d's ZPT,
# the end's zero phase at PNL{[], KaNext{src, dw}, sc, bx}, src = CsZero{left}
# (k of the 1024 zeros already out, k + left = 1024) or CsDone. One run step:
# cr_seed (cc D2: the dictionary rc1 = rev_onto(carry acc0, []) at 32768),
# cf_go over the left zeros (ZFILL: they fit, left <= 1024 < the payload,
# ZQ) to CsDone, CfFull fin True, the batch out: cg8g3a's TBCT at fin True
# with payload zeros(left) (the sink's array unchanged: AW.zr), as the typed
# parameter TBT (TBCT's type, restated). GK True: plain(ms, 1024) from ZX's
# plain(ms, k) (HPZ), rdall == entries by ce14 TEND with ZX's EJ at F, msok
# and the size bound by ce22 ENDB (T = arch_cap + 1).
#   ZPT_TB(tb: TBT()) : G5D.ZPT()
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./ce13.bend as CE13
import ./ce14.bend as CE14
import ./ce19.bend as CE19
import ./ce22.bend as CE22
import ./cc.bend as CC
import ./aw.bend as AW
import ./cr7.bend as C7
import ./cg1.bend as CG1
import ./cg3.bend as CG3
import ./cg5c.bend as CG5C
import ./cg7.bend as CG7
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8g5a.bend as G5A
import ./cg8g5d.bend as G5D

# The batch out at fin True (cg8g3a TBCT's type, restated; a parameter)
# --------------------------------------------------------------------

# a batch's payload at tar c's configuration (cfg_payload of C0 / Cz)
def PY(+th: U32) -> U32:
  (Tar.batch_chunk_budget(th) * 253952 : U32)

def TBT() -> Type:
  @level: U32 -> @threads: U32 -> @bs: List<&2, List<&2, U32>> -> @rc: List<&2, U32> -> @out: List<&2, U32> -> @vo: List<&2, U32> -> @w: Fs.World -> @roots0: List<&2, String> -> @L: U32 ->
  @xs: List<&2, U32> -> @src: Tar.Cs -> @pp: U32 -> @sc: Tar.Sc -> @dd: U32 -> @cc: U32 -> @tt: U32 -> @bb: U64.U64 -> @bad: Bool ->
  @ps: M.Ps -> @inp: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @ms: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> -> @bxi: Tar.Bx ->
  @hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>} ->
  @hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>} ->
  @hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>} ->
  @hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool} ->
  @ecc: {cc == G0.crcs(0, bs) : U32} -> @ett: {tt == G0.tots(0, bs) : U32} ->
  @hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat} -> @hpay: {Nat.is_lt(Pk.lenn(xs), 1n+U32.to_nat(PY(threads))) == True{} : Bool} ->
  @hbm: {G0.bmin(bs) == True{} : Bool} ->
  @hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(xs, rc)) : Nat} ->
  @hla: {Nat.is_lt(Nat.add(Pk.lenn(Lk.rev_onto(xs, rc)), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool} ->
  @hne: {Nat.is_lt(0n, Pk.lenn(Lk.rev_onto(xs, rc))) == True{} : Bool} ->
  @o: Sigma<&1, &1, List<&2, M.Fd>, fds => Sigma<&1, &1, {ps == M.Ps{w, fds} : M.Ps}, _ =>
      G0.GK(True{}, Tar.KaTrailer{}, sc, bxi, Lk.rev_onto(xs, rc), vo, fds, w, roots0, level, threads, L)>> ->
  CG8F.PI(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), Lk.rev_onto(xs, rc)), U32.shln(1, G0.DD(level, threads)), pp, True{}, sc, Tar.Bx{dd, cc, tt, bb, bad, CG5C.Cz(level, threads)}), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
    G0.SB(level, bs, xs, True{}), G0.GF(level, threads, bs, xs, True{}, w, roots0, L))

# The payload is more than 1024 bytes (threads enumeration, as cg5c CK1)
# ---------------------------------------------------------------------

def zqc(+c: U32) -> Bool:
  Bool.and(U32.is_lt(1024, ((32768 + (c * 253952 : U32) : U32) - 32768 : U32)), U32.is_lt(1024, (c * 253952 : U32)))

def zq(+th: U32) -> Bool:
  zqc(Tar.batch_chunk_budget(th))

def ZTK(+th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {zq(k) == True{} : Bool}) -> {zq(th) == True{} : Bool}:
  Equal.trans(Bool, zq(th), zq(k), True{}, Equal.cong(U32, Bool, t => zq(t), th, k, Nt.uinj(th, k, e)), hk)

def ZLO(n: Nat, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {zq(th) == True{} : Bool}:
  match n:
    case 0n:
      ZTK(th, 0, e, {==})
    case 1n:
      ZTK(th, 1, e, {==})
    case 2n:
      ZTK(th, 2, e, {==})
    case 3n:
      ZTK(th, 3, e, {==})
    case 4n:
      ZTK(th, 4, e, {==})
    case 5n:
      ZTK(th, 5, e, {==})
    case 6n:
      ZTK(th, 6, e, {==})
    case 7n:
      ZTK(th, 7, e, {==})
    case 8n:
      ZTK(th, 8, e, {==})
    case 9n:
      ZTK(th, 9, e, {==})
    case 10n:
      ZTK(th, 10, e, {==})
    case 11n:
      ZTK(th, 11, e, {==})
    case 12n:
      ZTK(th, 12, e, {==})
    case 13n:
      ZTK(th, 13, e, {==})
    case 14n:
      ZTK(th, 14, e, {==})
    case 15n:
      ZTK(th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({zq(th) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def ZSP(b: Bool, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {zq(th) == True{} : Bool}:
  match b:
    case True{}:
      ZLO(U32.to_nat(th), th, {==}, hb)
    case False{}:
      Equal.trans(Bool, zq(th), zqc(60), True{}, Equal.cong(U32, Bool, c => zqc(c), Tar.batch_chunk_budget(th), 60, CE19.B60(th, hb)), {==})

def ZQ(+th: U32) -> {zq(th) == True{} : Bool}:
  ZSP(Nat.is_lt(U32.to_nat(th), 16n), th, {==})

# Numbers
# -------

# n <= 1024 from k + n == 1024
def LLE(+k: Nat, +n: Nat, +hk: {Nat.add(k, n) == 1024n : Nat}) -> {Nat.is_lt(n, 1n+1024n) == True{} : Bool}:
  Nt.le.rwb(n, Nat.add(k, n), 1024n, hk, Nt.le.addl(k, n))

# n < to_nat X from n <= 1024 < X
def NLX(+n: Nat, +X: U32, +h1: {Nat.is_lt(n, 1n+1024n) == True{} : Bool}, +h2: {U32.is_lt(1024, X) == True{} : Bool}) -> {Nat.is_lt(n, U32.to_nat(X)) == True{} : Bool}:
  +h3 = Nt.u.lt(1024, X, h2)
  +h4 = Nt.lt.rw(1024n, U32.to_nat(1024), U32.to_nat(X), Equal.sym(Nat, U32.to_nat(1024), 1024n, Pk.eq.true(U32.to_nat(1024), 1024n, {==})), h3)
  Nt.le.lt(n, 1024n, U32.to_nat(X), h1, h4)

# u < X as U32s from to_nat u <= 1024 < X
def ULX(+u: U32, +X: U32, +h1: {Nat.is_lt(U32.to_nat(u), 1n+1024n) == True{} : Bool}, +h2: {U32.is_lt(1024, X) == True{} : Bool}) -> {U32.is_lt(u, X) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(u, X), Nat.is_lt(U32.to_nat(u), U32.to_nat(X)), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(u), U32.to_nat(X)), U32.is_lt(u, X), Lk.u.lt(u, X)), NLX(U32.to_nat(u), X, h1, h2))

def NSS(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      NSS(p)

# x - x == 0 as U32s (from PTF's sub fact)
def USS(+x: U32, +e1: {U32.to_nat((x - x : U32)) == Nat.sub(U32.to_nat(x), U32.to_nat(x)) : Nat}) -> {U32.is_eq((x - x : U32), 0) == True{} : Bool}:
  +e2 = Equal.trans(Nat, U32.to_nat((x - x : U32)), Nat.sub(U32.to_nat(x), U32.to_nat(x)), 0n, e1, NSS(U32.to_nat(x)))
  +e3 = Equal.trans(Nat, U32.to_nat((x - x : U32)), 0n, U32.to_nat(0), e2, Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero()))
  Equal.cong(U32, Bool, z => U32.is_eq(z, 0), (x - x : U32), 0, Nt.uinj((x - x : U32), 0, e3))

# The fill over the end's zeros
# -----------------------------

def CDN(f: Nat, m: Bool, -A: Array<U32>, +cap: U32, +pos: U32, +lim: U32)
    -> {Tar.cf_go(f, m, Tar.CsDone{}, Words.Sink{A, cap, pos}, lim) == Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, pos}, True{}} : Tar.Cf}:
  match f:
    case 0n:
      match m:
        case True{}:
          {==}
        case False{}:
          {==}
    case 1n+p:
      match m:
        case True{}:
          {==}
        case False{}:
          {==}

def ZF0(d: Bool, +hd: {d == True{} : Bool}, +m: Bool, -A: Array<U32>, +cap: U32, +pos: U32, +nl: U32, +lim: U32)
    -> {Tar.cf_go(16383n, m, Bool.pick(Tar.Cs, d, Tar.CsDone{}, Tar.CsZero{nl}), Words.Sink{A, cap, pos}, lim) == Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, pos}, True{}} : Tar.Cf}:
  match d:
    case True{}:
      CDN(16383n, m, A, cap, pos, lim)
    case False{}:
      Arr.C1.Bool.clash.ft({Tar.cf_go(16383n, m, Tar.CsZero{nl}, Words.Sink{A, cap, pos}, lim) == Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, pos}, True{}} : Tar.Cf}, hd)

def ZF1(c: Bool, +hc: {c == True{} : Bool}, -A: Array<U32>, +cap: U32, +left: U32, +lim: U32, +hz: {U32.is_eq((left - left : U32), 0) == True{} : Bool})
    -> {Tar.cf_go(16383n, U32.is_lt((32768 + Tar.pick(c, left, (lim - 32768 : U32)) : U32), lim),
          Bool.pick(Tar.Cs, U32.is_eq((left - Tar.pick(c, left, (lim - 32768 : U32)) : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - Tar.pick(c, left, (lim - 32768 : U32)) : U32)}),
          Words.Sink{A, cap, (32768 + Tar.pick(c, left, (lim - 32768 : U32)) : U32)}, lim)
        == Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, (32768 + left : U32)}, True{}} : Tar.Cf}:
  match c:
    case True{}:
      ZF0(U32.is_eq((left - left : U32), 0), hz, U32.is_lt((32768 + left : U32), lim), A, cap, (32768 + left : U32), (left - left : U32), lim)
    case False{}:
      Arr.C1.Bool.clash.ft({Tar.cf_go(16383n, U32.is_lt((32768 + (lim - 32768 : U32) : U32), lim),
          Bool.pick(Tar.Cs, U32.is_eq((left - (lim - 32768 : U32) : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - (lim - 32768 : U32) : U32)}),
          Words.Sink{A, cap, (32768 + (lim - 32768 : U32) : U32)}, lim) == Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, (32768 + left : U32)}, True{}} : Tar.Cf}, hc)

# the take at 32768 is all of left
def PTT(+ll: U32, +pp: U32, +lim: U32, +hc: {U32.is_lt(ll, (lim - pp : U32)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(lim)) == True{} : Bool})
    -> CE4.PTF(ll, pp, lim, ll):
  CE4.PTc(True{}, ll, pp, lim, hc, hl)

# left zeros from 32768, left < lim - 32768: CsDone, fin True, pos 32768 + left
def ZFILL(-A: Array<U32>, +cap: U32, +left: U32, +lim: U32, +hc: {U32.is_lt(left, (lim - 32768 : U32)) == True{} : Bool}, +hz: {U32.is_eq((left - left : U32), 0) == True{} : Bool})
    -> {Tar.cf_go(16384n, True{}, Tar.CsZero{left}, Words.Sink{A, cap, 32768}, lim) == Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, (32768 + left : U32)}, True{}} : Tar.Cf}:
  ZF1(U32.is_lt(left, (lim - 32768 : U32)), hc, A, cap, left, lim, hz)

# Lists
# -----

def APN(xs: List<&2, U32>) -> {BL.app(xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, BL.app(t, []), t, APN(t))

def ZZ(k: Nat, +n: Nat) -> {Lk.lapp(BL.zeros(k), BL.zeros(n)) == BL.zeros(Nat.add(k, n)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, Lk.lapp(BL.zeros(p), BL.zeros(n)), BL.zeros(Nat.add(p, n)), ZZ(p, n))

def APZ(t: List<&2, U32>, +k: Nat, +n: Nat) -> {Lk.lapp(BL.app(t, BL.zeros(k)), BL.zeros(n)) == BL.app(t, BL.zeros(Nat.add(k, n))) : List<&2, U32>}:
  match t:
    case Nil{}:
      ZZ(k, n)
    case Con{+h, tl}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, Lk.lapp(BL.app(tl, BL.zeros(k)), BL.zeros(n)), BL.app(tl, BL.zeros(Nat.add(k, n))), APZ(tl, k, n))

# the last batch's history: the seeded dictionary, then n zeros, is whole members and 1024 zeros
def HPZ(+acc0: List<&2, U32>, +vo0: List<&2, U32>, +ms: List<&2, CE1.Mm>, +k: Nat, +n: Nat,
    +hp: {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, k) : List<&2, U32>}, +hk: {Nat.add(k, n) == 1024n : Nat})
    -> {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(n), Lk.rev_onto(R.carry(acc0), [])), CG7.vn(acc0, vo0)), []) == CE2.plain(ms, 1024n) : List<&2, U32>}:
  -LU = List<&2, U32>
  +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
  +Z = {BL.zeros(n) : List<&2, U32>}
  +VN = {CG7.vn(acc0, vo0) : List<&2, U32>}
  +AV = {List.append(&2, U32, acc0, vo0) : List<&2, U32>}
  +A1 = {Lk.rev_onto(Z, RC1) : List<&2, U32>}
  +TB = {CE2.tarb(ms) : List<&2, U32>}
  +e1 = CG7.RAPP(A1, VN, [])
  +e23 = Equal.trans(LU, Lk.rev_onto(A1, []), Lk.rev_onto(RC1, BL.app(Z, [])), Lk.rev_onto(RC1, Z), CE4.RR(Z, RC1, []),
    Equal.cong(LU, LU, y => Lk.rev_onto(RC1, y), BL.app(Z, []), Z, APN(Z)))
  +e4 = Equal.cong(LU, LU, y => Lk.rev_onto(VN, y), Lk.rev_onto(A1, []), Lk.rev_onto(RC1, Z), e23)
  +e5 = CG7.SEEDHO(acc0, vo0, Z, Lk.rev_onto(AV, Z), {==})
  +e6 = CG8F.ROL(AV, [], Z)
  +e7 = Equal.cong(LU, LU, y => Lk.lapp(y, Z), Lk.rev_onto(AV, []), CE2.plain(ms, k), hp)
  +e8 = APZ(TB, k, n)
  +e9 = Equal.cong(Nat, LU, m => BL.app(TB, BL.zeros(m)), Nat.add(k, n), 1024n, hk)
  +X1 = {Lk.rev_onto(VN, Lk.rev_onto(A1, [])) : List<&2, U32>}
  +X2 = {Lk.rev_onto(VN, Lk.rev_onto(RC1, Z)) : List<&2, U32>}
  +X3 = {Lk.rev_onto(AV, Z) : List<&2, U32>}
  +X4 = {Lk.lapp(Lk.rev_onto(AV, []), Z) : List<&2, U32>}
  +X5 = {Lk.lapp(CE2.plain(ms, k), Z) : List<&2, U32>}
  +X6 = {BL.app(TB, BL.zeros(Nat.add(k, n))) : List<&2, U32>}
  Equal.trans(LU, Lk.rev_onto(List.append(&2, U32, A1, VN), []), X1, CE2.plain(ms, 1024n), e1,
    Equal.trans(LU, X1, X2, CE2.plain(ms, 1024n), e4,
      Equal.trans(LU, X2, X3, CE2.plain(ms, 1024n), e5,
        Equal.trans(LU, X3, X4, CE2.plain(ms, 1024n), e6,
          Equal.trans(LU, X4, X5, CE2.plain(ms, 1024n), e7,
            Equal.trans(LU, X5, X6, CE2.plain(ms, 1024n), e8, e9))))))

# GK True's facts from ZX's TIE / EJ and the history
def GKT(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, +sc: Tar.Sc, +bxi: Tar.Bx, +a1: List<&2, U32>, +v1: List<&2, U32>,
    +fds: List<&2, M.Fd>, +level: U32, +threads: U32, +L: U32,
    tie: CE9.TIE(w, roots0, ms, xe, Tar.sc_tot(sc)), +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    +hP: {Lk.rev_onto(List.append(&2, U32, a1, v1), []) == CE2.plain(ms, 1024n) : List<&2, U32>})
    -> G0.GK(True{}, Tar.KaTrailer{}, sc, bxi, a1, v1, fds, w, roots0, level, threads, L):
  match tie:
    case (+pre, (+eO, (+er, (+etT, (+fO, (+hok, +hl)))))):
      +hrd = CE14.TEND(w, roots0, ms, xe, Tar.sc_tot(sc), pre, eO, er, etT, fO, (CE9.F(w, roots0), ({==}, (et, fr))))
      +hT = CE22.ENDB(ms, 1024n, xe, Tar.sc_tot(sc), 1024, Pk.eq.true(1024n, U32.to_nat(1024), {==}), hl, etT, fO, Tar.arch_cap(), {==})
      (ms, (hP, (hrd, (hok, (U64.add(Tar.arch_cap(), CE13.ONE()), ({==}, hT))))))

# The run step
# ------------

# m_run(0, T) at the zero source src (seeded at rc1, filled to pp by eF) is TBCT's batch out
def ZRUN(-T: Tar.Mt, src: Tar.Cs, -dw: Array<U32>, +sc: Tar.Sc, +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, -a: Array<U32>,
    +level: U32, +threads: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +rc: List<&2, U32>, +n: Nat, +pp: U32, -S: List<&2, U32>, -F: CG8F.FT(),
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +edw: {dw == Arr.AR.toArr(Pk.packr(13n, rc)) : Array<U32>},
    +hD: {Nat.is_lt(12n, G0.DD(level, threads)) == True{} : Bool}, +h30: {Nat.is_lt(G0.DD(level, threads), 30n) == True{} : Bool},
    +hn: {Pk.lenn(rc) == 32768n : Nat},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, G0.DD(level, threads)) : U32},
    +eF: {Tar.cf_go(16384n, True{}, src, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), rc)), Tar.cfg_cap(CE19.C0(level, threads)), 32768}, CG5C.L1(level, threads))
          == Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), rc)), Tar.cfg_cap(CE19.C0(level, threads)), pp}, True{}} : Tar.Cf},
    res: CG8F.PI(Tar.m_turn(CG3.TBG(Tar.CsDone{}, Pk.packr(G0.DD(level, threads), Lk.rev_onto(BL.zeros(n), rc)), U32.shln(1, G0.DD(level, threads)), pp, True{}, sc, Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)}), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}), S, F))
    -> CG8F.PI(Tar.m_run(0n, T), S, F):
  +D = G0.DD(level, threads)
  -MW = {Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log} : Tar.Mw}
  -BX = {Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)} : Tar.Bx}
  -B32 = {Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)} : Tar.Bx}
  %Equal.sym(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, BX}, Tar.Mr{Tar.AArr{a}, MW, False{}}}, eT) : CG8F.PI(Tar.m_run(0n, _), S, F)
  %Equal.sym(Array<U32>, dw, Arr.AR.toArr(Pk.packr(13n, rc)), edw) : CG8F.PI(Tar.m_run(0n, Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, _}, sc, BX}, Tar.Mr{Tar.AArr{a}, MW, False{}}}), S, F)
  %Equal.sym(Array<U32>, Array.new(U32, D, 0), Arr.AR.toArr(Pk.Zt(D)), Pk.Zt.new(D)) : CG8F.PI(Tar.m_turn(Tar.cr_seed(Tar.gc_pair(Tar.carry_copy(Arr.AR.toArr(Pk.packr(13n, rc)), 0, _)), src, sc, BX), MW), S, F)
  %Equal.sym(Tar.Gc, Tar.carry_copy(Arr.AR.toArr(Pk.packr(13n, rc)), 0, Arr.AR.toArr(Pk.Zt(D))), Tar.Gc{Arr.AR.toArr(Pk.packr(13n, rc)), Arr.AR.toArr(Pk.packr(D, rc))}, CC.D2(D, hD, h30, rc, hn)) : CG8F.PI(Tar.m_turn(Tar.cr_seed(Tar.gc_pair(_), src, sc, BX), MW), S, F)
  %Equal.sym(Tar.Cf, Tar.cf_go(16384n, True{}, src, Words.Sink{Arr.AR.toArr(Pk.packr(D, rc)), Tar.cfg_cap(CE19.C0(level, threads)), 32768}, CG5C.L1(level, threads)),
     Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(Pk.packr(D, rc)), Tar.cfg_cap(CE19.C0(level, threads)), pp}, True{}}, eF) : CG8F.PI(Tar.m_turn(Tar.cf_next(_, sc, B32, Tar.sc_done(sc)), MW), S, F)
  %AW.zr(D, n, rc) : CG8F.PI(Tar.m_turn(Tar.cb_mode(True{}, Tar.CsDone{}, Words.Sink{Arr.AR.toArr(_), Tar.cfg_cap(CE19.C0(level, threads)), pp}, True{}, sc, B32), MW), S, F)
  %Equal.sym(U32, Tar.cfg_cap(CE19.C0(level, threads)), U32.shln(1, D), hcap) : CG8F.PI(Tar.m_turn(Tar.cb_mode(True{}, Tar.CsDone{}, Words.Sink{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(BL.zeros(n), rc))), _, pp}, True{}, sc, B32), MW), S, F)
  res

# The zero phase
# --------------

# generic: the fill eF lands at CsDone / pp after n zeros; TBCT, then ZRUN
def ZPG(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat,
    -T: Tar.Mt, src: Tar.Cs, -dw: Array<U32>, +sc: Tar.Sc, +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, -a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    +ecc: {crc == G0.crcs(0, CG1.snoc(bs, xs)) : U32}, +ett: {total == G0.tots(0, CG1.snoc(bs, xs)) : U32},
    +hfit: {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, +hmf: {G0.bmf(bs, xs, False{}) == True{} : Bool},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +eh: {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, acc0, vo0) : List<&2, U32>},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +edw: {dw == Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))) : Array<U32>}, +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, ms, xe, Tar.sc_tot(sc)),
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    +n: Nat, +pp: U32,
    +hD: {Nat.is_lt(12n, G0.DD(level, threads)) == True{} : Bool}, +h30: {Nat.is_lt(G0.DD(level, threads), 30n) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, G0.DD(level, threads)) : U32},
    +eF: {Tar.cf_go(16384n, True{}, src, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), Lk.rev_onto(R.carry(acc0), []))), Tar.cfg_cap(CE19.C0(level, threads)), 32768}, CG5C.L1(level, threads))
          == Tar.CfFull{Tar.CsDone{}, Words.Sink{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), Lk.rev_onto(R.carry(acc0), []))), Tar.cfg_cap(CE19.C0(level, threads)), pp}, True{}} : Tar.Cf},
    +hP: {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(BL.zeros(n), Lk.rev_onto(R.carry(acc0), []))) : Nat},
    +hpp: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool},
    +hpay: {Nat.is_lt(Pk.lenn(BL.zeros(n)), 1n+U32.to_nat(PY(threads))) == True{} : Bool},
    +hP2: {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(n), Lk.rev_onto(R.carry(acc0), [])), CG7.vn(acc0, vo0)), []) == CE2.plain(ms, 1024n) : List<&2, U32>},
    tb: TBT())
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  -LU = List<&2, U32>
  +D = G0.DD(level, threads)
  +L1 = CG5C.L1(level, threads)
  +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
  +TK = {List.take(&2, U32, acc0, 32768n) : List<&2, U32>}
  +VN = {CG7.vn(acc0, vo0) : List<&2, U32>}
  +AV = {List.append(&2, U32, acc0, vo0) : List<&2, U32>}
  +H = {CG1.hist(CG1.snoc(bs, xs), []) : List<&2, U32>}
  +Z = {BL.zeros(n) : List<&2, U32>}
  +A1 = {Lk.rev_onto(Z, RC1) : List<&2, U32>}
  +hn = G5A.RCN(acc0, h32)
  +hH = Equal.trans(LU, H, AV, Lk.lapp(RC1, VN), eh,
    Equal.trans(LU, AV, Lk.lapp(TK, VN), Lk.lapp(RC1, VN), G5D.TDA(acc0, 32768n, vo0),
      Equal.cong(LU, LU, y => Lk.lapp(y, VN), TK, RC1, Equal.sym(LU, RC1, TK, CG7.RC(acc0)))))
  +hC = Equal.trans(LU, Lk.rev_onto(R.carry(H), []), Lk.rev_onto(R.carry(AV), []), RC1,
    Equal.cong(LU, LU, y => Lk.rev_onto(R.carry(y), []), H, AV, eh),
    Equal.trans(LU, Lk.rev_onto(R.carry(AV), []), List.take(&2, U32, AV, 32768n), RC1, CG7.RC(AV),
      Equal.trans(LU, List.take(&2, U32, AV, 32768n), TK, RC1, G5D.TKA(acc0, 32768n, vo0, h32), Equal.sym(LU, RC1, TK, CG7.RC(acc0)))))
  +hdd = Equal.trans(Nat, U32.to_nat(32768), 32768n, Pk.lenn(RC1), Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, Pk.lenn(RC1), 32768n, hn))
  +hA = Nt.le.rw(Pk.lenn(A1), U32.to_nat(pp), U32.to_nat(L1), Equal.sym(Nat, U32.to_nat(pp), Pk.lenn(A1), hP), hpp)
  +hB = Nt.add.le.l(Pk.lenn(A1), U32.to_nat(L1), 16n, hA)
  +hC2 = Nt.lt.rw(Nat.add(U32.to_nat(L1), 16n), Nat.add(16n, U32.to_nat(L1)), Lk.Bd(D), Nt.add.comm(U32.to_nat(L1), 16n), hBL)
  +hla = Nt.le.lt(Nat.add(Pk.lenn(A1), 16n), Nat.add(U32.to_nat(L1), 16n), Lk.Bd(D), hB, hC2)
  +hr1 = Nt.lt.sub2(0n, Pk.lenn(RC1), 32768n, hn, {==})
  +hr2 = Nt.le.rwb(Pk.lenn(RC1), Nat.add(Pk.lenn(Z), Pk.lenn(RC1)), Pk.lenn(A1), Equal.sym(Nat, Pk.lenn(A1), Nat.add(Pk.lenn(Z), Pk.lenn(RC1)), Lk.ro.len(Z, RC1)), Nt.le.addl(Pk.lenn(Z), Pk.lenn(RC1)))
  +hne = Nt.LTLE(0n, Pk.lenn(RC1), Pk.lenn(A1), hr1, hr2)
  gk = GKT(w, roots0, ms, xe, sc, bxi, A1, VN, fds, level, threads, L1, tie, et, fr, hP2)
  res = tb(level, threads, CG1.snoc(bs, xs), RC1, out, VN, w, roots0, L1, Z, Tar.CsDone{}, pp, sc, 32768, crc, total, base, bad, ps, inp, th, tr, mu, log, bxi,
    hS, hH, hC, hfit, ecc, ett, hdd, hpay, hmf, hP, hla, hne, (fds, (eps, gk)))
  (Z, ZRUN(T, src, dw, sc, dict, crc, total, base, bad, a, level, threads, ps, inp, out, th, tr, mu, log, RC1, n, pp,
    G0.SB(level, CG1.snoc(bs, xs), Z, True{}), G0.GF(level, threads, CG1.snoc(bs, xs), Z, True{}, w, roots0, L1), eT, edw, hD, h30, hn, hcap, eF, res))

# CsZero{left}: the left zeros fit (left <= 1024 < the payload)
def ZPZ3(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat,
    -T: Tar.Mt, +left: U32, -dw: Array<U32>, +sc: Tar.Sc, +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, -a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsZero{left}, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    +ecc: {crc == G0.crcs(0, CG1.snoc(bs, xs)) : U32}, +ett: {total == G0.tots(0, CG1.snoc(bs, xs)) : U32},
    +hfit: {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, +hmf: {G0.bmf(bs, xs, False{}) == True{} : Bool},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +eh: {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, acc0, vo0) : List<&2, U32>},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +edw: {dw == Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))) : Array<U32>}, +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, +k: Nat, tie: CE9.TIE(w, roots0, ms, xe, Tar.sc_tot(sc)),
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    +hp: {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, k) : List<&2, U32>}, +hk: {Nat.add(k, U32.to_nat(left)) == 1024n : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +hl: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, G0.DD(level, threads)) : U32},
    +hD: {Nat.is_lt(12n, G0.DD(level, threads)) == True{} : Bool}, +h30: {Nat.is_lt(G0.DD(level, threads), 30n) == True{} : Bool},
    tb: TBT(),
    +hle: {Nat.is_lt(U32.to_nat(left), 1n+1024n) == True{} : Bool}, +hq2: {U32.is_lt(1024, PY(threads)) == True{} : Bool},
    +hc: {U32.is_lt(left, (CG5C.L1(level, threads) - 32768 : U32)) == True{} : Bool}, pt: CE4.PTF(left, 32768, CG5C.L1(level, threads), left))
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  match pt:
    case (+e1, (+e2, (+e3, +e4))):
      +D = G0.DD(level, threads)
      +L1 = CG5C.L1(level, threads)
      +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
      +n = U32.to_nat(left)
      +pp = (32768 + left : U32)
      +hn = G5A.RCN(acc0, h32)
      +hdd = Equal.trans(Nat, U32.to_nat(32768), 32768n, Pk.lenn(RC1), Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, Pk.lenn(RC1), 32768n, hn))
      +hz = USS(left, e1)
      +eF = ZFILL(Arr.AR.toArr(Pk.packr(D, RC1)), Tar.cfg_cap(CE19.C0(level, threads)), left, L1, hc, hz)
      +hP = CE5.ZP(RC1, 32768, pp, n, hdd, e3)
      +hpp = Nt.le.rw(U32.to_nat(pp), Nat.add(U32.to_nat(32768), n), U32.to_nat(L1), e3, e4)
      +hpay = Nt.le.rw(Pk.lenn(BL.zeros(n)), n, U32.to_nat(PY(threads)), CE4.LZ(n), Nt.lt.le1(n, U32.to_nat(PY(threads)), NLX(n, PY(threads), hle, hq2)))
      +hP2 = HPZ(acc0, vo0, ms, k, n, hp, hk)
      ZPG(level, threads, bs, xs, w, roots0, U, T, Tar.CsZero{left}, dw, sc, dict, crc, total, base, bad, a, ps, inp, out, th, tr, mu, log,
        eT, hS, ecc, ett, hfit, hmf, acc0, vo0, eh, bxi, fds, eps, edw, h32, ms, xe, tie, et, fr, n, pp, hD, h30, hBL, hcap, eF, hP, hpp, hpay, hP2, tb)


def ZPZ2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat,
    -T: Tar.Mt, +left: U32, -dw: Array<U32>, +sc: Tar.Sc, +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, -a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsZero{left}, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    +ecc: {crc == G0.crcs(0, CG1.snoc(bs, xs)) : U32}, +ett: {total == G0.tots(0, CG1.snoc(bs, xs)) : U32},
    +hfit: {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, +hmf: {G0.bmf(bs, xs, False{}) == True{} : Bool},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +eh: {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, acc0, vo0) : List<&2, U32>},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +edw: {dw == Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))) : Array<U32>}, +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, +k: Nat, tie: CE9.TIE(w, roots0, ms, xe, Tar.sc_tot(sc)),
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    +hp: {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, k) : List<&2, U32>}, +hk: {Nat.add(k, U32.to_nat(left)) == 1024n : Nat},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +hl: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, G0.DD(level, threads)) : U32},
    +hD: {Nat.is_lt(12n, G0.DD(level, threads)) == True{} : Bool}, +h30: {Nat.is_lt(G0.DD(level, threads), 30n) == True{} : Bool},
    tb: TBT())
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  +D = G0.DD(level, threads)
  +L1 = CG5C.L1(level, threads)
  +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
  +n = U32.to_nat(left)
  +pp = (32768 + left : U32)
  +hn = G5A.RCN(acc0, h32)
  +hdd = Equal.trans(Nat, U32.to_nat(32768), 32768n, Pk.lenn(RC1), Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, Pk.lenn(RC1), 32768n, hn))
  +hle = LLE(k, n, hk)
  +hq = ZQ(threads)
  +hq1 = Arr.BP.and.l(U32.is_lt(1024, (L1 - 32768 : U32)), U32.is_lt(1024, PY(threads)), hq)
  +hq2 = Arr.BP.and.r(U32.is_lt(1024, (L1 - 32768 : U32)), U32.is_lt(1024, PY(threads)), hq)
  +hc = ULX(left, (L1 - 32768 : U32), hle, hq1)
  ZPZ3(level, threads, bs, xs, w, roots0, U, T, left, dw, sc, dict, crc, total, base, bad, a, ps, inp, out, th, tr, mu, log, eT, hS, ecc, ett, hfit, hmf, acc0, vo0, eh, bxi, fds, eps, edw, h32, ms, xe, k, tie, et, fr, hp, hk, hBL, hl, hcap, hD, h30, tb, hle, hq2, hc, PTT(left, 32768, L1, hc, hl))

# zero fill facts, stated generically (no literal is expanded)
def ZH0(+pp: U32, +X: List<&2, U32>, +h: {U32.to_nat(pp) == Pk.lenn(X) : Nat}) -> {U32.to_nat(pp) == Pk.lenn(Lk.rev_onto(BL.zeros(0n), X)) : Nat}:
  h

def ZPY(+X: U32) -> {Nat.is_lt(Pk.lenn(BL.zeros(0n)), 1n+U32.to_nat(X)) == True{} : Bool}:
  {==}

# CsDone: nothing to fill, the batch is the dictionary alone
def ZPD2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat,
    -T: Tar.Mt, -dw: Array<U32>, +sc: Tar.Sc, +dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, -a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsDone{}, dw}, sc, Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    +ecc: {crc == G0.crcs(0, CG1.snoc(bs, xs)) : U32}, +ett: {total == G0.tots(0, CG1.snoc(bs, xs)) : U32},
    +hfit: {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, +hmf: {G0.bmf(bs, xs, False{}) == True{} : Bool},
    +acc0: List<&2, U32>, +vo0: List<&2, U32>, +eh: {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, acc0, vo0) : List<&2, U32>},
    +bxi: Tar.Bx, +fds: List<&2, M.Fd>, +eps: {ps == M.Ps{w, fds} : M.Ps},
    +edw: {dw == Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))) : Array<U32>}, +h32: {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, ms, xe, Tar.sc_tot(sc)),
    +et: {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, +fr: {C7.rfit(CE9.F(w, roots0)) == True{} : Bool},
    +hp: {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, 1024n) : List<&2, U32>},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +hl: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool},
    +hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, G0.DD(level, threads)) : U32},
    +hD: {Nat.is_lt(12n, G0.DD(level, threads)) == True{} : Bool}, +h30: {Nat.is_lt(G0.DD(level, threads), 30n) == True{} : Bool},
    tb: TBT())
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  +D = G0.DD(level, threads)
  +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
  +hn = G5A.RCN(acc0, h32)
  +hdd = Equal.trans(Nat, U32.to_nat(32768), 32768n, Pk.lenn(RC1), Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, Pk.lenn(RC1), 32768n, hn))
  +eF = CDN(16384n, True{}, Arr.AR.toArr(Pk.packr(D, RC1)), Tar.cfg_cap(CE19.C0(level, threads)), 32768, CG5C.L1(level, threads))
  +hP2 = HPZ(acc0, vo0, ms, 1024n, 0n, hp, Arr.C4.Nat.add_zero(1024n))
  ZPG(level, threads, bs, xs, w, roots0, U, T, Tar.CsDone{}, dw, sc, dict, crc, total, base, bad, a, ps, inp, out, th, tr, mu, log,
    eT, hS, ecc, ett, hfit, hmf, acc0, vo0, eh, bxi, fds, eps, edw, h32, ms, xe, tie, et, fr, 0n, 32768, hD, h30, hBL, hcap, eF, ZH0(32768, RC1, hdd), hl, ZPY(PY(threads)), hP2, tb)

# GF False's fields at a zero source, then CFG1's facts
def ZPZ(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    -T: Tar.Mt, +left: U32, dw: Array<U32>, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsZero{left}, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(Tar.KaNext{Tar.CsZero{left}, dw}, sc, bx, ps, inp, th, tr, mu, log), tb: TBT())
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  match bx:
    case Tar.Bx{+dict, +crc, +total, +base, +bad, +cfg}:
      match f:
        case (+ecfg, (+ecc, (+ett, (+hfit, (+hmf, (+acc0, (+vo0, (+eh, (+bxi, (+fds, (+eps, gk))))))))))):
          match gk:
            case (+edw, (+h32, (+hba, (os, zx)))):
              match zx:
                case (+ms, (+xe, (+k, (tie, (+hsd, (+et, (+fr, (+hp, +hk)))))))):
                  +eT2 = G5A.TR(Tar.Cfg, cfg, CG5C.Cz(level, threads), ecfg, c => {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsZero{left}, dw}, sc, Tar.Bx{dict, crc, total, base, bad, c}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt}, eT)
                  CG5C.CFG1(level, threads, G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U), hd => h2 => hBL => hl => hcap => hD => h30 =>
                    ZPZ2(level, threads, bs, xs, w, roots0, U, T, left, dw, sc, dict, crc, total, base, bad, a, ps, inp, out, th, tr, mu, log,
                      eT2, hS, ecc, ett, hfit, hmf, acc0, vo0, eh, bxi, fds, eps, edw, h32, ms, xe, k, tie, et, fr, hp, hk, hBL, hl, hcap, hD, h30, tb))

def ZPD(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    -T: Tar.Mt, dw: Array<U32>, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsDone{}, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(Tar.KaNext{Tar.CsDone{}, dw}, sc, bx, ps, inp, th, tr, mu, log), tb: TBT())
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  match bx:
    case Tar.Bx{+dict, +crc, +total, +base, +bad, +cfg}:
      match f:
        case (+ecfg, (+ecc, (+ett, (+hfit, (+hmf, (+acc0, (+vo0, (+eh, (+bxi, (+fds, (+eps, gk))))))))))):
          match gk:
            case (+edw, (+h32, (+hba, (os, zx)))):
              match zx:
                case (+ms, (+xe, (tie, (+hsd, (+et, (+fr, +hp)))))):
                  +eT2 = G5A.TR(Tar.Cfg, cfg, CG5C.Cz(level, threads), ecfg, c => {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsDone{}, dw}, sc, Tar.Bx{dict, crc, total, base, bad, c}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt}, eT)
                  CG5C.CFG1(level, threads, G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U), hd => h2 => hBL => hl => hcap => hD => h30 =>
                    ZPD2(level, threads, bs, xs, w, roots0, U, T, dw, sc, dict, crc, total, base, bad, a, ps, inp, out, th, tr, mu, log,
                      eT2, hS, ecc, ett, hfit, hmf, acc0, vo0, eh, bxi, fds, eps, edw, h32, ms, xe, tie, et, fr, hp, hBL, hl, hcap, hD, h30, tb))

# per source: the zero ones; the others clash with hz
def ZPS(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    -T: Tar.Mt, src: Tar.Cs, dw: Array<U32>, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(Tar.KaNext{src, dw}, sc, bx, ps, inp, th, tr, mu, log),
    +hz: {G0.zcs(src) == True{} : Bool}, tb: TBT())
    -> G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U):
  match src:
    case Tar.CsZero{+left}:
      ZPZ(level, threads, bs, xs, w, roots0, L, U, T, left, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, tb)
    case Tar.CsDone{}:
      ZPD(level, threads, bs, xs, w, roots0, L, U, T, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, tb)
    case Tar.CsNext{}:
      Arr.C1.Bool.clash.ft(G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U), hz)
    case Tar.CsHead{h, len, fd, size, path}:
      Arr.C1.Bool.clash.ft(G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U), hz)
    case Tar.CsData{fd, size, at, path}:
      Arr.C1.Bool.clash.ft(G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U), hz)
    case Tar.CsPad{left}:
      Arr.C1.Bool.clash.ft(G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U), hz)

# cg8g5d's ZPT, from the batch out at fin True
def ZPT_TB(tb: TBT()) -> G5D.ZPT():
  level => threads => bs => xs => w => roots0 => L => U => eU => T => hi => hej => src => dw => sc => bx => a => ps => inp => out => th => tr => mu => log => eT => hS => hso => f => hz =>
    ZPS(level, threads, bs, xs, w, roots0, L, U, T, src, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, hz, tb)
