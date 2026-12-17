# tar_entries, create half, gzip run (bridge-gzo 8): the fuel / batch-size
# premises of cg5's lockstep step, from the machine's own invariant.
# cg5 LSTEP / PSTEP take hk: stk(st, a, L) (a KGo scan point has fuel left;
# a read's resumed fill ends with CG3T.cfk), cg5c SEED / PSEED take hk1
# (cfk of the seeded batch's first fill). Both come from cr30's im (the
# create machine's invariant, kept by every step: cr37 TDEC), whose
# per-state source facts (cr28 sinv: a head is at most HM = 266240 bytes)
# are what a CfFull's BND needs after a head that did not fit.
#   FK: cfk(cf_go(fuel, more, src, ob, L), L) from 2 < fuel, pos <= L,
#     more == (pos < L), sinv(src, HM), L + HM < 2^32, L + 266241 < 2^32
#     (cr29 FP runs the fill to cr28 FR; a CfScan keeps fuel - 3 > 0, a
#     non-final CfFull is full (pos == L) or a head is over (L < pos + len)).
#   FKSEED: the seeded batch's fill (fuel 16384 at position 32768).
#   STK: stk(st, a, L) from im(st), at a read bx_limit(bx) == L (lim), and
#     the room facts L + HM, L + 266241 < 2^32 (ROOM: keb7's KE5.LH from
#     16 + L < Bd(D), 2 + D < 32; deriving them from ibx's closed word
#     bounds instead timed the checker out).
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce4.bend as CE4
import ./cr27.bend as C27
import ./cr28.bend as C28
import ./cr29.bend as C29
import ./cr30.bend as C30
import ./cg3s.bend as CG3S
import ./cg3t.bend as CG3T
import ./keb1.bend as KEB1
import ./cg5.bend as CG5
import ./ke5.bend as KE5
import ../../bend2-libs/proof-kit/lists.bend as Lk

# Bool facts
# ----------

# or(x, y) with y False: x
def ORF(x: Bool, -y: Bool, h: {Bool.or(x, y) == True{} : Bool}, hy: {y == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Nt.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, y, True{}, Equal.sym(Bool, y, False{}, hy), h))

# cr30 beq as an equation (cr37 BEQE's copy)
def BEQE(a: Bool, +b: Bool, h: {C30.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a:
    case True{}:
      Equal.sym(Bool, b, True{}, h)
    case False{}:
      Equal.sym(Bool, b, False{}, C29.NOTT(b, h))

# The fill's result: cfk from cr28 FR
# ----------------------------------

# a head over the limit: L < pos + len <= pos + 266240
def FKH(s: Tar.Cs, +pos: U32, +L: U32, h: {Bool.or(C28.hover(s, U32.to_nat(pos), U32.to_nat(L)), False{}) == True{} : Bool},
    +hs: {C28.sinv(s, C30.HM()) == True{} : Bool},
    +hWp: {Nat.is_lt(Nat.add(U32.to_nat(pos), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3S.BND(False{}, pos, L) == True{} : Bool}:
  match s:
    case Tar.CsHead{+hh, +len, fd, size, path}:
      +P = U32.to_nat(pos)
      +Ln = U32.to_nat(len)
      +hov = ORF(Nat.is_lt(U32.to_nat(L), Nat.add(P, Ln)), False{}, h, {==})
      +hln = C29.ANDR(Nat.is_eq(Ln, String.length(hh)), Nat.is_lt(Ln, 1n+C30.HM()), hs)
      +hK = Nt.add.le.r(P, Ln, 266241n, Nt.lt.succ(Ln, 266241n, hln))
      KEB1.BNDL(False{}, pos, L, Nt.lt.le(Nat.add(P, Ln), U32.to_nat(L), Nat.add(P, 266241n), hov, hK), hWp)
    case Tar.CsNext{}:
      Nt.clash.ft({CG3S.BND(False{}, pos, L) == True{} : Bool}, h)
    case Tar.CsData{fd, size, at, path}:
      Nt.clash.ft({CG3S.BND(False{}, pos, L) == True{} : Bool}, h)
    case Tar.CsPad{left}:
      Nt.clash.ft({CG3S.BND(False{}, pos, L) == True{} : Bool}, h)
    case Tar.CsZero{left}:
      Nt.clash.ft({CG3S.BND(False{}, pos, L) == True{} : Bool}, h)
    case Tar.CsDone{}:
      Nt.clash.ft({CG3S.BND(False{}, pos, L) == True{} : Bool}, h)

# a non-final batch end: full (pos == L) or a head over
def FKE(b: Bool, s: Tar.Cs, +pos: U32, +L: U32, +eb: {Nat.is_eq(U32.to_nat(pos), U32.to_nat(L)) == b : Bool},
    h: {Bool.or(b, Bool.or(C28.hover(s, U32.to_nat(pos), U32.to_nat(L)), False{})) == True{} : Bool},
    +hs: {C28.sinv(s, C30.HM()) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3S.BND(False{}, pos, L) == True{} : Bool}:
  match b:
    case True{}:
      +hWp = Nt.le.lt(Nat.add(U32.to_nat(pos), 266241n), Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(pos), U32.to_nat(L), 266241n, hpl), hW)
      +e = C28.EQN(U32.to_nat(pos), U32.to_nat(L), eb)
      KEB1.BNDX(pos, L, C28.EQLE(U32.to_nat(L), U32.to_nat(pos), Equal.sym(Nat, U32.to_nat(pos), U32.to_nat(L), e)), hWp)
    case False{}:
      +hWp = Nt.le.lt(Nat.add(U32.to_nat(pos), 266241n), Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(pos), U32.to_nat(L), 266241n, hpl), hW)
      FKH(s, pos, L, h, hs, hWp)

def FKD2(done: Bool, s: Tar.Cs, +pos: U32, +L: U32, +f0: Nat,
    hb: {C28.bend(done, s, U32.to_nat(pos), U32.to_nat(L), f0) == True{} : Bool}, +hf2: {Nat.is_lt(f0, 2n) == False{} : Bool},
    +hs: {C28.sinv(s, C30.HM()) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3S.BND(done, pos, L) == True{} : Bool}:
  match done:
    case True{}:
      {==}
    case False{}:
      +P = U32.to_nat(pos)
      +Lt = U32.to_nat(L)
      +eo = Equal.cong(Bool, Bool, y => Bool.or(Nat.is_eq(P, Lt), Bool.or(C28.hover(s, P, Lt), y)), Nat.is_lt(f0, 2n), False{}, hf2)
      +h2 = Equal.trans(Bool, Bool.or(Nat.is_eq(P, Lt), Bool.or(C28.hover(s, P, Lt), False{})), Bool.or(Nat.is_eq(P, Lt), Bool.or(C28.hover(s, P, Lt), Nat.is_lt(f0, 2n))), True{}, Equal.sym(Bool, Bool.or(Nat.is_eq(P, Lt), Bool.or(C28.hover(s, P, Lt), Nat.is_lt(f0, 2n))), Bool.or(Nat.is_eq(P, Lt), Bool.or(C28.hover(s, P, Lt), False{})), eo), hb)
      FKE(Nat.is_eq(P, Lt), s, pos, L, {==}, h2, hs, hpl, hW)

def FKD(done: Bool, s: Tar.Cs, ob: Words.Sink, +L: U32, +f0: Nat,
    hb: {C28.bend(done, s, U32.to_nat(C27.spos(ob)), U32.to_nat(L), f0) == True{} : Bool}, +hf2: {Nat.is_lt(f0, 2n) == False{} : Bool},
    +hs: {C28.sinv(s, C30.HM()) == True{} : Bool}, +hpl: {Nat.is_lt(U32.to_nat(C27.spos(ob)), 1n+U32.to_nat(L)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3T.cfk(Tar.CfFull{s, ob, done}, L) == True{} : Bool}:
  match ob:
    case Words.Sink{a, cap, +pos}:
      FKD2(done, s, pos, L, f0, hb, hf2, hs, hpl, hW)

# a scan point's fuel: 2 < f0 < 3 + fuel
def FKS(+f0: Nat, fuel: Nat, +hf: {Nat.is_lt(2n, f0) == True{} : Bool}, h: {Nat.is_lt(f0, 3n+fuel) == True{} : Bool}) -> {Nat.is_lt(0n, fuel) == True{} : Bool}:
  Nt.le.lt(3n, f0, 3n+fuel, hf, h)

def FKR(cf: Tar.Cf, +F0: Nat, +f0: Nat, -c: Nat, -z0: Bool, +L: U32, +lo: Nat,
    +hf: {Nat.is_lt(2n, f0) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    r: C28.FR(cf, F0, f0, c, z0, U32.to_nat(L), C30.HM(), lo)) -> {CG3T.cfk(cf, L) == True{} : Bool}:
  match cf:
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      {==}
    case Tar.CfScan{fuel, ob}:
      match r:
        case (h1, (h2, (h3, rest))):
          FKS(f0, fuel, hf, h3)
    case Tar.CfFull{s, ob, done}:
      match r:
        case (h1, (hpl, (hs, (hb, rest)))):
          FKD(done, s, ob, L, f0, hb, Nt.le.nlt(2n, f0, Nt.lt.le1(2n, f0, hf)), hs, hpl, hW)

# FK: the fill's cfk from any source with sinv, more == (pos < L), 2 < fuel
def FK(+fuel: Nat, more: Bool, src: Tar.Cs, ob: Words.Sink, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +F0: Nat, +hF: {Nat.is_lt(C28.fq(src, C27.spos(ob)), 1n+F0) == True{} : Bool},
    +hf: {Nat.is_lt(2n, fuel) == True{} : Bool},
    +hpl: {Nat.is_lt(U32.to_nat(C27.spos(ob)), 1n+U32.to_nat(L)) == True{} : Bool},
    +hm: {more == Nat.is_lt(U32.to_nat(C27.spos(ob)), U32.to_nat(L)) : Bool},
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), U) == True{} : Bool},
    +hs: {C28.sinv(src, C30.HM()) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3T.cfk(Tar.cf_go(fuel, more, src, ob, L), L) == True{} : Bool}:
  C29.FP(fuel, more, src, ob, L, U, eU, C30.HM(), F0, hF, hpl, hm, hLH, hs, 0n, {==},
    cf => {CG3T.cfk(cf, L) == True{} : Bool},
    cf => r => FKR(cf, F0, fuel, C29.cnt(src), C29.zdd(src), L, 0n, hf, hW, r))

# The seeded batch's first fill (cg5c SEED / PSEED's hk1, at pp = 32768: keep
# pp a variable here, a closed to_nat(32768) overflows the checker)
# ------------------------------------------------------

def FKSEED(src: Tar.Cs, +D: Nat, +acc: List<&2, U32>, +pp: U32, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +F0: Nat, +hF: {Nat.is_lt(C28.fq(src, pp), 1n+F0) == True{} : Bool},
    +hl: {Nat.is_lt(U32.to_nat(pp), U32.to_nat(L)) == True{} : Bool},
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), U) == True{} : Bool},
    +hs: {C28.sinv(src, C30.HM()) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3T.cfk(Tar.cf_go(16384n, True{}, src, CE4.snk(D, acc, pp), L), L) == True{} : Bool}:
  FK(16384n, True{}, src, CE4.snk(D, acc, pp), L, U, eU, F0, hF, {==}, Nt.lt.le1(U32.to_nat(pp), U32.to_nat(L), hl),
    Equal.sym(Bool, Nat.is_lt(U32.to_nat(pp), U32.to_nat(L)), True{}, hl), hLH, hs, hW)

# stk at every state
# -----------------

def STD0(fuel: Nat, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, arr: Array<U32>, +cap: U32, +pos: U32, +L: U32, +hb: {CG3S.BND(False{}, pos, L) == True{} : Bool})
    -> {CG3T.cfk(Tar.cf_go(fuel, False{}, Tar.CsData{fd, size, at, path}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}:
  match fuel:
    case 0n:
      hb
    case 1n+p:
      hb

# a read's resumed fill, any source the invariant allows
def STD(more: Bool, +fuel: Nat, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, arr: Array<U32>, +cap: U32, +pos: U32, +L: U32,
    +em: {more == False{} : Bool}, +hm: {more == Nat.is_lt(U32.to_nat(pos), U32.to_nat(L)) : Bool},
    +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3T.cfk(Tar.cf_go(fuel, more, Tar.CsData{fd, size, at, path}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}:
  match more:
    case True{}:
      Nt.clash.ft({CG3T.cfk(Tar.cf_go(fuel, True{}, Tar.CsData{fd, size, at, path}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, em))
    case False{}:
      +hle = Nt.nlt.le(U32.to_nat(L), U32.to_nat(pos), Equal.sym(Bool, False{}, Nat.is_lt(U32.to_nat(pos), U32.to_nat(L)), hm))
      +hWp = Nt.le.lt(Nat.add(U32.to_nat(pos), 266241n), Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(pos), U32.to_nat(L), 266241n, hpl), hW)
      STD0(fuel, fd, size, at, path, arr, cap, pos, L, KEB1.BNDX(pos, L, hle, hWp))

def STR(src: Tar.Cs, +fuel: Nat, +more: Bool, arr: Array<U32>, +cap: U32, +pos: U32, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +hpl: {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L)) == True{} : Bool}, +hm: {more == Nat.is_lt(U32.to_nat(pos), U32.to_nat(L)) : Bool},
    hir: {C30.irs(fuel, more, src) == True{} : Bool},
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), U) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3T.cfk(Tar.cf_go(fuel, more, src, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}:
  match src:
    case Tar.CsPad{+left}:
      FK(fuel, more, Tar.CsPad{left}, Words.Sink{arr, cap, pos}, L, U, eU, C28.fq(Tar.CsPad{left}, pos), Nt.le.refl(C28.fq(Tar.CsPad{left}, pos)), Nt.le.lt(2n, 3n, fuel, {==}, hir), hpl, hm, hLH, {==}, hW)
    case Tar.CsData{+fd, +size, +at, +path}:
      +em = C29.NOTT(more, C29.ANDL(Bool.not(more), Nat.is_lt(U64.to_nat(at), U64.to_nat(size)), hir))
      STD(more, fuel, fd, size, at, path, arr, cap, pos, L, em, hm, hpl, hW)
    case Tar.CsNext{}:
      Nt.clash.ft({CG3T.cfk(Tar.cf_go(fuel, more, Tar.CsNext{}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}, hir)
    case Tar.CsHead{h, len, fd, size, path}:
      Nt.clash.ft({CG3T.cfk(Tar.cf_go(fuel, more, Tar.CsHead{h, len, fd, size, path}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}, hir)
    case Tar.CsZero{left}:
      Nt.clash.ft({CG3T.cfk(Tar.cf_go(fuel, more, Tar.CsZero{left}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}, hir)
    case Tar.CsDone{}:
      Nt.clash.ft({CG3T.cfk(Tar.cf_go(fuel, more, Tar.CsDone{}, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}, hir)

# a read state with its array: im's facts at bx's limit, moved to L
def STRB(bx: Tar.Bx, +fuel: Nat, +more: Bool, src: Tar.Cs, arr: Array<U32>, +cap: U32, +pos: U32, +n: U32, +path: String, -sc: Tar.Sc, +L: U32,
    hi: {C30.im(Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}) == True{} : Bool}, +hL: {Tar.bx_limit(bx) == L : U32},
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG3T.cfk(Tar.cf_go(fuel, more, src, Words.Sink{arr, cap, pos}, L), L) == True{} : Bool}:
  match bx:
    case Tar.Bx{+dict, +crc, +total, +base, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{+g, +v, +o, +l, +dp, +cp, +pl, +ch}:
          %hL : {CG3T.cfk(Tar.cf_go(fuel, more, src, Words.Sink{arr, cap, pos}, _), _) == True{} : Bool}
          +Lt = U32.to_nat((dict + pl : U32))
          +IB = C30.ibx(Tar.Bx{dict, crc, total, base, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}})
          +Q = Nat.is_lt(U32.to_nat(dict), 1n+U32.to_nat(pos))
          +hr = C29.ANDR(Q, C30.ird(fuel, more, src, pos, Lt), C29.ANDR(IB, Bool.and(Q, C30.ird(fuel, more, src, pos, Lt)), hi))
          +BE = C30.beq(more, Nat.is_lt(U32.to_nat(pos), Lt))
          +hpl = C29.ANDL(Nat.is_lt(U32.to_nat(pos), 1n+Lt), Bool.and(BE, C30.irs(fuel, more, src)), hr)
          +hr2 = C29.ANDR(Nat.is_lt(U32.to_nat(pos), 1n+Lt), Bool.and(BE, C30.irs(fuel, more, src)), hr)
          +hm = BEQE(more, Nat.is_lt(U32.to_nat(pos), Lt), C29.ANDL(BE, C30.irs(fuel, more, src), hr2))
          +hir = C29.ANDR(BE, C30.irs(fuel, more, src), hr2)
          +hLH2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Lt, C30.HM()), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), Arr.C4.Nat.up(32n, 1n)), True{},
            Equal.cong(U32, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(z), C30.HM()), Arr.C4.Nat.up(32n, 1n)), (dict + pl : U32), L, hL), hLH)
          +hW2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Lt, 266241n), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)), True{},
            Equal.cong(U32, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(z), 266241n), Arr.C4.Nat.up(32n, 1n)), (dict + pl : U32), L, hL), hW)
          STR(src, fuel, more, arr, cap, pos, (dict + pl : U32), Arr.C4.Nat.up(32n, 1n), {==}, hpl, hm, hir, hLH2, hW2)

# a scan point: KGo's fuel from im's 1 < fuel
def SKK(k: Tar.Sk, +fuel: Nat, +h: {Nat.is_lt(1n, fuel) == True{} : Bool}) -> {CG5.skk(k, fuel) == True{} : Bool}:
  match k:
    case Tar.KGo{}:
      Nt.le.lt(0n, 1n, fuel, {==}, h)
    case Tar.KStat{x0, x1, x2}:
      {==}
    case Tar.KOpenF{x0}:
      {==}
    case Tar.KFstat{x0, x1}:
      {==}
    case Tar.KOpenD{x0, x1}:
      {==}
    case Tar.KReadD{x0, x1, x2}:
      {==}
    case Tar.KLink{x0, x1}:
      {==}
    case Tar.KErr{x0}:
      {==}
    case Tar.KUser{x0}:
      {==}
    case Tar.KGroup{x0, x1}:
      {==}
    case Tar.KEmit{x0, x1, x2, x3}:
      {==}

# what STK needs of L: a read's limit
def lim(st: Tar.St, +L: U32) -> Type:
  match st:
    case Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, +bx}:
      {Tar.bx_limit(bx) == L : U32}
    case _:
      Unit

def STRA(a: Tar.Ans, bx: Tar.Bx, +fuel: Nat, +more: Bool, src: Tar.Cs, +cap: U32, +pos: U32, +n: U32, +path: String, -sc: Tar.Sc, +L: U32,
    hi: {C30.im(Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}) == True{} : Bool}, +hL: {Tar.bx_limit(bx) == L : U32},
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG5.stk(Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, a, L) == True{} : Bool}:
  match a:
    case Tar.ARead{arr, err, got}:
      STRB(bx, fuel, more, src, arr, cap, pos, n, path, sc, L, hi, hL, hLH, hW)
    case Tar.AGo{}:
      {==}
    case Tar.AArgs{x0}:
      {==}
    case Tar.AEnv{x0}:
      {==}
    case Tar.ANum{x0}:
      {==}
    case Tar.ASize{x0}:
      {==}
    case Tar.AData{x0}:
      {==}
    case Tar.AArr{x0}:
      {==}
    case Tar.AKv{x0, x1}:
      {==}
    case Tar.AStat{x0, x1, x2}:
      {==}
    case Tar.ANames{x0, x1}:
      {==}
    case Tar.AStr{x0, x1}:
      {==}
    case Tar.AWr{x0, x1}:
      {==}
    case Tar.AWho{x0, x1, x2}:
      {==}
    case Tar.AWords{x0}:
      {==}

def STK(st: Tar.St, a: Tar.Ans, +L: U32, hi: {C30.im(st) == True{} : Bool}, hL: lim(st, L),
    +hLH: {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {CG5.stk(st, a, L) == True{} : Bool}:
  match st:
    case Tar.SScan{k, +sc, +fuel, ob, +bx}:
      +IB = C30.ibx(bx)
      +F1 = Nat.is_lt(1n, fuel)
      SKK(k, fuel, C29.ANDL(F1, Bool.and(C30.ipl(bx, U32.to_nat(C27.spos(ob))), C30.ik(k)), C29.ANDR(IB, Bool.and(F1, Bool.and(C30.ipl(bx, U32.to_nat(C27.spos(ob))), C30.ik(k))), hi)))
    case Tar.SCRead{+fuel, +more, src, +cap, +pos, +n, +path, sc, bx}:
      STRA(a, bx, fuel, more, src, cap, pos, n, path, sc, L, hi, hL, hLH, hW)
    case Tar.SArgs{}:
      {==}
    case Tar.SEnv{}:
      {==}
    case Tar.SThreads{x0, x1, x2, x3, x4}:
      {==}
    case Tar.SMan{x0, x1, x2, x3}:
      {==}
    case Tar.SManSay{x0, x1, x2}:
      {==}
    case Tar.SCreated{x0, x1}:
      {==}
    case Tar.SHead{x0, x1}:
      {==}
    case Tar.SFillW{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
      {==}
    case Tar.SPlainW{x0, x1, x2}:
      {==}
    case Tar.SParts{x0, x1, x2}:
      {==}
    case Tar.SXIn{x0, x1, x2}:
      {==}
    case Tar.SWalk{x0, x1, x2, x3, x4, x5, x6}:
      {==}
    case Tar.SXSay{x0, x1, x2, x3, x4, x5, x6, x7}:
      {==}
    case Tar.SXPut{x0, x1, x2, x3, x4, x5}:
      {==}
    case Tar.SLSize{x0}:
      {==}
    case Tar.SLFirst{x0, x1, x2}:
      {==}
    case Tar.SLNext{x0, x1, x2, x3}:
      {==}
    case Tar.SLHdr{x0, x1, x2, x3, x4}:
      {==}
    case Tar.SXSize{x0, x1, x2, x3}:
      {==}
    case Tar.SXFirst{x0, x1, x2, x3, x4, x5}:
      {==}
    case Tar.SOIn{x0, x1, x2, x3}:
      {==}
    case Tar.SLv{x0, x1, x2, x3}:
      {==}
    case Tar.SOArr{x0, x1, x2, x3, x4, x5}:
      {==}
    case Tar.SXa{x0, x1, x2, x3, x4, x5, x6, x7}:
      {==}
    case Tar.SXEnt{x0, x1, x2, x3, x4, x5}:
      {==}
    case Tar.SXEntW{x0, x1}:
      {==}
    case Tar.SX{x0, x1, x2, x3}:
      {==}
    case Tar.SXMeta{x0, x1, x2, x3, x4, x5, x6, x7}:
      {==}
    case Tar.SXClose{x0, x1, x2, x3, x4, x5, x6}:
      {==}
    case Tar.SXStop{x0, x1, x2, x3}:
      {==}
    case Tar.SXChk{x0, x1, x2}:
      {==}
    case Tar.SXChk2{x0, x1, x2}:
      {==}
    case Tar.SXWho{x0, x1, x2}:
      {==}
    case Tar.SOIn2{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
      {==}
    case Tar.SOFeed{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
      {==}
    case Tar.SOFeedIn{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9}:
      {==}
    case Tar.SOYield{x0, x1, x2, x3, x4, x5, x6}:
      {==}
    case Tar.SOWin{x0, x1, x2, x3, x4, x5}:
      {==}
    case Tar.SORd{x0, x1, x2, x3, x4, x5}:
      {==}
    case Tar.SXOpen{x0, x1, x2}:
      {==}
    case Tar.SLOpen{}:
      {==}
    case Tar.SCrOut{x0, x1}:
      {==}
    case Tar.SCrId{x0, x1}:
      {==}
    case Tar.SCrHead{x0, x1}:
      {==}
    case Tar.SCRd{x0, x1, x2, x3, x4, x5, x6, x7}:
      {==}
    case Tar.SCPlain{x0, x1, x2, x3}:
      {==}
    case Tar.SCParts{x0, x1, x2, x3}:
      {==}
    case Tar.SCTrail{x0}:
      {==}
    case Tar.SEnd{}:
      {==}
    case Tar.SDie{}:
      {==}


# the room facts from the batch's packed size (keb7's KE5.LH use): 16 + L < Bd(D), 2 + D < 32
def ROOM(+L: U32, +D: Nat, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool})
    -> Sigma<&1, &1, {Nat.is_lt(Nat.add(U32.to_nat(L), C30.HM()), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, _ =>
       {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}>:
  (KE5.LH(U32.to_nat(L), C30.HM(), D, h2, hBL, {==}), KE5.LH(U32.to_nat(L), 266241n, D, h2, hBL, {==}))
