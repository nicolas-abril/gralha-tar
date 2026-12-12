# tar_entries, create half, gzip (bridge-gzo 31), step 8g4a: helpers for
# TLE_MK (cg8g4), the end's zeros at cg8c LXEF True (TL).
# The image (gz off, CG3.nb): its fill from CsZero keeps the sink's array
# and cap (ZA, cr22 CEZ with the sink tracked), so its frame (cg3f FG ->
# FQA) gives cg8g BXF2's facts at the real array (IMGF) and its output
# fact OM gives the descriptors (IMGO, FDS). The real fill (gz on: zeros =
# 1024, EZ) is one cf_go step (ZST): the 1024 zeros fit (CsDone, fin True,
# kT) or fill the batch to its limit (CsZero{nl}, fin False, kF, k + nl =
# 1024). Lists (HZ), GK True (GKT, as cg8g5e), the image's OS at
# SCPlain{CsZero{nl}} built by hand (OSZ). GZF: gz off clashes with hz.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./ce13.bend as CE13
import ./ce14.bend as CE14
import ./ce19.bend as CE19
import ./ce22.bend as CE22
import ./cr7.bend as C7
import ./cr22.bend as C22
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg3g.bend as CG3G
import ./cg8a.bend as CG8A
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8g.bend as CG8G

# The Bx at gz on (cg8g3 BXV) and the output state
# ------------------------------------------------

def BXV(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool) -> Tar.Bx:
  Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}}

def MV(+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}

# The fill from a zero source keeps the sink's array and cap
# ----------------------------------------------------------

def ZA(f: Nat, m: Bool, s: Tar.Cs, -a: Array<U32>, +cap: U32, +pos: U32, +limit: U32, +h: {C22.zsrc(s) == True{} : Bool}, -P: Tar.Cf -> Type,
    k: @src: Tar.Cs -> @p2: U32 -> @fin: Bool -> P(Tar.CfFull{src, Words.Sink{a, cap, p2}, fin})) -> P(Tar.cf_go(f, m, s, Words.Sink{a, cap, pos}, limit)):
  match f:
    case 0n:
      match m:
        case True{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, pos, True{})
            case Tar.CsZero{+left}:
              k(Tar.CsZero{left}, pos, False{})
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsNext{}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsHead{x0, x1, x2, x3, x4}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsData{x0, x1, x2, x3}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsPad{x0}, Words.Sink{a, cap, pos}, limit)), h)
        case False{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, pos, True{})
            case Tar.CsZero{+left}:
              k(Tar.CsZero{left}, pos, False{})
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsNext{}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsHead{x0, x1, x2, x3, x4}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsData{x0, x1, x2, x3}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsPad{x0}, Words.Sink{a, cap, pos}, limit)), h)
    case 1n+p:
      match m:
        case False{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, pos, True{})
            case Tar.CsZero{+left}:
              k(Tar.CsZero{left}, pos, False{})
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsNext{}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsHead{x0, x1, x2, x3, x4}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsData{x0, x1, x2, x3}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsPad{x0}, Words.Sink{a, cap, pos}, limit)), h)
        case True{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, pos, True{})
            case Tar.CsZero{+left}:
              +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
              ZA(p, U32.is_lt((pos + take : U32), limit), Bool.pick(Tar.Cs, U32.is_eq((left - take : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - take : U32)}), a, cap, (pos + take : U32), limit, C22.ZP(U32.is_eq((left - take : U32), 0), (left - take : U32)), P, k)
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsNext{}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsHead{x0, x1, x2, x3, x4}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsData{x0, x1, x2, x3}, Words.Sink{a, cap, pos}, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsPad{x0}, Words.Sink{a, cap, pos}, limit)), h)

# gz off: the end's batch out is plain (its state's gz flag is False)
def GZF(+fuel: Nat, -A: Array<U32>, +cap: U32, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, -mw: Tar.Mw)
    -> {G0.gzt(Tar.m_turn(Tar.cf_end(Tar.cf_go(fuel, True{}, Tar.CsZero{Tar.zeros(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, o, l, dp, cp, pl, ch}}, pp)}, Words.Sink{A, cap, pp}, Tar.bx_limit(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, o, l, dp, cp, pl, ch}})), sc, Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, o, l, dp, cp, pl, ch}}), mw)) == False{} : Bool}:
  +BF = {Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, o, l, dp, cp, pl, ch}} : Tar.Bx}
  ZA(fuel, True{}, Tar.CsZero{Tar.zeros(BF, pp)}, A, cap, pp, Tar.bx_limit(BF), {==}, c => {G0.gzt(Tar.m_turn(Tar.cf_end(c, sc, BF), mw)) == False{} : Bool},
    s => p2 => fin => {==})

# The real fill at gz on
# ----------------------

def ZQ(b: Bool, +r: U32) -> {(1024 + Tar.pick(b && Bool.not(True{}) && Bool.not(U32.is_eq(r, 0)), (10240 - r : U32), 0) : U32) == 1024 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the end's zero count at gz on: 1024, no blocking
def EZ(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +pp: U32)
    -> {Tar.zeros(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch), pp) == 1024 : U32}:
  ZQ(String.eq(o, "/dev/stdout"), Ustar.divr(U64.add_u32(U64.add_u32(bb, (pp - dd : U32)), 1024), 10240))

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

def CZN(f: Nat, +nl: U32, -A: Array<U32>, +cap: U32, +pos: U32, +lim: U32)
    -> {Tar.cf_go(f, False{}, Tar.CsZero{nl}, Words.Sink{A, cap, pos}, lim) == Tar.CfFull{Tar.CsZero{nl}, Words.Sink{A, cap, pos}, False{}} : Tar.Cf}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# the step's two outcomes, as continuations
def KT(-A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, -P: Tar.Cf -> Type) -> Type:
  @np: U32 -> @k: Nat -> @hn: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), k) : Nat} -> @hle: {Nat.is_lt(U32.to_nat(np), 1n+U32.to_nat(lim)) == True{} : Bool} ->
  @hk: {k == 1024n : Nat} -> P(Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, np}, True{}})

def KF(-A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, -P: Tar.Cf -> Type) -> Type:
  @np: U32 -> @nl: U32 -> @k: Nat -> @hn: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), k) : Nat} -> @hL: {U32.to_nat(np) == U32.to_nat(lim) : Nat} ->
  @hk: {Nat.add(k, U32.to_nat(nl)) == 1024n : Nat} -> P(Tar.CfFull{Tar.CsZero{nl}, Words.Sink{A, cap, np}, False{}})

def E1024() -> {U32.to_nat(1024) == 1024n : Nat}:
  Pk.eq.true(U32.to_nat(1024), 1024n, {==})

# a == K from K - a == 0 and a <= K
def KEQ(+K: Nat, +a: Nat, +b: Nat, +e1: {b == Nat.sub(K, a) : Nat}, +hb0: {b == 0n : Nat}, +ha: {Nat.is_lt(a, 1n+K) == True{} : Bool}) -> {a == K : Nat}:
  +e0 = Equal.trans(Nat, 0n, b, Nat.sub(K, a), Equal.sym(Nat, b, 0n, hb0), e1)
  Equal.trans(Nat, a, Nat.add(a, 0n), K, Equal.sym(Nat, Nat.add(a, 0n), a, Nt.add.comm(a, 0n)),
    Equal.trans(Nat, Nat.add(a, 0n), Nat.add(a, Nat.sub(K, a)), K, Equal.cong(Nat, Nat, z => Nat.add(a, z), 0n, Nat.sub(K, a), e0), CE4.AS(a, K, ha)))

def ZD(d: Bool, +hd: {d == True{} : Bool}, p: Nat, m: Bool, -A: Array<U32>, +cap: U32, +np: U32, +nl: U32, +lim: U32, -P: Tar.Cf -> Type,
    r: P(Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, np}, True{}})) -> P(Tar.cf_go(p, m, Bool.pick(Tar.Cs, d, Tar.CsDone{}, Tar.CsZero{nl}), Words.Sink{A, cap, np}, lim)):
  match d:
    case True{}:
      CG8F.TRG(Tar.Cf, Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, np}, True{}}, Tar.cf_go(p, m, Tar.CsDone{}, Words.Sink{A, cap, np}, lim),
        Equal.sym(Tar.Cf, Tar.cf_go(p, m, Tar.CsDone{}, Words.Sink{A, cap, np}, lim), Tar.CfFull{Tar.CsDone{}, Words.Sink{A, cap, np}, True{}}, CDN(p, m, A, cap, np, lim)), P, r)
    case False{}:
      Arr.C1.Bool.clash.ft(P(Tar.cf_go(p, m, Tar.CsZero{nl}, Words.Sink{A, cap, np}, lim)), hd)

# 1024 does not fit before the limit: R = lim - pp taken; nl = 1024 - R
def ZS2(d: Bool, p: Nat, -A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, -P: Tar.Cf -> Type,
    +hd: {U32.is_eq((1024 - (lim - pp : U32) : U32), 0) == d : Bool},
    +e1: {U32.to_nat((1024 - (lim - pp : U32) : U32)) == Nat.sub(U32.to_nat(1024), U32.to_nat((lim - pp : U32))) : Nat},
    +e2: {Nat.is_lt(U32.to_nat((lim - pp : U32)), 1n+U32.to_nat(1024)) == True{} : Bool},
    +e3: {U32.to_nat((pp + (lim - pp : U32) : U32)) == Nat.add(U32.to_nat(pp), U32.to_nat((lim - pp : U32))) : Nat},
    +hL: {U32.to_nat((pp + (lim - pp : U32) : U32)) == U32.to_nat(lim) : Nat},
    kT: KT(A, cap, pp, lim, P), kF: KF(A, cap, pp, lim, P))
    -> P(Tar.cf_go(p, U32.is_lt((pp + (lim - pp : U32) : U32), lim), Bool.pick(Tar.Cs, d, Tar.CsDone{}, Tar.CsZero{(1024 - (lim - pp : U32) : U32)}), Words.Sink{A, cap, (pp + (lim - pp : U32) : U32)}, lim)):
  match d:
    case True{}:
      +R = (lim - pp : U32)
      +RN = U32.to_nat(R)
      +np = (pp + R : U32)
      +nl = (1024 - R : U32)
      +Lim = U32.to_nat(lim)
      +hk = Equal.trans(Nat, RN, U32.to_nat(1024), 1024n, KEQ(U32.to_nat(1024), RN, U32.to_nat(nl), e1, CE4.EQZ(nl, hd), e2), E1024())
      +hle = Nt.le.rw(U32.to_nat(np), Lim, Lim, hL, Nt.le.refl(Lim))
      ZD(True{}, {==}, p, U32.is_lt(np, lim), A, cap, np, nl, lim, P, kT(np, RN, e3, hle, hk))
    case False{}:
      +R = (lim - pp : U32)
      +RN = U32.to_nat(R)
      +np = (pp + R : U32)
      +nl = (1024 - R : U32)
      +Lim = U32.to_nat(lim)
      +em = Equal.trans(Bool, U32.is_lt(np, lim), Nat.is_lt(U32.to_nat(np), Lim), False{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(np), Lim), U32.is_lt(np, lim), Lk.u.lt(np, lim)),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat(np), Lim), Nat.is_lt(Lim, Lim), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lim), U32.to_nat(np), Lim, hL), Pk.lt.irrefl(Lim)))
      +hk = Equal.trans(Nat, Nat.add(RN, U32.to_nat(nl)), Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), 1024n,
        Equal.cong(Nat, Nat, z => Nat.add(RN, z), U32.to_nat(nl), Nat.sub(U32.to_nat(1024), RN), e1),
        Equal.trans(Nat, Nat.add(RN, Nat.sub(U32.to_nat(1024), RN)), U32.to_nat(1024), 1024n, CE4.AS(RN, U32.to_nat(1024), e2), E1024()))
      CG8F.TRG(Bool, False{}, U32.is_lt(np, lim), Equal.sym(Bool, U32.is_lt(np, lim), False{}, em), b => P(Tar.cf_go(p, b, Tar.CsZero{nl}, Words.Sink{A, cap, np}, lim)),
        CG8F.TRG(Tar.Cf, Tar.CfFull{Tar.CsZero{nl}, Words.Sink{A, cap, np}, False{}}, Tar.cf_go(p, False{}, Tar.CsZero{nl}, Words.Sink{A, cap, np}, lim),
        Equal.sym(Tar.Cf, Tar.cf_go(p, False{}, Tar.CsZero{nl}, Words.Sink{A, cap, np}, lim), Tar.CfFull{Tar.CsZero{nl}, Words.Sink{A, cap, np}, False{}}, CZN(p, nl, A, cap, np, lim)), P,
        kF(np, nl, RN, e3, hL, hk)))

def ZT1(p: Nat, -A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, -P: Tar.Cf -> Type, kT: KT(A, cap, pp, lim, P), pt: CE4.PTF(1024, pp, lim, 1024))
    -> P(Tar.cf_go(p, U32.is_lt((pp + 1024 : U32), lim), Bool.pick(Tar.Cs, U32.is_eq((1024 - 1024 : U32), 0), Tar.CsDone{}, Tar.CsZero{(1024 - 1024 : U32)}), Words.Sink{A, cap, (pp + 1024 : U32)}, lim)):
  match pt:
    case (+e1, (+e2, (+e3, +e4))):
      +np = (pp + 1024 : U32)
      +hle = Nt.le.rw(U32.to_nat(np), Nat.add(U32.to_nat(pp), U32.to_nat(1024)), U32.to_nat(lim), e3, e4)
      ZD(U32.is_eq((1024 - 1024 : U32), 0), {==}, p, U32.is_lt(np, lim), A, cap, np, (1024 - 1024 : U32), lim, P, kT(np, U32.to_nat(1024), e3, hle, E1024()))

def ZF1(p: Nat, -A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(lim)) == True{} : Bool}, -P: Tar.Cf -> Type,
    kT: KT(A, cap, pp, lim, P), kF: KF(A, cap, pp, lim, P), pt: CE4.PTF(1024, pp, lim, (lim - pp : U32)))
    -> P(Tar.cf_go(p, U32.is_lt((pp + (lim - pp : U32) : U32), lim), Bool.pick(Tar.Cs, U32.is_eq((1024 - (lim - pp : U32) : U32), 0), Tar.CsDone{}, Tar.CsZero{(1024 - (lim - pp : U32) : U32)}), Words.Sink{A, cap, (pp + (lim - pp : U32) : U32)}, lim)):
  match pt:
    case (+e1, (+e2, (+e3, +e4))):
      +R = (lim - pp : U32)
      +P0 = U32.to_nat(pp)
      +Lim = U32.to_nat(lim)
      +eR = Arr.BP.U.sub(lim, pp, Nt.le.flip(P0, Lim, hl))
      +hL = Equal.trans(Nat, U32.to_nat((pp + R : U32)), Nat.add(P0, U32.to_nat(R)), Lim, e3,
        Equal.trans(Nat, Nat.add(P0, U32.to_nat(R)), Nat.add(P0, Nat.sub(Lim, P0)), Lim, Equal.cong(Nat, Nat, z => Nat.add(P0, z), U32.to_nat(R), Nat.sub(Lim, P0), eR), CE4.AS(P0, Lim, hl)))
      ZS2(U32.is_eq((1024 - R : U32), 0), p, A, cap, pp, lim, P, {==}, e1, e2, e3, hL, kT, kF)

def ZS1(c: Bool, p: Nat, -A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, +hc: {U32.is_lt(1024, (lim - pp : U32)) == c : Bool},
    +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(lim)) == True{} : Bool}, -P: Tar.Cf -> Type, kT: KT(A, cap, pp, lim, P), kF: KF(A, cap, pp, lim, P))
    -> P(Tar.cf_go(p, U32.is_lt((pp + Tar.pick(c, 1024, (lim - pp : U32)) : U32), lim),
         Bool.pick(Tar.Cs, U32.is_eq((1024 - Tar.pick(c, 1024, (lim - pp : U32)) : U32), 0), Tar.CsDone{}, Tar.CsZero{(1024 - Tar.pick(c, 1024, (lim - pp : U32)) : U32)}),
         Words.Sink{A, cap, (pp + Tar.pick(c, 1024, (lim - pp : U32)) : U32)}, lim)):
  match c:
    case True{}:
      ZT1(p, A, cap, pp, lim, P, kT, CE4.PTc(True{}, 1024, pp, lim, hc, hl))
    case False{}:
      ZF1(p, A, cap, pp, lim, hl, P, kT, kF, CE4.PTc(False{}, 1024, pp, lim, hc, hl))

# one step of the end's fill from 1024 zeros
def ZST(p: Nat, -A: Array<U32>, +cap: U32, +pp: U32, +lim: U32, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(lim)) == True{} : Bool}, -P: Tar.Cf -> Type,
    kT: KT(A, cap, pp, lim, P), kF: KF(A, cap, pp, lim, P)) -> P(Tar.cf_go(1n+p, True{}, Tar.CsZero{1024}, Words.Sink{A, cap, pp}, lim)):
  ZS1(U32.is_lt(1024, (lim - pp : U32)), p, A, cap, pp, lim, {==}, hl, P, kT, kF)

# The image's facts at TL
# -----------------------

def FGX(+D: Nat, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +acc: List<&2, U32>, +bx: Tar.Bx) -> Type:
  Sigma<&1, &1, {CG3G.WL(D, Pk.packr(D, acc), w0) == CG3G.WL(D, T0, w0) : List<&2, U32>}, _ => {CG3F.K(CG3.nb(bx)) == B : Tar.Bx}>

def IMGF3(+D: Nat, +T0: Arr.D.BT, +w0: Nat, +L: U32, +B: Tar.Bx, +acc: List<&2, U32>, +p2: U32,
    +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    r: Sigma<&1, &1, CG8A.TBJT(D, T0, w0, L, B, acc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), _ => Sigma<&1, &1, {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx}, _ => {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(p2))) == True{} : Bool}>>)
    -> FGX(D, T0, w0, B, acc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)):
  match r:
    case ((+hwA, jr), (+eKB, +hq2)):
      (hwA, eKB)

def IMGF2(-src: Tar.Cs, +p2: U32, -fin: Bool, +D: Nat, +T0: Arr.D.BT, +w0: Nat, +L: U32, +B: Tar.Bx, +U: Nat, +acc: List<&2, U32>, +sc: Tar.Sc,
    +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    fg: CG3F.FG(Tar.cf_end(Tar.CfFull{src, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), p2}, fin}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), D, T0, w0, L, B, U))
    -> FGX(D, T0, w0, B, acc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)):
  match fg:
    case (+t, (+ea, (+hp, (+hw, (+hq, (+hl, (+b1, (+eb, hr)))))))):
      IMGF3(D, T0, w0, L, B, acc, p2, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, CG8G.BXF2(D, T0, w0, L, B, acc, p2, dd, cc, tt, bb, bad, Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, t, ea, hw, hq, b1, eb, hr))

def IMGF(+fuel: Nat, +D: Nat, +T0: Arr.D.BT, +w0: Nat, +L: U32, +B: Tar.Bx, +U: Nat, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc,
    +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    fg: CG3F.FG(CG3.TG(fuel, Pk.packr(D, acc), U32.shln(1, D), pp, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), D, T0, w0, L, B, U))
    -> FGX(D, T0, w0, B, acc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)):
  +NB = CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))
  ZA(fuel, True{}, Tar.CsZero{Tar.zeros(NB, pp)}, Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp, Tar.bx_limit(NB), {==},
    c => CG3F.FG(Tar.cf_end(c, sc, NB), D, T0, w0, L, B, U) -> FGX(D, T0, w0, B, acc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)),
    s => p2 => fin => f => IMGF2(s, p2, fin, D, T0, w0, L, B, U, acc, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, f))(fg)

def FDT(+w: Fs.World, +ps: M.Ps) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, fds => {ps == M.Ps{w, fds} : M.Ps}>

def FDS(so: Bool, +hso: {so == True{} : Bool}, r: Tar.Rb, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, -st: Tar.St, +nm: String,
    +ps: M.Ps, +inp: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    om: CE9.OM(w, roots0, C, D, L, Tar.Mt{st, Tar.m_wr(so, True{}, nm, r, Tar.OqM{}, ps, inp, vo, th, tr, ms, log)})) -> FDT(w, ps):
  match so:
    case True{}:
      match r:
        case Tar.Rb{a, o}:
          match om:
            case (+fds, (+eps, os)):
              (fds, eps)
    case False{}:
      Arr.C1.Bool.clash.ft(FDT(w, ps), hso)

def IMGO2(-src: Tar.Cs, +p2: U32, -fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +acc: List<&2, U32>, +sc: Tar.Sc,
    +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eo: {o == "/dev/stdout" : String},
    om: CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(Tar.CfFull{src, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), p2}, fin}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), MV(ps, inp, vo, th, tr, ms, log))))
    -> FDT(w, ps):
  +NB = CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))
  +eso = Equal.trans(Bool, String.eq(o, "/dev/stdout"), String.eq("/dev/stdout", "/dev/stdout"), True{}, Equal.cong(String, Bool, z => String.eq(z, "/dev/stdout"), o, "/dev/stdout", eo), {==})
  FDS(String.eq(o, "/dev/stdout"), eso, Tar.rb_go(U32.to_nat(p2), Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), []}, 0), w, roots0, C, D, L,
    Tar.SCPlain{src, fin, sc, Tar.bx_after(NB, Tar.bx_crc(NB), p2)}, Hs.utf8(o), ps, inp, vo, th, tr, ms, log, om)

def IMGO(+fuel: Nat, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc,
    +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eo: {o == "/dev/stdout" : String},
    om: CE9.OM(w, roots0, C, D, L, Tar.m_turn(CG3.TG(fuel, Pk.packr(D, acc), U32.shln(1, D), pp, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), MV(ps, inp, vo, th, tr, ms, log))))
    -> FDT(w, ps):
  +NB = CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))
  ZA(fuel, True{}, Tar.CsZero{Tar.zeros(NB, pp)}, Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp, Tar.bx_limit(NB), {==},
    c => CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(c, sc, NB), MV(ps, inp, vo, th, tr, ms, log))) -> FDT(w, ps),
    s => p2 => fin => m => IMGO2(s, p2, fin, w, roots0, C, D, L, acc, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, ps, inp, vo, th, tr, ms, log, eo, m))(om)

# Lists
# -----

def APN(xs: List<&2, U32>) -> {BL.app(xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, BL.app(t, []), t, APN(t))

def ZZB(k: Nat, +n: Nat) -> {BL.app(BL.zeros(k), BL.zeros(n)) == BL.zeros(Nat.add(k, n)) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{0, l}, BL.app(BL.zeros(p), BL.zeros(n)), BL.zeros(Nat.add(p, n)), ZZB(p, n))

# the history after k of the end's zeros (sink rev_onto(zeros k, acc)), then Y
def HZ(+acc: List<&2, U32>, +vo: List<&2, U32>, +ms: List<&2, CE1.Mm>, +k: Nat, +Y: List<&2, U32>,
    +hp: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(ms) : List<&2, U32>})
    -> {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(k), acc), vo), Y) == BL.app(CE2.tarb(ms), BL.app(BL.zeros(k), Y)) : List<&2, U32>}:
  -LU = List<&2, U32>
  +A1 = Lk.rev_onto(BL.zeros(k), acc)
  +W = BL.app(BL.zeros(k), Y)
  +RA = Lk.rev_onto(acc, [])
  +e1 = CE9.RAPP(A1, vo, Y)
  +e2 = Equal.cong(LU, LU, z => Lk.rev_onto(vo, z), Lk.rev_onto(A1, Y), Lk.rev_onto(acc, W), CE4.RR(BL.zeros(k), acc, Y))
  +e3 = Equal.cong(LU, LU, z => Lk.rev_onto(vo, z), Lk.rev_onto(acc, W), BL.app(RA, W), CE9.ROA(acc, [], W))
  +e4 = CE9.ROA(vo, RA, W)
  +e5 = Equal.cong(LU, LU, z => BL.app(z, W), Lk.rev_onto(vo, RA), CE2.tarb(ms), hp)
  Equal.trans(LU, Lk.rev_onto(List.append(&2, U32, A1, vo), Y), Lk.rev_onto(vo, Lk.rev_onto(A1, Y)), BL.app(CE2.tarb(ms), W), e1,
    Equal.trans(LU, Lk.rev_onto(vo, Lk.rev_onto(A1, Y)), Lk.rev_onto(vo, Lk.rev_onto(acc, W)), BL.app(CE2.tarb(ms), W), e2,
      Equal.trans(LU, Lk.rev_onto(vo, Lk.rev_onto(acc, W)), Lk.rev_onto(vo, BL.app(RA, W)), BL.app(CE2.tarb(ms), W), e3,
        Equal.trans(LU, Lk.rev_onto(vo, BL.app(RA, W)), BL.app(Lk.rev_onto(vo, RA), W), BL.app(CE2.tarb(ms), W), e4, e5))))

# ... then nothing: plain(ms, k)
def HZK(+acc: List<&2, U32>, +vo: List<&2, U32>, +ms: List<&2, CE1.Mm>, +k: Nat,
    +hp: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(ms) : List<&2, U32>})
    -> {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(k), acc), vo), []) == CE2.plain(ms, k) : List<&2, U32>}:
  -LU = List<&2, U32>
  Equal.trans(LU, Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(k), acc), vo), []), BL.app(CE2.tarb(ms), BL.app(BL.zeros(k), [])), CE2.plain(ms, k),
    HZ(acc, vo, ms, k, [], hp), Equal.cong(LU, LU, z => BL.app(CE2.tarb(ms), z), BL.app(BL.zeros(k), []), BL.zeros(k), APN(BL.zeros(k))))

# ... then the nl zeros left: plain(ms, 1024)
def HZN(+acc: List<&2, U32>, +vo: List<&2, U32>, +ms: List<&2, CE1.Mm>, +k: Nat, +nl: U32,
    +hp: {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(ms) : List<&2, U32>}, +hk: {Nat.add(k, U32.to_nat(nl)) == 1024n : Nat})
    -> {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(k), acc), vo), BL.zeros(U32.to_nat(nl))) == CE2.plain(ms, 1024n) : List<&2, U32>}:
  -LU = List<&2, U32>
  +N = U32.to_nat(nl)
  Equal.trans(LU, Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.zeros(k), acc), vo), BL.zeros(N)), BL.app(CE2.tarb(ms), BL.app(BL.zeros(k), BL.zeros(N))), CE2.plain(ms, 1024n),
    HZ(acc, vo, ms, k, BL.zeros(N), hp),
    Equal.trans(LU, BL.app(CE2.tarb(ms), BL.app(BL.zeros(k), BL.zeros(N))), BL.app(CE2.tarb(ms), BL.zeros(Nat.add(k, N))), CE2.plain(ms, 1024n),
      Equal.cong(LU, LU, z => BL.app(CE2.tarb(ms), z), BL.app(BL.zeros(k), BL.zeros(N)), BL.zeros(Nat.add(k, N)), ZZB(k, N)),
      Equal.cong(Nat, LU, z => BL.app(CE2.tarb(ms), BL.zeros(z)), Nat.add(k, N), 1024n, hk)))

# The end facts
# -------------

# GK True's facts from TIE / EJ and the history (cg8g5e GKT)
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

# 1024 zeros as ce9 ZE (e = 0)
def ZE0() -> CE9.ZE(1024n):
  +X = U32.to_nat(1024)
  +e1 = Equal.trans(Nat, 1024n, X, Nat.add(X, 0n), Equal.sym(Nat, X, 1024n, E1024()), Equal.sym(Nat, Nat.add(X, 0n), X, Nt.add.comm(X, 0n)))
  (0n, (e1, (1024, Equal.sym(Nat, X, 1024n, E1024()))))

# the image's OS at the zeros' batch out by hand (cb = nl zeros, z = 1024)
def OSZ(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32, +nl: U32, +sc: Tar.Sc, +bxi: Tar.Bx, +a: List<&2, U32>, +vo: List<&2, U32>, +fds: List<&2, M.Fd>,
    +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, tie: CE9.TIE(w, roots0, ms, xe, Tar.sc_tot(sc)), ebk: CE9.BXK(CE19.C0(level, threads), L, bxi),
    +hp: {Lk.rev_onto(List.append(&2, U32, a, vo), BL.zeros(U32.to_nat(nl))) == CE2.plain(ms, 1024n) : List<&2, U32>})
    -> CE9.OS(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.SCPlain{Tar.CsZero{nl}, False{}, sc, bxi}, Tar.AArr{Array.new(U32, 2n, 0)}, List.append(&2, U32, a, vo), fds):
  (ms, (xe, ([], (1024n, (tie, (ebk, (CE9.BZ(U32.to_nat(nl)), (hp, (Unit{}, (Unit{}, (ZE0(), {==})))))))))))

# two copies of a TIE (its parts are Data)
def TT2(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, +tot: U64.U64) -> Type:
  Sigma<&1, &1, CE9.TIE(w, roots0, ms, xe, tot), _ => CE9.TIE(w, roots0, ms, xe, tot)>

def TD(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xe: List<&2, Fs.Xe>, +tot: U64.U64, tie: CE9.TIE(w, roots0, ms, xe, tot)) -> TT2(w, roots0, ms, xe, tot):
  match tie:
    case (+pre, (+eO, (+er, (+etT, (+fO, (+hok, +hl)))))):
      ((pre, (eO, (er, (etT, (fO, (hok, hl)))))), (pre, (eO, (er, (etT, (fO, (hok, hl)))))))
