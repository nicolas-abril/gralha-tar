# tar_entries: the xs tie (UNIQ). ce9's TIE keeps its own entry list xs_O,
# a suffix of the whole walk's list F with tot == rtot(xs_O), rfit(xs_O);
# J (cr7 CW/CMT) has its own xs_J with the same three facts (ce12 SUFJ for
# the suffix). Two suffixes of one list are one inside the other (SUFCMP);
# rtot grows strictly along a fitting list (GROW: xok's room(t2) rules out
# tot_next's saturated branch, so t2 = tot + mcost with no wrap, mcost >=
# 511), so equal rtot forces equal suffixes (UNIQ, XSEQ).
# No closed 2^k conversion: every closed fact is a U64 word computation
# (carry/lt/room of literal words), and the Nat bounds stay symbolic.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./cr7.bend as C7
import ./ce12.bend as CE12

# U64 arithmetic without wrap
# ---------------------------

# x <= X from not (X < x)
def NLE(+x: U64.U64, +X: U64.U64, +h: {U64.lt(X, x) == False{} : Bool}) -> {Nat.is_lt(U64.to_nat(x), 1n+U64.to_nat(X)) == True{} : Bool}:
  Nt.nlt.le(U64.to_nat(x), U64.to_nat(X), Equal.trans(Bool, Nat.is_lt(U64.to_nat(X), U64.to_nat(x)), U64.lt(X, x), False{}, Equal.sym(Bool, U64.lt(X, x), Nat.is_lt(U64.to_nat(X), U64.to_nat(x)), UP.LT(X, x)), h))

# no carry: the sum is below 2^64
def FIT(+X: U64.U64, +Y: U64.U64, +hc: {U64.carry(X, Y) == False{} : Bool}) -> {Nat.is_lt(Nat.add(U64.to_nat(X), U64.to_nat(Y)), U64.up(64n, 1n)) == True{} : Bool}:
  +b = Nat.is_lt(Nat.add(U64.to_nat(X), U64.to_nat(Y)), U64.up(64n, 1n))
  Nt.not.f(b, Equal.trans(Bool, False{}, U64.carry(X, Y), Bool.not(b), Equal.sym(Bool, U64.carry(X, Y), False{}, hc), UP.CARRY(X, Y)))

# x <= X, y <= Y, X + Y does not carry: x + y is the sum ...
def NWE(+x: U64.U64, +y: U64.U64, +X: U64.U64, +Y: U64.U64, +hx: {Nat.is_lt(U64.to_nat(x), 1n+U64.to_nat(X)) == True{} : Bool}, +hy: {Nat.is_lt(U64.to_nat(y), 1n+U64.to_nat(Y)) == True{} : Bool}, +hc: {U64.carry(X, Y) == False{} : Bool})
    -> {U64.to_nat(U64.add(x, y)) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}:
  UP.ADDFIT(x, y, Nt.le.lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), Nat.add(U64.to_nat(X), U64.to_nat(Y)), U64.up(64n, 1n), Nt.add.le(U64.to_nat(x), U64.to_nat(y), U64.to_nat(X), U64.to_nat(Y), hx, hy), FIT(X, Y, hc)))

# ... and at most X + Y
def NWB(+x: U64.U64, +y: U64.U64, +X: U64.U64, +Y: U64.U64, +hx: {Nat.is_lt(U64.to_nat(x), 1n+U64.to_nat(X)) == True{} : Bool}, +hy: {Nat.is_lt(U64.to_nat(y), 1n+U64.to_nat(Y)) == True{} : Bool}, +hc: {U64.carry(X, Y) == False{} : Bool})
    -> {Nat.is_lt(U64.to_nat(U64.add(x, y)), 1n+U64.to_nat(U64.add(X, Y))) == True{} : Bool}:
  +S = Nat.add(U64.to_nat(x), U64.to_nat(y))
  +R = Nat.add(U64.to_nat(X), U64.to_nat(Y))
  Nt.le.rwb(U64.to_nat(U64.add(x, y)), R, U64.to_nat(U64.add(X, Y)), Equal.sym(Nat, U64.to_nat(U64.add(X, Y)), R, UP.ADDNC(X, Y, hc)),
    Nt.le.rw(U64.to_nat(U64.add(x, y)), S, R, NWE(x, y, X, Y, hx, hy, hc), Nt.add.le(U64.to_nat(x), U64.to_nat(y), U64.to_nat(X), U64.to_nat(Y), hx, hy)))

def POSA(a: Nat, +b: Nat, +h: {Nat.is_lt(0n, b) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      {==}

def LTA(T: Nat, +K: Nat, +h: {Nat.is_lt(0n, K) == True{} : Bool}) -> {Nat.is_lt(T, Nat.add(T, K)) == True{} : Bool}:
  match T:
    case 0n:
      h
    case 1n+p:
      LTA(p, K, h)

def LTIRR(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      LTIRR(p)

# rtot grows by each fitting entry
# --------------------------------

# closed word facts (U64 word arithmetic only)
def ONE() -> U64.U64:
  U64.U64{1, 0}

def HC1() -> {U64.carry(Tar.arch_cap(), U64.from_u32(511)) == False{} : Bool}:
  {==}

def HC2() -> {U64.carry(ONE(), U64.add(Tar.arch_cap(), U64.from_u32(511))) == False{} : Bool}:
  {==}

def HC3() -> {U64.carry(Tar.arch_cap(), U64.add(ONE(), U64.add(Tar.arch_cap(), U64.from_u32(511)))) == False{} : Bool}:
  {==}

def P511() -> {Nat.is_lt(0n, U64.to_nat(U64.from_u32(511))) == True{} : Bool}:
  {==}

def HF(+c: U32) -> {U64.lt(U64.from_u32(c), ONE()) == True{} : Bool}:
  {==}

# tot_next's unsaturated branch: tot + mcost, no wrap, mcost >= 511
def GF(+T: U64.U64, +sz: U64.U64, +c32: U32, +hT: {U64.lt(Tar.arch_cap(), T) == False{} : Bool}, +hs: {U64.lt(Tar.arch_cap(), sz) == False{} : Bool})
    -> {Nat.is_lt(U64.to_nat(T), U64.to_nat(U64.add(T, U64.add(U64.from_u32(c32), U64.add_u32(sz, 511))))) == True{} : Bool}:
  +C = Tar.arch_cap()
  +f511 = U64.from_u32(511)
  +A1 = U64.add(C, f511)
  +one = ONE()
  +A2 = U64.add(one, A1)
  +fc = U64.from_u32(c32)
  +s = U64.add(sz, f511)
  +cost = U64.add(fc, s)
  %Equal.sym(U64.U64, U64.add_u32(sz, 511), s, UP.ADDU32(sz, 511)) : {Nat.is_lt(U64.to_nat(T), U64.to_nat(U64.add(T, U64.add(fc, _)))) == True{} : Bool}
  +hsC = NLE(sz, C, hs)
  +h511 = Nt.le.refl(U64.to_nat(f511))
  +hc1 = HC1()
  +Ns = NWE(sz, f511, C, f511, hsC, h511, hc1)
  +Bs = NWB(sz, f511, C, f511, hsC, h511, hc1)
  +hf0 = Equal.trans(Bool, Nat.is_lt(U64.to_nat(fc), U64.to_nat(one)), U64.lt(fc, one), True{}, Equal.sym(Bool, U64.lt(fc, one), Nat.is_lt(U64.to_nat(fc), U64.to_nat(one)), UP.LT(fc, one)), HF(c32))
  +hf = Nt.lt.le1(U64.to_nat(fc), U64.to_nat(one), hf0)
  +hc2 = HC2()
  +Nc = NWE(fc, s, one, A1, hf, Bs, hc2)
  +Bc = NWB(fc, s, one, A1, hf, Bs, hc2)
  +hTC = NLE(T, C, hT)
  +hc3 = HC3()
  +Nt2 = NWE(T, cost, C, A2, hTC, Bc, hc3)
  +p511 = P511()
  +ps = Nt.lt.sub2(0n, U64.to_nat(s), Nat.add(U64.to_nat(sz), U64.to_nat(f511)), Ns, POSA(U64.to_nat(sz), U64.to_nat(f511), p511))
  +pc = Nt.lt.sub2(0n, U64.to_nat(cost), Nat.add(U64.to_nat(fc), U64.to_nat(s)), Nc, POSA(U64.to_nat(fc), U64.to_nat(s), ps))
  Nt.lt.sub2(U64.to_nat(T), U64.to_nat(U64.add(T, cost)), Nat.add(U64.to_nat(T), U64.to_nat(cost)), Nt2, LTA(U64.to_nat(T), U64.to_nat(cost), pc))

# the saturated branch (Z) has no room
def RZ() -> {Tar.room(U64.add_u32(Tar.arch_cap(), 1)) == False{} : Bool}:
  {==}

def GT(c: Bool, +T: U64.U64, +sz: U64.U64, +c32: U32, +Z: U64.U64, +hz: {Tar.room(Z) == False{} : Bool}, +ec: {Bool.or(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz)) == c : Bool},
    +hr: {Tar.room(Bool.pick(U64.U64, c, Z, U64.add(T, U64.add(U64.from_u32(c32), U64.add_u32(sz, 511))))) == True{} : Bool})
    -> {Nat.is_lt(U64.to_nat(T), U64.to_nat(Bool.pick(U64.U64, c, Z, U64.add(T, U64.add(U64.from_u32(c32), U64.add_u32(sz, 511)))))) == True{} : Bool}:
  match c:
    case True{}:
      Nt.clash.ft({Nat.is_lt(U64.to_nat(T), U64.to_nat(Z)) == True{} : Bool}, Equal.trans(Bool, False{}, Tar.room(Z), True{}, Equal.sym(Bool, Tar.room(Z), False{}, hz), hr))
    case False{}:
      GF(T, sz, c32, Nt.ORL(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz), ec), Nt.ORR(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz), ec))

def GX(+x: Fs.Xe, +T: U64.U64, +h: {C7.xok(x, T) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(T), U64.to_nat(C7.xtot(x, T))) == True{} : Bool}:
  match x:
    case Fs.Xe{Fs.Ent{+p, +k}, +u, +g}:
      +ph = Wo.e_path(p, k)
      +lk = Wo.e_link(k)
      +sz = Wo.e_size(k)
      +c32 = (4096 + Hd.slen(ph) + Hd.slen(lk) + Hd.slen(u) + Hd.slen(g) : U32)
      +t2 = Tar.tot_next(T, sz, Tar.mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(u), Hd.slen(g), sz))
      GT(Bool.or(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz)), T, sz, c32, U64.add_u32(Tar.arch_cap(), 1), RZ(), {==}, Arr.BP.and.r(Tar.str4_ok(ph, lk, u, g), Tar.room(t2), h))

def GROW(+x: Fs.Xe, +t: List<&2, Fs.Xe>, +h: {C7.rfit(Con{x, t}) == True{} : Bool}) -> {Nat.is_lt(U64.to_nat(C7.rtot(t)), U64.to_nat(C7.rtot(Con{x, t}))) == True{} : Bool}:
  GX(x, C7.rtot(t), Arr.BP.and.r(C7.rfit(t), C7.xok(x, C7.rtot(t)), h))

# along a fitting list: rtot(s) <= rtot(q ++ s), strictly when q is not empty
def SLE(q: List<&2, Fs.Xe>, +s: List<&2, Fs.Xe>, +h: {C7.rfit(List.append(&2, Fs.Xe, q, s)) == True{} : Bool})
    -> {Nat.is_lt(U64.to_nat(C7.rtot(s)), 1n+U64.to_nat(C7.rtot(List.append(&2, Fs.Xe, q, s)))) == True{} : Bool}:
  match q:
    case Nil{}:
      Nt.le.refl(U64.to_nat(C7.rtot(s)))
    case Con{+x, +r}:
      +rs = List.append(&2, Fs.Xe, r, s)
      +hr = Arr.BP.and.l(C7.rfit(rs), C7.xok(x, C7.rtot(rs)), h)
      Nt.lt.le1(U64.to_nat(C7.rtot(s)), U64.to_nat(C7.rtot(Con{x, rs})), Nt.le.lt(U64.to_nat(C7.rtot(s)), U64.to_nat(C7.rtot(rs)), U64.to_nat(C7.rtot(Con{x, rs})), SLE(r, s, hr), GROW(x, rs, h)))

def SLT(+x: Fs.Xe, +r: List<&2, Fs.Xe>, +s: List<&2, Fs.Xe>, +h: {C7.rfit(Con{x, List.append(&2, Fs.Xe, r, s)}) == True{} : Bool})
    -> {Nat.is_lt(U64.to_nat(C7.rtot(s)), U64.to_nat(C7.rtot(Con{x, List.append(&2, Fs.Xe, r, s)}))) == True{} : Bool}:
  +rs = List.append(&2, Fs.Xe, r, s)
  +hr = Arr.BP.and.l(C7.rfit(rs), C7.xok(x, C7.rtot(rs)), h)
  Nt.le.lt(U64.to_nat(C7.rtot(s)), U64.to_nat(C7.rtot(rs)), U64.to_nat(C7.rtot(Con{x, rs})), SLE(r, s, hr), GROW(x, rs, h))

# suffixes of one list
# --------------------

def TL(l: List<&2, Fs.Xe>) -> List<&2, Fs.Xe>:
  match l:
    case Nil{}:
      []
    case Con{+h, +t}:
      t

def SUF(+s1: List<&2, Fs.Xe>, +s2: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, List<&2, Fs.Xe>, q => {s1 == List.append(&2, Fs.Xe, q, s2) : List<&2, Fs.Xe>}>

def SUFCMP(p1: List<&2, Fs.Xe>, p2: List<&2, Fs.Xe>, +s1: List<&2, Fs.Xe>, +s2: List<&2, Fs.Xe>,
    +e: {List.append(&2, Fs.Xe, p1, s1) == List.append(&2, Fs.Xe, p2, s2) : List<&2, Fs.Xe>}) -> Either<&1, &1, SUF(s1, s2), SUF(s2, s1)>:
  match p1, p2:
    case Nil{}, Nil{}:
      Inl{([], e)}
    case Nil{}, Con{+b, +u}:
      Inl{(Con{b, u}, e)}
    case Con{+a, +t}, Nil{}:
      Inr{(Con{a, t}, Equal.sym(List<&2, Fs.Xe>, List.append(&2, Fs.Xe, Con{a, t}, s1), s2, e))}
    case Con{+a, +t}, Con{+b, +u}:
      SUFCMP(t, u, s1, s2, Equal.cong(List<&2, Fs.Xe>, List<&2, Fs.Xe>, z => TL(z), Con{a, List.append(&2, Fs.Xe, t, s1)}, Con{b, List.append(&2, Fs.Xe, u, s2)}, e))

def XC(+x: Fs.Xe, +t: List<&2, Fs.Xe>) -> List<&2, Fs.Xe>:
  Con{x, t}

# a proper suffix has a smaller rtot: equal rtot, then equal lists
def UQ0(q: List<&2, Fs.Xe>, +s1: List<&2, Fs.Xe>, +s2: List<&2, Fs.Xe>, +h: {s1 == List.append(&2, Fs.Xe, q, s2) : List<&2, Fs.Xe>},
    +et: {C7.rtot(s1) == C7.rtot(s2) : U64.U64}, +f1: {C7.rfit(s1) == True{} : Bool}) -> {s1 == s2 : List<&2, Fs.Xe>}:
  match q:
    case Nil{}:
      h
    case Con{+x, +r}:
      +qs = XC(x, List.append(&2, Fs.Xe, r, s2))
      +hs = Equal.sym(List<&2, Fs.Xe>, s1, qs, h)
      +f2 = Equal.trans(Bool, C7.rfit(qs), C7.rfit(s1), True{}, Equal.cong(List<&2, Fs.Xe>, Bool, z => C7.rfit(z), qs, s1, hs), f1)
      +n = U64.to_nat(C7.rtot(s2))
      +lt1 = SLT(x, r, s2, f2)
      +eR = Equal.trans(Nat, U64.to_nat(C7.rtot(qs)), U64.to_nat(C7.rtot(s1)), n, Equal.cong(List<&2, Fs.Xe>, Nat, z => U64.to_nat(C7.rtot(z)), qs, s1, hs), Equal.cong(U64.U64, Nat, z => U64.to_nat(z), C7.rtot(s1), C7.rtot(s2), et))
      +lt2 = Nt.lt.sub2(n, n, U64.to_nat(C7.rtot(qs)), Equal.sym(Nat, U64.to_nat(C7.rtot(qs)), n, eR), lt1)
      Nt.clash.ft({s1 == s2 : List<&2, Fs.Xe>}, Equal.trans(Bool, False{}, Nat.is_lt(n, n), True{}, Equal.sym(Bool, Nat.is_lt(n, n), False{}, LTIRR(n)), lt2))

def UQL(+s1: List<&2, Fs.Xe>, +s2: List<&2, Fs.Xe>, d: SUF(s1, s2), +et: {C7.rtot(s1) == C7.rtot(s2) : U64.U64}, +f1: {C7.rfit(s1) == True{} : Bool}) -> {s1 == s2 : List<&2, Fs.Xe>}:
  match d:
    case (q, h):
      UQ0(q, s1, s2, h, et, f1)

def UQ(+s1: List<&2, Fs.Xe>, +s2: List<&2, Fs.Xe>, r: Either<&1, &1, SUF(s1, s2), SUF(s2, s1)>, +et: {C7.rtot(s1) == C7.rtot(s2) : U64.U64},
    +f1: {C7.rfit(s1) == True{} : Bool}, +f2: {C7.rfit(s2) == True{} : Bool}) -> {s1 == s2 : List<&2, Fs.Xe>}:
  match r:
    case Inl{d}:
      UQL(s1, s2, d, et, f1)
    case Inr{d}:
      Equal.sym(List<&2, Fs.Xe>, s2, s1, UQL(s2, s1, d, Equal.sym(U64.U64, C7.rtot(s1), C7.rtot(s2), et), f2))

def UNIQ(+F: List<&2, Fs.Xe>, +p1: List<&2, Fs.Xe>, +s1: List<&2, Fs.Xe>, +p2: List<&2, Fs.Xe>, +s2: List<&2, Fs.Xe>,
    +e1: {F == List.append(&2, Fs.Xe, p1, s1) : List<&2, Fs.Xe>}, +e2: {F == List.append(&2, Fs.Xe, p2, s2) : List<&2, Fs.Xe>},
    +et: {C7.rtot(s1) == C7.rtot(s2) : U64.U64}, +f1: {C7.rfit(s1) == True{} : Bool}, +f2: {C7.rfit(s2) == True{} : Bool}) -> {s1 == s2 : List<&2, Fs.Xe>}:
  -L = List<&2, Fs.Xe>
  +e = Equal.trans(L, List.append(&2, Fs.Xe, p1, s1), F, List.append(&2, Fs.Xe, p2, s2), Equal.sym(L, F, List.append(&2, Fs.Xe, p1, s1), e1), e2)
  UQ(s1, s2, SUFCMP(p1, p2, s1, s2, e), et, f1, f2)

# O's xs (TIE's first conjuncts) is J's xs (ce12 SUFJ, J's tot/rfit)
def XSEQ(+w: Fs.World, +roots0: List<&2, String>, +xO: List<&2, Fs.Xe>, +xJ: List<&2, Fs.Xe>, +tot: U64.U64, +preO: List<&2, Fs.Xe>,
    +eO: {M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []})) == List.append(&2, Fs.Xe, preO, xO) : List<&2, Fs.Xe>},
    ext: CE12.EXT(M.vroots(roots0, True{}, w, M.Va{[], []}), xJ),
    +tO: {tot == C7.rtot(xO) : U64.U64}, +tJ: {tot == C7.rtot(xJ) : U64.U64}, +fO: {C7.rfit(xO) == True{} : Bool}, +fJ: {C7.rfit(xJ) == True{} : Bool})
    -> {xO == xJ : List<&2, Fs.Xe>}:
  match ext:
    case (+preJ, +eJ):
      UNIQ(M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []})), preO, xO, preJ, xJ, eO, eJ,
        Equal.trans(U64.U64, C7.rtot(xO), tot, C7.rtot(xJ), Equal.sym(U64.U64, tot, C7.rtot(xO), tO), tJ), fO, fJ)
