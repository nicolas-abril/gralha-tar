# bridge-real, layer 70: the counting facts a member step of tar x needs
# for rl53 MST's descriptor and fuel conjuncts (source-generic).
#   SDL: sdec(stk, B) gives slen(stk) <= B (the held parents are at most
#     the model's descriptors).
#   DFRL: dfr(ds, fs) gives |ds| <= dres(fs) (the deferred directories
#     are at most the end pass's opens).
#   NDL / CLL: a cleaned name has at most comps(p) components.
#   NPLL: npl(l, n) == |l| + n.
#   fcq(k, l): k copies of pf(l, .) (2 |l| each): what the end pass's fuel
#     rl31 fc over k deferred directories gains when every stack grows by
#     |l| (FCN: fc(ds, npl(l, s)) <= fc(ds, s) + fcq(|ds|, l); FCQ_M:
#     monotone in k).
#   QG: the stack after a member's parents phase (rl13 spush of rl19
#     ptodo onto sdrop(pk)) raises fc by at most fcq(|ds|, P).
#   FB: the parents phase's fuel pf2(pk, pf(ptodo, p)) <= pf2(B, pf(P, p))
#     when slen(stk) <= B.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl16.bend as RL16
import ./rl19.bend as RL19
import ./rl31.bend as RL31
import ./rl53.bend as RL53
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Lengths
# -------

def SDL(stk: List<&2, Tar.Pd>, +B: Nat, +h: {RL4.sdec(stk, B) == True{} : Bool}) -> {Nat.is_lt(RL13.slen(stk), 1n+B) == True{} : Bool}:
  match stk:
    case Nil{}:
      {==}
    case Con{Tar.Pd{+n, +fd}, +t}:
      +F = U32.to_nat(fd)
      +h1 = Arr.BP.and.l(Nat.is_lt(F, B), RL4.sdec(t, F), h)
      +h2 = Arr.BP.and.r(Nat.is_lt(F, B), RL4.sdec(t, F), h)
      Nt.le.lt(RL13.slen(t), F, B, SDL(t, F, h2), h1)

def DFRL(ds: List<&2, Tar.Dm>, fs: List<&2, M.Df>, +ns: List<&2, Fs.Node>, +cwd: Nat, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +h: {RL4.dfr(ds, fs, ns, cwd, r, us, gs) == True{} : Bool}) -> {Nat.is_lt(List.length(&2, Tar.Dm, ds), 1n+RL53.dres(fs)) == True{} : Bool}:
  match ds, fs:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{f, t}:
      Nt.clash.ft({Nat.is_lt(0n, 1n+RL53.dres(Con{f, t})) == True{} : Bool}, h)
    case Con{d, s}, Nil{}:
      Nt.clash.ft({Nat.is_lt(List.length(&2, Tar.Dm, Con{d, s}), 1n) == True{} : Bool}, h)
    case Con{+d, +s}, Con{M.Df{+cs, +m, +un, +gn}, +t}:
      +A = RL4.dm_df(d, M.Df{cs, m, un, gn}, ns, cwd, r, us, gs)
      +ih = DFRL(s, t, ns, cwd, r, us, gs, Arr.BP.and.r(A, RL4.dfr(s, t, ns, cwd, r, us, gs), h))
      Nt.le.trans(List.length(&2, Tar.Dm, s), RL53.dres(t), Nat.add(List.length(&2, String, cs), RL53.dres(t)), ih, Nt.le.addl(List.length(&2, String, cs), RL53.dres(t)))

def NDL.b(b: Bool, +c: String, +X: List<&2, String>, +t: List<&2, String>, +ih: {Nat.is_lt(List.length(&2, String, X), 1n+List.length(&2, String, t)) == True{} : Bool})
    -> {Nat.is_lt(List.length(&2, String, M.sapp(Bool.pick(List<&2, String>, b, [], [c]), X)), 2n+List.length(&2, String, t)) == True{} : Bool}:
  match b:
    case True{}:
      Nt.lt.succ(List.length(&2, String, X), 1n+List.length(&2, String, t), ih)
    case False{}:
      ih

def NDL(cs: List<&2, String>) -> {Nat.is_lt(List.length(&2, String, M.no_dots(cs)), 1n+List.length(&2, String, cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      NDL.b(M.is_dot(c), c, M.no_dots(t), t, NDL(t))

# a cleaned name has at most comps(p) components
def CLL(+p: String, +cs: List<&2, String>, +h: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>})
    -> {Nat.is_lt(List.length(&2, String, cs), 1n+List.length(&2, String, M.comps(p))) == True{} : Bool}:
  +L = M.no_dots(M.comps(p))
  +e = RL16.CLEAN_GO(M.cs_ok(L), L, cs, h)
  Nt.le.rw(List.length(&2, String, cs), List.length(&2, String, L), List.length(&2, String, M.comps(p)),
    Equal.cong(List<&2, String>, Nat, y => List.length(&2, String, y), cs, L, Equal.sym(List<&2, String>, L, cs, e)), NDL(M.comps(p)))

def NPLL(l: List<&2, String>, +n: Nat) -> {RL13.npl(l, n) == Nat.add(List.length(&2, String, l), n) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.trans(Nat, RL13.npl(t, 1n+n), Nat.add(List.length(&2, String, t), 1n+n), 1n+Nat.add(List.length(&2, String, t), n),
        NPLL(t, 1n+n), Arr.C4.Nat.add_succ(List.length(&2, String, t), n))

# The end pass's fuel as the stack grows
# --------------------------------------

def fcq(k: Nat, +l: List<&2, String>) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+j:
      RL13.pf(l, fcq(j, l))

def NPLS(l: List<&2, String>, +s: Nat) -> {RL13.npl(l, 1n+s) == 1n+RL13.npl(l, s) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      NPLS(t, 1n+s)

def NPLC(cs: List<&2, String>, +l: List<&2, String>, +s: Nat) -> {RL13.npl(cs, RL13.npl(l, s)) == RL13.npl(l, RL13.npl(cs, s)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.trans(Nat, RL13.npl(t, 1n+RL13.npl(l, s)), RL13.npl(t, RL13.npl(l, 1n+s)), RL13.npl(l, RL13.npl(t, 1n+s)),
        Equal.cong(Nat, Nat, y => RL13.npl(t, y), 1n+RL13.npl(l, s), RL13.npl(l, 1n+s), Equal.sym(Nat, RL13.npl(l, 1n+s), 1n+RL13.npl(l, s), NPLS(l, s))),
        NPLC(t, l, 1n+s))

def PFS(l: List<&2, String>, +p: Nat) -> {RL13.pf(l, Nat.add(2n, p)) == Nat.add(2n, RL13.pf(l, p)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.cong(Nat, Nat, z => Nat.add(2n, z), RL13.pf(t, Nat.add(2n, p)), Nat.add(2n, RL13.pf(t, p)), PFS(t, p))

def PF2N(l: List<&2, String>, +s: Nat, +Y: Nat) -> {RL13.pf2(RL13.npl(l, s), Y) == RL13.pf(l, RL13.pf2(s, Y)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.trans(Nat, RL13.pf2(RL13.npl(t, 1n+s), Y), RL13.pf(t, RL13.pf2(1n+s, Y)), Nat.add(2n, RL13.pf(t, RL13.pf2(s, Y))),
        PF2N(t, 1n+s, Y), PFS(t, RL13.pf2(s, Y)))

def PFM(l: List<&2, String>, +R: Nat, +Q: Nat) -> {RL13.pf(l, Nat.add(R, Q)) == Nat.add(R, RL13.pf(l, Q)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.trans(Nat, Nat.add(2n, RL13.pf(t, Nat.add(R, Q))), Nat.add(2n, Nat.add(R, RL13.pf(t, Q))), Nat.add(R, Nat.add(2n, RL13.pf(t, Q))),
        Equal.cong(Nat, Nat, z => Nat.add(2n, z), RL13.pf(t, Nat.add(R, Q)), Nat.add(R, RL13.pf(t, Q)), PFM(t, R, Q)),
        RL53.SW(2n, R, RL13.pf(t, Q)))

def FCN(ds: List<&2, Tar.Dm>, +l: List<&2, String>, +s: Nat)
    -> {Nat.is_lt(RL31.fc(ds, RL13.npl(l, s)), 1n+Nat.add(RL31.fc(ds, s), fcq(List.length(&2, Tar.Dm, ds), l))) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Tar.Dm{+cs, hh, dev, ino}, +t}:
      +S1 = RL13.npl(l, s)
      +F = RL31.fc(t, RL13.npl(cs, s))
      +Q = fcq(List.length(&2, Tar.Dm, t), l)
      +F0 = RL31.fc(t, RL13.npl(cs, S1))
      +A0 = Nat.add((4n + 0n : Nat), F0)
      +A1 = Nat.add((4n + 0n : Nat), Nat.add(F, Q))
      +A4 = Nat.add((4n + 0n : Nat), F)
      +R = RL13.pf2(s, RL13.pf(cs, A4))
      +e1 = Equal.cong(Nat, Nat, y => RL31.fc(t, y), RL13.npl(cs, S1), RL13.npl(l, RL13.npl(cs, s)), NPLC(cs, l, s))
      +h1 = Nt.le.rw(F0, RL31.fc(t, RL13.npl(l, RL13.npl(cs, s))), Nat.add(F, Q), e1, FCN(t, l, RL13.npl(cs, s)))
      +h2 = Nt.add.le.r((4n + 0n : Nat), F0, Nat.add(F, Q), h1)
      +h3 = RL31.PF2_MP(S1, RL13.pf(cs, A0), RL13.pf(cs, A1), RL31.PF_MP(cs, A0, A1, h2))
      +eA = Equal.sym(Nat, Nat.add(A4, Q), A1, Arr.C4.Nat.add_assoc((4n + 0n : Nat), F, Q))
      +eB = Equal.trans(Nat, RL13.pf(cs, A1), RL13.pf(cs, Nat.add(A4, Q)), Nat.add(RL13.pf(cs, A4), Q),
        Equal.cong(Nat, Nat, y => RL13.pf(cs, y), A1, Nat.add(A4, Q), eA),
        Equal.sym(Nat, Nat.add(RL13.pf(cs, A4), Q), RL13.pf(cs, Nat.add(A4, Q)), RL31.PF_ADD(cs, A4, Q)))
      +eC = Equal.trans(Nat, RL13.pf2(s, RL13.pf(cs, A1)), RL13.pf2(s, Nat.add(RL13.pf(cs, A4), Q)), Nat.add(R, Q),
        Equal.cong(Nat, Nat, y => RL13.pf2(s, y), RL13.pf(cs, A1), Nat.add(RL13.pf(cs, A4), Q), eB),
        Equal.sym(Nat, Nat.add(R, Q), RL13.pf2(s, Nat.add(RL13.pf(cs, A4), Q)), RL31.PF2_ADD(s, RL13.pf(cs, A4), Q)))
      +eD = Equal.trans(Nat, RL13.pf2(S1, RL13.pf(cs, A1)), RL13.pf(l, RL13.pf2(s, RL13.pf(cs, A1))), Nat.add(R, RL13.pf(l, Q)),
        PF2N(l, s, RL13.pf(cs, A1)),
        Equal.trans(Nat, RL13.pf(l, RL13.pf2(s, RL13.pf(cs, A1))), RL13.pf(l, Nat.add(R, Q)), Nat.add(R, RL13.pf(l, Q)),
          Equal.cong(Nat, Nat, y => RL13.pf(l, y), RL13.pf2(s, RL13.pf(cs, A1)), Nat.add(R, Q), eC),
          PFM(l, R, Q)))
      Nt.le.rwb(RL13.pf2(S1, RL13.pf(cs, A0)), RL13.pf2(S1, RL13.pf(cs, A1)), Nat.add(R, RL13.pf(l, Q)), eD, h3)

def FCQ_M(k: Nat, k2: Nat, +l: List<&2, String>, +h: {Nat.is_lt(k, 1n+k2) == True{} : Bool}) -> {Nat.is_lt(fcq(k, l), 1n+fcq(k2, l)) == True{} : Bool}:
  match k, k2:
    case 0n, b:
      {==}
    case 1n+a, 0n:
      Nt.lt0.no({Nat.is_lt(fcq(1n+a, l), 1n+fcq(0n, l)) == True{} : Bool}, a, h)
    case 1n+(+a), 1n+(+b):
      RL31.PF_MP(l, fcq(a, l), fcq(b, l), FCQ_M(a, b, l, h))

# the stack after the parents phase raises fc by at most fcq(|ds|, P)
def QG(+ds: List<&2, Tar.Dm>, +stk: List<&2, Tar.Pd>, +P: List<&2, String>, +n: Nat)
    -> {Nat.is_lt(RL31.fc(ds, RL13.slen(RL13.spush(RL19.ptodo(stk, P), RL13.sdrop(RL19.pk(stk, P), stk), n))), 1n+Nat.add(RL31.fc(ds, RL13.slen(stk)), fcq(List.length(&2, Tar.Dm, ds), P))) == True{} : Bool}:
  +S = RL13.slen(stk)
  +T = RL19.ptodo(stk, P)
  +D = RL13.slen(RL13.sdrop(RL19.pk(stk, P), stk))
  +e0 = RL31.SLEN_SPUSH(T, RL13.sdrop(RL19.pk(stk, P), stk), n)
  +ha = RL31.NPL_MN(T, D, S, RL31.SLEN_SDROP(RL19.pk(stk, P), stk))
  +hb = RL31.NPL_DROP(RL19.pc(stk, P), P, S)
  +hc = Nt.le.rw(RL13.slen(RL13.spush(T, RL13.sdrop(RL19.pk(stk, P), stk), n)), RL13.npl(T, D), RL13.npl(P, S), e0, Nt.le.trans(RL13.npl(T, D), RL13.npl(T, S), RL13.npl(P, S), ha, hb))
  Nt.le.trans(RL31.fc(ds, RL13.slen(RL13.spush(T, RL13.sdrop(RL19.pk(stk, P), stk), n))), RL31.fc(ds, RL13.npl(P, S)), Nat.add(RL31.fc(ds, S), fcq(List.length(&2, Tar.Dm, ds), P)),
    RL31.FC_M(ds, RL13.slen(RL13.spush(T, RL13.sdrop(RL19.pk(stk, P), stk), n)), RL13.npl(P, S), hc), FCN(ds, P, S))

# the parents phase's fuel
def FB(+stk: List<&2, Tar.Pd>, +P: List<&2, String>, +B: Nat, +p: Nat, +h: {Nat.is_lt(RL13.slen(stk), 1n+B) == True{} : Bool})
    -> {Nat.is_lt(RL13.pf2(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), p)), 1n+RL13.pf2(B, RL13.pf(P, p))) == True{} : Bool}:
  Nt.le.trans(RL13.pf2(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), p)), RL13.pf2(RL19.pk(stk, P), RL13.pf(P, p)), RL13.pf2(B, RL13.pf(P, p)),
    RL31.PF2_MP(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), p), RL13.pf(P, p), RL31.PF_DROP(RL19.pc(stk, P), P, p)),
    RL31.PF2_MK(RL19.pk(stk, P), B, RL13.pf(P, p), Nt.le.trans(RL19.pk(stk, P), RL13.slen(stk), B, RL31.PK_LE(stk, P), h)))
