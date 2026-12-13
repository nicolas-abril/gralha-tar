# bridge-real, layer 31: the measures of tar x's end pass over the
# deferred list (for rl32 FIN_L).
#   fc(ds, s): the fuel the end pass spends on ds when every stack it
#     starts a directory from is at most s long: per directory comps,
#     rl27's 2 per close (<= s) + 2 per open (<= |comps|) + 4, the tail
#     from s + |comps| (the stack after: rl13 spush of the parents still
#     to open onto what was kept).
#   bnd(ds, n): the descriptor words the end pass can reach from n
#     (each directory adds at most |comps|).
#   Monotonicity of rl13 npl/pf/pf2 and of fc/bnd, ldrop/ini shrink, the
#   stack's length after spush/sdrop, pk <= slen (rl19 HK), cancellation,
#   and dset keeps cwd/root/accounts in dfr/stk_d/b_eq (DFR_W, STK_W,
#   BEQ_W).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl19.bend as RL19
import ../../bend2-libs/proof-kit/nat.bend as Nt

# The measures
# ------------

def fc(ds: List<&2, Tar.Dm>, +s: Nat) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{Tar.Dm{+cs, h, dev, ino}, t}:
      RL13.pf2(s, RL13.pf(cs, Nat.add((4n + 0n : Nat), fc(t, RL13.npl(cs, s)))))

def bnd(ds: List<&2, Tar.Dm>, +n: Nat) -> Nat:
  match ds:
    case Nil{}:
      n
    case Con{Tar.Dm{+cs, h, dev, ino}, t}:
      bnd(t, RL13.npl(cs, n))

# Order facts
# -----------

def LE_S(+n: Nat) -> {Nat.is_lt(n, 2n+n) == True{} : Bool}:
  Nt.lt.succ(n, 1n+n, Nt.lt.self(n))

def NPL_MN(l: List<&2, String>, +n: Nat, +n2: Nat, +h: {Nat.is_lt(n, 1n+n2) == True{} : Bool}) -> {Nat.is_lt(RL13.npl(l, n), 1n+RL13.npl(l, n2)) == True{} : Bool}:
  match l:
    case Nil{}:
      h
    case Con{c, t}:
      NPL_MN(t, 1n+n, 1n+n2, h)

def NPL_N(l: List<&2, String>, +n: Nat) -> {Nat.is_lt(n, 1n+RL13.npl(l, n)) == True{} : Bool}:
  match l:
    case Nil{}:
      Nt.le.refl(n)
    case Con{c, +t}:
      Nt.le.trans(n, 1n+n, RL13.npl(t, 1n+n), LE_S(n), NPL_N(t, 1n+n))

def NPL_DROP(c: Nat, P: List<&2, String>, +n: Nat) -> {Nat.is_lt(RL13.npl(Tar.ldrop(c, P), n), 1n+RL13.npl(P, n)) == True{} : Bool}:
  match c, P:
    case 0n, r:
      Nt.le.refl(RL13.npl(r, n))
    case 1n+q, Nil{}:
      Nt.le.refl(n)
    case 1n+(+q), Con{h, +t}:
      Nt.le.trans(RL13.npl(Tar.ldrop(q, t), n), RL13.npl(t, n), RL13.npl(t, 1n+n), NPL_DROP(q, t, n), NPL_MN(t, n, 1n+n, LE_S(n)))

def NPL_INI(cs: List<&2, String>, +n: Nat) -> {Nat.is_lt(RL13.npl(Tar.ini(cs), n), 1n+RL13.npl(cs, n)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Nt.le.refl(n)
    case Con{h, t}:
      match t:
        case Nil{}:
          LE_S(n)
        case Con{+h2, +t2}:
          NPL_INI(Con{h2, t2}, 1n+n)

def PF_MP(l: List<&2, String>, +p: Nat, +p2: Nat, +h: {Nat.is_lt(p, 1n+p2) == True{} : Bool}) -> {Nat.is_lt(RL13.pf(l, p), 1n+RL13.pf(l, p2)) == True{} : Bool}:
  match l:
    case Nil{}:
      h
    case Con{c, t}:
      PF_MP(t, p, p2, h)

def PF2_MP(k: Nat, +p: Nat, +p2: Nat, +h: {Nat.is_lt(p, 1n+p2) == True{} : Bool}) -> {Nat.is_lt(RL13.pf2(k, p), 1n+RL13.pf2(k, p2)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+q:
      PF2_MP(q, p, p2, h)

def PF2_N(k: Nat, +p: Nat) -> {Nat.is_lt(p, 1n+RL13.pf2(k, p)) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(p)
    case 1n+(+q):
      Nt.le.trans(p, RL13.pf2(q, p), Nat.add(2n, RL13.pf2(q, p)), PF2_N(q, p), Nt.le.addl(2n, RL13.pf2(q, p)))

def PF2_MK(k: Nat, k2: Nat, +p: Nat, +h: {Nat.is_lt(k, 1n+k2) == True{} : Bool}) -> {Nat.is_lt(RL13.pf2(k, p), 1n+RL13.pf2(k2, p)) == True{} : Bool}:
  match k, k2:
    case 0n, b:
      PF2_N(b, p)
    case 1n+a, 0n:
      Nt.lt0.no({Nat.is_lt(RL13.pf2(1n+a, p), 1n+RL13.pf2(0n, p)) == True{} : Bool}, a, h)
    case 1n+a, 1n+b:
      PF2_MK(a, b, p, h)

def PF_DROP(c: Nat, P: List<&2, String>, +p: Nat) -> {Nat.is_lt(RL13.pf(Tar.ldrop(c, P), p), 1n+RL13.pf(P, p)) == True{} : Bool}:
  match c, P:
    case 0n, r:
      Nt.le.refl(RL13.pf(r, p))
    case 1n+q, Nil{}:
      Nt.le.refl(p)
    case 1n+(+q), Con{h, +t}:
      Nt.le.trans(RL13.pf(Tar.ldrop(q, t), p), RL13.pf(t, p), Nat.add(2n, RL13.pf(t, p)), PF_DROP(q, t, p), Nt.le.addl(2n, RL13.pf(t, p)))

def PF_INI(cs: List<&2, String>, +p: Nat) -> {Nat.is_lt(RL13.pf(Tar.ini(cs), p), 1n+RL13.pf(cs, p)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Nt.le.refl(p)
    case Con{h, t}:
      match t:
        case Nil{}:
          Nt.le.addl(2n, p)
        case Con{+h2, +t2}:
          PF_INI(Con{h2, t2}, p)

def PF_ADD(l: List<&2, String>, +p: Nat, +X: Nat) -> {Nat.add(RL13.pf(l, p), X) == RL13.pf(l, Nat.add(p, X)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.add(RL13.pf(t, p), X), RL13.pf(t, Nat.add(p, X)), PF_ADD(t, p, X))

def PF2_ADD(k: Nat, +p: Nat, +X: Nat) -> {Nat.add(RL13.pf2(k, p), X) == RL13.pf2(k, Nat.add(p, X)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.add(RL13.pf2(q, p), X), RL13.pf2(q, Nat.add(p, X)), PF2_ADD(q, p, X))

# K + a <= K + b -> a <= b
def CANC(K: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(K, a), 1n+Nat.add(K, b)) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match K:
    case 0n:
      h
    case 1n+k:
      CANC(k, a, b, h)

# The stack's length
# ------------------

def SLEN_SPUSH(todo: List<&2, String>, +S: List<&2, Tar.Pd>, +n: Nat) -> {RL13.slen(RL13.spush(todo, S, n)) == RL13.npl(todo, RL13.slen(S)) : Nat}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, t}:
      SLEN_SPUSH(t, Tar.Pd{c, U32.from_nat(n)} <> S, 1n+n)

def SLEN_SDROP(k: Nat, S: List<&2, Tar.Pd>) -> {Nat.is_lt(RL13.slen(RL13.sdrop(k, S)), 1n+RL13.slen(S)) == True{} : Bool}:
  match k, S:
    case 0n, r:
      Nt.le.refl(RL13.slen(r))
    case 1n+q, Nil{}:
      {==}
    case 1n+(+q), Con{h, +t}:
      Nt.le.trans(RL13.slen(RL13.sdrop(q, t)), RL13.slen(t), 1n+RL13.slen(t), SLEN_SDROP(q, t), LE_S(RL13.slen(t)))

# the parents closed are at most the stack
def PK_LE(+stk: List<&2, Tar.Pd>, +P: List<&2, String>) -> {Nat.is_lt(RL19.pk(stk, P), 1n+RL13.slen(stk)) == True{} : Bool}:
  Nt.nlt.le(RL19.pk(stk, P), RL13.slen(stk), RL19.HK(stk, RL19.pc(stk, P)))

# Measures are monotone
# ---------------------

def BND_M(ds: List<&2, Tar.Dm>, +n: Nat, +n2: Nat, +h: {Nat.is_lt(n, 1n+n2) == True{} : Bool}) -> {Nat.is_lt(bnd(ds, n), 1n+bnd(ds, n2)) == True{} : Bool}:
  match ds:
    case Nil{}:
      h
    case Con{Tar.Dm{+cs, hh, dev, ino}, t}:
      BND_M(t, RL13.npl(cs, n), RL13.npl(cs, n2), NPL_MN(cs, n, n2, h))

def BND_N(ds: List<&2, Tar.Dm>, +n: Nat) -> {Nat.is_lt(n, 1n+bnd(ds, n)) == True{} : Bool}:
  match ds:
    case Nil{}:
      Nt.le.refl(n)
    case Con{Tar.Dm{+cs, hh, dev, ino}, +t}:
      Nt.le.trans(n, RL13.npl(cs, n), bnd(t, RL13.npl(cs, n)), NPL_N(cs, n), BND_N(t, RL13.npl(cs, n)))

def FC_M(ds: List<&2, Tar.Dm>, +s: Nat, +s2: Nat, +h: {Nat.is_lt(s, 1n+s2) == True{} : Bool}) -> {Nat.is_lt(fc(ds, s), 1n+fc(ds, s2)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Tar.Dm{+cs, hh, dev, ino}, +t}:
      +A = Nat.add((4n + 0n : Nat), fc(t, RL13.npl(cs, s)))
      +A2 = Nat.add((4n + 0n : Nat), fc(t, RL13.npl(cs, s2)))
      +hA = Nt.add.le.r((4n + 0n : Nat), fc(t, RL13.npl(cs, s)), fc(t, RL13.npl(cs, s2)), FC_M(t, RL13.npl(cs, s), RL13.npl(cs, s2), NPL_MN(cs, s, s2, h)))
      Nt.le.trans(RL13.pf2(s, RL13.pf(cs, A)), RL13.pf2(s2, RL13.pf(cs, A)), RL13.pf2(s2, RL13.pf(cs, A2)),
        PF2_MK(s, s2, RL13.pf(cs, A), h), PF2_MP(s2, RL13.pf(cs, A), RL13.pf(cs, A2), PF_MP(cs, A, A2, hA)))

# dset keeps cwd, root and the accounts
# -------------------------------------

def DFR_W(+ds: List<&2, Tar.Dm>, +fs: List<&2, M.Df>, w: Fs.World, +i: Nat, +n: Fs.Node,
    +h: {RL4.dfr(ds, fs, Fs.nodes(F6.dset(w, i, n)), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool})
    -> {RL4.dfr(ds, fs, Fs.nodes(F6.dset(w, i, n)), Fs.cwd(F6.dset(w, i, n)), M.is_root(F6.dset(w, i, n)), Fs.users(F6.dset(w, i, n)), Fs.groups(F6.dset(w, i, n))) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      h

def STK_W(+stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, w: Fs.World, +i: Nat, +n: Fs.Node, +d: Nat,
    +h: {RL4.stk_d(stk, fds, Fs.nodes(F6.dset(w, i, n)), Fs.cwd(w)) == Some{d} : Maybe<&2, Nat>})
    -> {RL4.stk_d(stk, fds, Fs.nodes(F6.dset(w, i, n)), Fs.cwd(F6.dset(w, i, n))) == Some{d} : Maybe<&2, Nat>}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      h

def BEQ_W(+R: Bool, w: Fs.World, +i: Nat, +n: Fs.Node, +h: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool})
    -> {RL4.b_eq(R, M.is_root(F6.dset(w, i, n))) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}:
      h
