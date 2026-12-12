# bridge-real, layer 100 (bridge-real 27): the costs of the hard link (kind
# 49) and regular (kind 48) members' steps, and the fuel bound of a link.
#   L49(link) = 2 + pf(ini(comps link), 2 + pt(tpush(ini(comps link), [],
#     0), 4)): rl14's fuel after the member's parents for a link whose
#     target is missing (FX_LINKM; the target present takes 4 less).
#   Fk49(U, path, link) = 2 + (2 + pf2(U, pf(ini(comps path), L49 link))),
#   Fk48(U, path) = 2 + (2 + pf2(U, pf(ini(comps path), 4))): the fs
#     layer's bounds (the root branch's two owner lookups, rl81 OUF, in front).
#   cr(Pc, Fk, G, size) = cz(Pc, Fk, G) + (2 + k5(kd size)): a regular
#     member's cost (rl57 FRONT, the fs layer, rl58 DATA).
#   PTPF: pt(tpush(l, acc, n), p) == pf(l, pt(acc, p)) (the target's
#     held descriptors' close fuel does not depend on their numbers).
#   FKL(stk, P, l, NP, U, q <= 4, slen stk <= U): the fuel rl24 MEM_LINK*
#     spends from the member's plan is at most pf2(U, pf(P, L49)).
import Base
import ../core.bend as Tar
import ./rl13.bend as RL13
import ./rl14.bend as RL14
import ./rl19.bend as RL19
import ./rl31.bend as RL31
import ./rl46.bend as RL46
import ./rl58.bend as RL58
import ./rl70.bend as RL70
import ./rl77.bend as RL77
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

def L49(+link: String) -> Nat:
  (2n + RL13.pf(Tar.ini(Tar.comps(link)), (2n + RL14.pt(RL14.tpush(Tar.ini(Tar.comps(link)), [], 0n), (4n + 0n : Nat)) : Nat)) : Nat)

def Fk49(+U: Nat, +path: String, +link: String) -> Nat:
  Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), L49(link)))))

def Fk48(+U: Nat, +path: String) -> Nat:
  Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (4n + 0n : Nat)))))

def cr(+Pc: Nat, +Fk: Nat, +G: Nat, +size: U64.U64) -> Nat:
  Nat.add(RL77.cz(Pc, Fk, G), (2n + RL46.k5(RL58.kd(size)) : Nat))

def PTPF(l: List<&2, String>, +acc: List<&2, U32>, +n: Nat, +p: Nat) -> {RL14.pt(RL14.tpush(l, acc, n), p) == RL13.pf(l, RL14.pt(acc, p)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.trans(Nat, RL14.pt(RL14.tpush(t, U32.from_nat(n) <> acc, 1n+n), p), RL13.pf(t, Nat.add(2n, RL14.pt(acc, p))), Nat.add(2n, RL13.pf(t, RL14.pt(acc, p))),
        PTPF(t, U32.from_nat(n) <> acc, 1n+n, p), RL70.PFS(t, RL14.pt(acc, p)))

# the link's inner fuel at NP and q <= 4 against L49's
def LIN(+l: List<&2, String>, +NP: Nat, +q: Nat, +hq: {Nat.is_lt(q, 1n+(4n + 0n : Nat)) == True{} : Bool})
    -> {Nat.is_lt(RL14.pt(RL14.tpush(l, [], NP), q), 1n+RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat))) == True{} : Bool}:
  Nt.le.rw(RL14.pt(RL14.tpush(l, [], NP), q), RL13.pf(l, q), RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat)), PTPF(l, [], NP, q),
    Nt.le.rwb(RL13.pf(l, q), RL13.pf(l, (4n + 0n : Nat)), RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat)),
      Equal.sym(Nat, RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat)), RL13.pf(l, (4n + 0n : Nat)), PTPF(l, [], 0n, (4n + 0n : Nat))),
      RL31.PF_MP(l, q, (4n + 0n : Nat), hq)))

def FKL(+stk: List<&2, Tar.Pd>, +P: List<&2, String>, +l: List<&2, String>, +NP: Nat, +U: Nat, +q: Nat,
    +hq: {Nat.is_lt(q, 1n+(4n + 0n : Nat)) == True{} : Bool}, +hs: {Nat.is_lt(RL13.slen(stk), 1n+U) == True{} : Bool})
    -> {Nat.is_lt(RL13.pf2(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), (2n + RL13.pf(l, (2n + RL14.pt(RL14.tpush(l, [], NP), q) : Nat)) : Nat))),
         1n+RL13.pf2(U, RL13.pf(P, (2n + RL13.pf(l, (2n + RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat)) : Nat)) : Nat)))) == True{} : Bool}:
  +cN = (2n + RL13.pf(l, (2n + RL14.pt(RL14.tpush(l, [], NP), q) : Nat)) : Nat)
  +c0 = (2n + RL13.pf(l, (2n + RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat)) : Nat)) : Nat)
  +hc = RL31.PF_MP(l, (2n + RL14.pt(RL14.tpush(l, [], NP), q) : Nat), (2n + RL14.pt(RL14.tpush(l, [], 0n), (4n + 0n : Nat)) : Nat), LIN(l, NP, q, hq))
  Nt.le.trans(RL13.pf2(RL19.pk(stk, P), RL13.pf(RL19.ptodo(stk, P), cN)), RL13.pf2(U, RL13.pf(P, cN)), RL13.pf2(U, RL13.pf(P, c0)),
    RL70.FB(stk, P, U, cN, hs), RL31.PF2_MP(U, RL13.pf(P, cN), RL13.pf(P, c0), RL31.PF_MP(P, cN, c0, hc)))
