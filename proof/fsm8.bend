# The view's walk: more fuel than a complete walk needs changes nothing
# (VWF), and a complete walk stays complete with more fuel (VFU).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr

def VW_NIL(e: Nat, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {M.vw(e, [], cd, w, pre, acc) == acc : M.Va}:
  match e:
    case 0n:
      {==}
    case 1n+p:
      {==}

def VF_NIL(e: Nat, +ns: List<&2, Fs.Node>) -> {M.vfull(e, [], ns) == True{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+p:
      {==}

# VWF: a walk complete within fuel levels gives the same with fuel + e
def VWF(+fuel: Nat, kids: List<&2, Fs.Kid>, +e: Nat, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va, +h: {M.vfull(fuel, kids, Fs.nodes(w)) == True{} : Bool})
    -> {M.vw(Nat.add(fuel, e), kids, cd, w, pre, acc) == M.vw(fuel, kids, cd, w, pre, acc) : M.Va}:
  match fuel, kids:
    case 0n, Nil{}:
      VW_NIL(e, cd, w, pre, acc)
    case 1n+g, Nil{}:
      {==}
    case 0n, Con{k, r}:
      Arr.C1.Bool.clash.ft({M.vw(e, Con{k, r}, cd, w, pre, acc) == acc : M.Va}, h)
    case 1n+g, Con{Fs.Kid{+name, +i}, +rest}:
      +ns = Fs.nodes(w)
      +p = String.append(pre, name)
      +n = M.nget(ns, i)
      +sk = M.subkids(n)
      +A = M.vemit(cd, n, i, p, w, acc)
      +h1 = F1.andl(M.vfull(g, sk, ns), M.vfull(1n+g, rest, ns), h)
      +h2 = F1.andr(M.vfull(g, sk, ns), M.vfull(1n+g, rest, ns), h)
      +B = M.vw(g, sk, cd, w, String.append(p, "/"), A)
      Equal.trans(M.Va, M.vw(1n+Nat.add(g, e), rest, cd, w, pre, M.vw(Nat.add(g, e), sk, cd, w, String.append(p, "/"), A)), M.vw(Nat.add(1n+g, e), rest, cd, w, pre, B), M.vw(1n+g, rest, cd, w, pre, B),
        Equal.cong(M.Va, M.Va, z => M.vw(1n+Nat.add(g, e), rest, cd, w, pre, z), M.vw(Nat.add(g, e), sk, cd, w, String.append(p, "/"), A), B, VWF(g, sk, e, cd, w, String.append(p, "/"), A, h1)),
        VWF(1n+g, rest, e, cd, w, pre, B, h2))

def AND_TT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, x => Bool.and(x, b), a, True{}, ha), hb)

# VFU: complete within fuel levels, complete within fuel + e
def VFU(+fuel: Nat, kids: List<&2, Fs.Kid>, +e: Nat, +ns: List<&2, Fs.Node>, +h: {M.vfull(fuel, kids, ns) == True{} : Bool}) -> {M.vfull(Nat.add(fuel, e), kids, ns) == True{} : Bool}:
  match fuel, kids:
    case 0n, Nil{}:
      VF_NIL(e, ns)
    case 1n+g, Nil{}:
      {==}
    case 0n, Con{k, r}:
      Arr.C1.Bool.clash.ft({M.vfull(e, Con{k, r}, ns) == True{} : Bool}, h)
    case 1n+g, Con{Fs.Kid{n, +i}, +rest}:
      +sk = M.subkids(M.nget(ns, i))
      AND_TT(M.vfull(Nat.add(g, e), sk, ns), M.vfull(Nat.add(1n+g, e), rest, ns),
        VFU(g, sk, e, ns, F1.andl(M.vfull(g, sk, ns), M.vfull(1n+g, rest, ns), h)),
        VFU(1n+g, rest, e, ns, F1.andr(M.vfull(g, sk, ns), M.vfull(1n+g, rest, ns), h)))
