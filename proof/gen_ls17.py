#!/usr/bin/env python3
# python3 proof/gen_ls17.py > proof/ls17.bend
# bridge-list, layer 17: the arithmetic of a member step (absolute offsets,
# the next head's alignment) and x's stack bound through a member's walk.


EA = """
# no wrap past the data: t + pad, t inside a window (t <= n <= wcap), pad < 512
def EA(+t: U32, +n: U32, +pad: U32, +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool})
    -> {U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}:
  +B = Lk.Bd(18n)
  +hnB = Nt.le.lt(U32.to_nat(n), U32.to_nat(Tar.wcap()), B, hN, RL43.WB18())
  +htB = Nt.le.lt(U32.to_nat(t), U32.to_nat(n), B, Nt.nlt.le(U32.to_nat(t), U32.to_nat(n), htn), hnB)
  +h512 = Nt.lt.le1(512n, B, RL43.BDG(512, 18n, {==}, {==}))
  +hpB = Nt.lt.le(512n, U32.to_nat(pad), B, hp, h512)
  +h4 = Nt.lt.add2(U32.to_nat(t), B, U32.to_nat(pad), B, htB, Nt.lt.le1(U32.to_nat(pad), B, hpB))
  +h5 = Nt.lt.sub(Nat.add(B, B), Nat.double(B), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Nat.double(B), Nat.add(B, B), Nt.dbl.add(B)), Lk.Bd.lt(19n, {==}))
  Arr.BP.U.add(t, pad, Nt.lt.le(Nat.add(B, B), Nat.add(U32.to_nat(t), U32.to_nat(pad)), Arr.C4.Nat.up(32n, 1n), h4, Nt.lt.le1(Nat.add(B, B), Arr.C4.Nat.up(32n, 1n), h5)))
"""

XV = """
# x's flags through a member's walk: x3 = pusha(todo, popn(p, xk(x, g, kv)), k)
def xo(+k: L4.Xk) -> Bool:
  match k:
    case L4.Xk{on, root, slash, at, kv, cu, cg, uw, gw, gk}:
      on

def xg(+k: L4.Xk) -> List<&2, Tar.Kv>:
  match k:
    case L4.Xk{on, root, slash, at, kv, cu, cg, uw, gw, gk}:
      gk

def ON4(+y: Tar.Xs) -> {Tar.xs_on(y) == xo(L4.xk(y)) : Bool}:
  match y:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def GK4(+y: Tar.Xs) -> {Tar.xs_gk(y) == xg(L4.xk(y)) : List<&2, Tar.Kv>}:
  match y:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XRK(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> {Tar.xs_root(RL51.xk(x, g, kv)) == Tar.xs_root(x) : Bool}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XDK(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> {Tar.xs_take_defer(RL51.xk(x, g, kv)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XOK(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> {Tar.xs_on(RL51.xk(x, g, kv)) == Tar.xs_on(x) : Bool}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XGK(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> {Tar.xs_gk(RL51.xk(x, g, kv)) == Tar.xs_gk(x) : List<&2, Tar.Kv>}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def x3(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>, +todo: List<&2, String>, +p: Nat, +k: U32) -> Tar.Xs:
  L3.pusha(todo, L3.popn(p, RL51.xk(x, g, kv)), k)

# root and the deferred list
def XQ3(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>, +todo: List<&2, String>, +p: Nat, +k: U32) -> {L13.xq(x3(x, g, kv, todo, p, k)) == L13.xq(x) : Bool}:
  +X = RL51.xk(x, g, kv)
  +er = Equal.trans(Bool, Tar.xs_root(x3(x, g, kv, todo, p, k)), Tar.xs_root(L3.popn(p, X)), Tar.xs_root(x), L4.XR_PUSHA(todo, L3.popn(p, X), k),
    Equal.trans(Bool, Tar.xs_root(L3.popn(p, X)), Tar.xs_root(X), Tar.xs_root(x), L4.XR_POPN(p, X), XRK(x, g, kv)))
  +ed = Equal.trans(List<&2, Tar.Dm>, Tar.xs_take_defer(x3(x, g, kv, todo, p, k)), Tar.xs_take_defer(X), Tar.xs_take_defer(x), L12.DF_PAR(todo, p, X, k), XDK(x, g, kv))
  Equal.trans(Bool, L13.xq(x3(x, g, kv, todo, p, k)), Bool.and(Bool.not(Tar.xs_root(x)), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x3(x, g, kv, todo, p, k)))), L13.xq(x),
    Equal.cong(Bool, Bool, b => Bool.and(Bool.not(b), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x3(x, g, kv, todo, p, k)))), Tar.xs_root(x3(x, g, kv, todo, p, k)), Tar.xs_root(x), er),
    Equal.cong(List<&2, Tar.Dm>, Bool, l => Bool.and(Bool.not(Tar.xs_root(x)), List.is_empty(&2, Tar.Dm, l)), Tar.xs_take_defer(x3(x, g, kv, todo, p, k)), Tar.xs_take_defer(x), ed))

# on and gk
def XON3(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>, +todo: List<&2, String>, +p: Nat, +k: U32) -> {L4.xk(x3(x, g, kv, todo, p, k)) == L4.xk(RL51.xk(x, g, kv)) : L4.Xk}:
  Equal.trans(L4.Xk, L4.xk(x3(x, g, kv, todo, p, k)), L4.xk(L3.popn(p, RL51.xk(x, g, kv))), L4.xk(RL51.xk(x, g, kv)), L4.XK_PUSHA(todo, L3.popn(p, RL51.xk(x, g, kv)), k), L4.XK_POPN(p, RL51.xk(x, g, kv)))

def XV3(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>, +todo: List<&2, String>, +p: Nat, +k: U32, +B: Nat,
    v: L13.xv(x, B), +hs: {Nat.is_lt(lstk(x3(x, g, kv, todo, p, k)), 1n+B) == True{} : Bool}) -> L13.xv(x3(x, g, kv, todo, p, k), B):
  match v:
    case (+hon, v1):
      match v1:
        case (+hg, hsx):
          +e = XON3(x, g, kv, todo, p, k)
          +eo = Equal.trans(Bool, Tar.xs_on(x3(x, g, kv, todo, p, k)), xo(L4.xk(x3(x, g, kv, todo, p, k))), True{}, ON4(x3(x, g, kv, todo, p, k)),
            Equal.trans(Bool, xo(L4.xk(x3(x, g, kv, todo, p, k))), xo(L4.xk(RL51.xk(x, g, kv))), True{}, Equal.cong(L4.Xk, Bool, z => xo(z), L4.xk(x3(x, g, kv, todo, p, k)), L4.xk(RL51.xk(x, g, kv)), e),
              Equal.trans(Bool, xo(L4.xk(RL51.xk(x, g, kv))), Tar.xs_on(RL51.xk(x, g, kv)), True{}, Equal.sym(Bool, Tar.xs_on(RL51.xk(x, g, kv)), xo(L4.xk(RL51.xk(x, g, kv))), ON4(RL51.xk(x, g, kv))),
                Equal.trans(Bool, Tar.xs_on(RL51.xk(x, g, kv)), Tar.xs_on(x), True{}, XOK(x, g, kv), hon))))
          +eg = Equal.trans(List<&2, Tar.Kv>, Tar.xs_gk(x3(x, g, kv, todo, p, k)), xg(L4.xk(x3(x, g, kv, todo, p, k))), [], GK4(x3(x, g, kv, todo, p, k)),
            Equal.trans(List<&2, Tar.Kv>, xg(L4.xk(x3(x, g, kv, todo, p, k))), xg(L4.xk(RL51.xk(x, g, kv))), [], Equal.cong(L4.Xk, List<&2, Tar.Kv>, z => xg(z), L4.xk(x3(x, g, kv, todo, p, k)), L4.xk(RL51.xk(x, g, kv)), e),
              Equal.trans(List<&2, Tar.Kv>, xg(L4.xk(RL51.xk(x, g, kv))), Tar.xs_gk(RL51.xk(x, g, kv)), [], Equal.sym(List<&2, Tar.Kv>, Tar.xs_gk(RL51.xk(x, g, kv)), xg(L4.xk(RL51.xk(x, g, kv))), GK4(RL51.xk(x, g, kv))),
                Equal.trans(List<&2, Tar.Kv>, Tar.xs_gk(RL51.xk(x, g, kv)), Tar.xs_gk(x), [], XGK(x, g, kv), hg))))
          (eo, (eg, hs))
"""

STK = """
# x's stack through a member's walk
# ---------------------------------
#   lstk(x) = |xs_stk x|. The walk leaves pusha(todo, popn(p, x'), k) with
#   x' = rl51 xk(x, g, kv) (same stack), names = pd_names(stk, []),
#   c = common(names, par), todo = ldrop(c, par), p = lnat(ldrop(c, names))
#   (mc_plan): STKW: its stack has exactly lnat(par) entries.
#   GB: ls9's walk units G = 2p + 2|todo| + 5 <= 2B + 2B + 5 when |stk| <= B
#   and lnat(par) <= B.

def lstk(+x: Tar.Xs) -> Nat:
  List.length(&2, Tar.Pd, Tar.xs_stk(x))

def POP1(+x: Tar.Xs, +q: Nat) -> {Nat.sub(lstk(Tar.xs_pop(x)), q) == Nat.sub(lstk(x), 1n+q) : Nat}:
  match x:
    case Tar.Xs{+on, stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      match stk:
        case Nil{}:
          {==}
        case Con{+pd, +t}:
          {==}

def POPL(p: Nat, +x: Tar.Xs) -> {lstk(L3.popn(p, x)) == Nat.sub(lstk(x), p) : Nat}:
  match p:
    case 0n:
      Equal.sym(Nat, Nat.sub(lstk(x), 0n), lstk(x), DM.sub0(lstk(x)))
    case 1n+(+q):
      Equal.trans(Nat, lstk(L3.popn(q, Tar.xs_pop(x))), Nat.sub(lstk(Tar.xs_pop(x)), q), Nat.sub(lstk(x), 1n+q), POPL(q, Tar.xs_pop(x)), POP1(x, q))

def PUSH1(+x: Tar.Xs, +c: String, +n: U32) -> {lstk(Tar.xs_push(x, c, n)) == 1n+lstk(x) : Nat}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def PUSHL(todo: List<&2, String>, +x: Tar.Xs, +n: U32) -> {lstk(L3.pusha(todo, x, n)) == Nat.add(List.length(&2, String, todo), lstk(x)) : Nat}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      Equal.trans(Nat, lstk(L3.pusha(t, Tar.xs_push(x, c, n), (n + 1 : U32))), Nat.add(List.length(&2, String, t), lstk(Tar.xs_push(x, c, n))), 1n+Nat.add(List.length(&2, String, t), lstk(x)),
        PUSHL(t, Tar.xs_push(x, c, n), (n + 1 : U32)),
        Equal.trans(Nat, Nat.add(List.length(&2, String, t), lstk(Tar.xs_push(x, c, n))), Nat.add(List.length(&2, String, t), 1n+lstk(x)), 1n+Nat.add(List.length(&2, String, t), lstk(x)),
          Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, String, t), z), lstk(Tar.xs_push(x, c, n)), 1n+lstk(x), PUSH1(x, c, n)),
          Arr.C4.Nat.add_succ(List.length(&2, String, t), lstk(x))))

def PDN(stk: List<&2, Tar.Pd>, +acc: List<&2, String>) -> {Tar.lnat(Tar.pd_names(stk, acc)) == Nat.add(List.length(&2, Tar.Pd, stk), Tar.lnat(acc)) : Nat}:
  match stk:
    case Nil{}:
      {==}
    case Con{pd, +t}:
      match pd:
        case Tar.Pd{+nm, +fd}:
          Equal.trans(Nat, Tar.lnat(Tar.pd_names(t, Con{nm, acc})), Nat.add(List.length(&2, Tar.Pd, t), 1n+Tar.lnat(acc)), 1n+Nat.add(List.length(&2, Tar.Pd, t), Tar.lnat(acc)),
            PDN(t, Con{nm, acc}), Arr.C4.Nat.add_succ(List.length(&2, Tar.Pd, t), Tar.lnat(acc)))

def LDL(c: Nat, +xs: List<&2, String>) -> {Tar.lnat(Tar.ldrop(c, xs)) == Nat.sub(Tar.lnat(xs), c) : Nat}:
  match c, xs:
    case 0n, r:
      Equal.sym(Nat, Nat.sub(Tar.lnat(r), 0n), Tar.lnat(r), DM.sub0(Tar.lnat(r)))
    case 1n+p, Nil{}:
      {==}
    case 1n+(+p), Con{+h, +t}:
      LDL(p, t)

def LNL(xs: List<&2, String>) -> {Tar.lnat(xs) == List.length(&2, String, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, Tar.lnat(t), List.length(&2, String, t), LNL(t))

def PKB(e: Bool, +k: Nat, +L: Nat, +h: {Nat.is_lt(k, 1n+L) == True{} : Bool}) -> {Nat.is_lt(Bool.pick(Nat, e, 1n+k, 0n), 2n+L) == True{} : Bool}:
  match e:
    case True{}:
      h
    case False{}:
      {==}

# the shared prefix is no longer than either list
def CMA(a: List<&2, String>, +b: List<&2, String>) -> {Nat.is_lt(Tar.common(a, b), 1n+Tar.lnat(a)) == True{} : Bool}:
  match a, b:
    case Nil{}, r:
      {==}
    case Con{+x, s}, Nil{}:
      {==}
    case Con{+x, +s}, Con{+y, +t}:
      PKB(String.eq(x, y), Tar.common(s, t), Tar.lnat(s), CMA(s, t))

def CMB(a: List<&2, String>, +b: List<&2, String>) -> {Nat.is_lt(Tar.common(a, b), 1n+Tar.lnat(b)) == True{} : Bool}:
  match a, b:
    case Nil{}, r:
      {==}
    case Con{+x, s}, Nil{}:
      {==}
    case Con{+x, +s}, Con{+y, +t}:
      PKB(String.eq(x, y), Tar.common(s, t), Tar.lnat(t), CMB(s, t))

# c + X - X == c
def SUBADDR(+c: Nat, +X: Nat) -> {Nat.sub(Nat.add(c, X), X) == c : Nat}:
  Equal.trans(Nat, Nat.sub(Nat.add(c, X), X), Nat.sub(Nat.add(X, c), X), c,
    Equal.cong(Nat, Nat, z => Nat.sub(z, X), Nat.add(c, X), Nat.add(X, c), Arr.C4.Nat.add_comm(c, X)), SUBADD(X, c))

# S - (S - c) == c when c <= S
def SSC(+S: Nat, +c: Nat, +h: {Nat.is_lt(c, 1n+S) == True{} : Bool}) -> {Nat.sub(S, Nat.sub(S, c)) == c : Nat}:
  +e = DM.add_sub(c, S, Nt.le.flip(c, S, h))
  Equal.trans(Nat, Nat.sub(S, Nat.sub(S, c)), Nat.sub(Nat.add(c, Nat.sub(S, c)), Nat.sub(S, c)), c,
    Equal.cong(Nat, Nat, z => Nat.sub(z, Nat.sub(S, c)), S, Nat.add(c, Nat.sub(S, c)), Equal.sym(Nat, Nat.add(c, Nat.sub(S, c)), S, e)),
    SUBADDR(c, Nat.sub(S, c)))

def XKS(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> {lstk(RL51.xk(x, g, kv)) == lstk(x) : Nat}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def nms(+x: Tar.Xs) -> List<&2, String>:
  Tar.pd_names(Tar.xs_stk(x), [])

def cm(+x: Tar.Xs, +par: List<&2, String>) -> Nat:
  Tar.common(nms(x), par)

# |names| == |stk|
def NML(+x: Tar.Xs) -> {Tar.lnat(nms(x)) == lstk(x) : Nat}:
  Equal.trans(Nat, Tar.lnat(nms(x)), Nat.add(lstk(x), 0n), lstk(x), PDN(Tar.xs_stk(x), []), Arr.C4.Nat.add_zero(lstk(x)))

# the walk's stack: lnat(par) entries
def STKW(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>, +par: List<&2, String>, +k: U32)
    -> {lstk(L3.pusha(Tar.ldrop(cm(x, par), par), L3.popn(Tar.lnat(Tar.ldrop(cm(x, par), nms(x))), RL51.xk(x, g, kv)), k)) == Tar.lnat(par) : Nat}:
  +c = cm(x, par)
  +S = lstk(x)
  +P = Tar.lnat(par)
  +hcS = Nt.le.rw(c, c, S, {==}, Equal.trans(Bool, Nat.is_lt(c, 1n+S), Nat.is_lt(c, 1n+Tar.lnat(nms(x))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(c, 1n+z), S, Tar.lnat(nms(x)), Equal.sym(Nat, Tar.lnat(nms(x)), S, NML(x))), CMA(nms(x), par)))
  +ep = Equal.trans(Nat, Tar.lnat(Tar.ldrop(c, nms(x))), Nat.sub(Tar.lnat(nms(x)), c), Nat.sub(S, c), LDL(c, nms(x)),
    Equal.cong(Nat, Nat, z => Nat.sub(z, c), Tar.lnat(nms(x)), S, NML(x)))
  +eT = Equal.trans(Nat, List.length(&2, String, Tar.ldrop(c, par)), Tar.lnat(Tar.ldrop(c, par)), Nat.sub(P, c),
    Equal.sym(Nat, Tar.lnat(Tar.ldrop(c, par)), List.length(&2, String, Tar.ldrop(c, par)), LNL(Tar.ldrop(c, par))), LDL(c, par))
  +eS = Equal.trans(Nat, lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv))), Nat.sub(lstk(RL51.xk(x, g, kv)), Tar.lnat(Tar.ldrop(c, nms(x)))), c,
    POPL(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)),
    Equal.trans(Nat, Nat.sub(lstk(RL51.xk(x, g, kv)), Tar.lnat(Tar.ldrop(c, nms(x)))), Nat.sub(S, Nat.sub(S, c)), c,
      Equal.trans(Nat, Nat.sub(lstk(RL51.xk(x, g, kv)), Tar.lnat(Tar.ldrop(c, nms(x)))), Nat.sub(S, Tar.lnat(Tar.ldrop(c, nms(x)))), Nat.sub(S, Nat.sub(S, c)),
        Equal.cong(Nat, Nat, z => Nat.sub(z, Tar.lnat(Tar.ldrop(c, nms(x)))), lstk(RL51.xk(x, g, kv)), S, XKS(x, g, kv)),
        Equal.cong(Nat, Nat, z => Nat.sub(S, z), Tar.lnat(Tar.ldrop(c, nms(x))), Nat.sub(S, c), ep)),
      SSC(S, c, hcS)))
  +eA = DM.add_sub(c, P, Nt.le.flip(c, P, CMB(nms(x), par)))
  Equal.trans(Nat, lstk(L3.pusha(Tar.ldrop(c, par), L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)), k)),
    Nat.add(List.length(&2, String, Tar.ldrop(c, par)), lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)))), P,
    PUSHL(Tar.ldrop(c, par), L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)), k),
    Equal.trans(Nat, Nat.add(List.length(&2, String, Tar.ldrop(c, par)), lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)))), Nat.add(Nat.sub(P, c), c), P,
      Equal.trans(Nat, Nat.add(List.length(&2, String, Tar.ldrop(c, par)), lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)))), Nat.add(Nat.sub(P, c), lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)))), Nat.add(Nat.sub(P, c), c),
        Equal.cong(Nat, Nat, z => Nat.add(z, lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv)))), List.length(&2, String, Tar.ldrop(c, par)), Nat.sub(P, c), eT),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(P, c), z), lstk(L3.popn(Tar.lnat(Tar.ldrop(c, nms(x))), RL51.xk(x, g, kv))), c, eS)),
      Equal.trans(Nat, Nat.add(Nat.sub(P, c), c), Nat.add(c, Nat.sub(P, c)), P, Arr.C4.Nat.add_comm(Nat.sub(P, c), c), eA)))

# the walk units: G <= 2B + 2B + 5
def GB(+x: Tar.Xs, +par: List<&2, String>, +B: Nat,
    +hs: {Nat.is_lt(lstk(x), 1n+B) == True{} : Bool}, +hp: {Nat.is_lt(Tar.lnat(par), 1n+B) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.double(Tar.lnat(Tar.ldrop(cm(x, par), nms(x)))), Nat.add(Nat.double(List.length(&2, String, Tar.ldrop(cm(x, par), par))), Nat.add(5n, 0n))),
          1n+Nat.add(Nat.double(B), Nat.add(Nat.double(B), Nat.add(5n, 0n)))) == True{} : Bool}:
  +c = cm(x, par)
  +hpB = Nt.le.rw(Tar.lnat(Tar.ldrop(c, nms(x))), Nat.sub(Tar.lnat(nms(x)), c), B, LDL(c, nms(x)),
    Nt.le.trans(Nat.sub(Tar.lnat(nms(x)), c), Tar.lnat(nms(x)), B, RL43.SUBLE(Tar.lnat(nms(x)), c), Nt.le.rw(Tar.lnat(nms(x)), lstk(x), B, NML(x), hs)))
  +htB = Nt.le.rw(List.length(&2, String, Tar.ldrop(c, par)), Tar.lnat(Tar.ldrop(c, par)), B, Equal.sym(Nat, Tar.lnat(Tar.ldrop(c, par)), List.length(&2, String, Tar.ldrop(c, par)), LNL(Tar.ldrop(c, par))),
    Nt.le.rw(Tar.lnat(Tar.ldrop(c, par)), Nat.sub(Tar.lnat(par), c), B, LDL(c, par), Nt.le.trans(Nat.sub(Tar.lnat(par), c), Tar.lnat(par), B, RL43.SUBLE(Tar.lnat(par), c), hp)))
  Nt.add.le(Nat.double(Tar.lnat(Tar.ldrop(c, nms(x)))), Nat.add(Nat.double(List.length(&2, String, Tar.ldrop(c, par))), Nat.add(5n, 0n)), Nat.double(B), Nat.add(Nat.double(B), Nat.add(5n, 0n)),
    Nt.DM(Tar.lnat(Tar.ldrop(c, nms(x))), B, hpB),
    Nt.add.le.l(Nat.double(List.length(&2, String, Tar.ldrop(c, par))), Nat.double(B), Nat.add(5n, 0n), Nt.DM(List.length(&2, String, Tar.ldrop(c, par)), B, htB)))
"""


def chain(T, terms, proofs):
    # terms a0..ak, proofs p_i : a_i == a_{i+1}
    if len(proofs) == 1:
        return proofs[0]
    return f"Equal.trans({T}, {terms[0]}, {terms[1]}, {terms[-1]}, {proofs[0]}, {chain(T, terms[1:], proofs[1:])})"


def cong(A, B, f, a, b, p):
    return f"Equal.cong({A}, {B}, {f}, {a}, {b}, {p})"


def sym(T, a, b, p):
    return f"Equal.sym({T}, {a}, {b}, {p})"


def add(a, b):
    return f"Nat.add({a}, {b})"


def sub(a, b):
    return f"Nat.sub({a}, {b})"


LU = "List<&2, U32>"


def ln(x):
    return f"List.length(&2, U32, {x})"


AS = "Arr.C4.Nat.add_assoc"
L = []
P = L.append
P("""# GENERATED by proof/gen_ls17.py (python3 proof/gen_ls17.py > proof/ls17.bend)
# tar t (run_list), part 17: the arithmetic of a member step.
#   WJL: rl45 WJ's window and the stream left: base + t + |S| == |inp|.
#   SUBADD / CANL / CANR: Nat cancellation.
#   ALN: from WJ at off + 512 for d ++ rest (the head read's end) and WJ at
#     t2 for rest (the data loop's end), base, base2, off multiples of 4:
#     t2 + padding(size) is a multiple of 4 (|d| == size; size + padding
#     is, ustar LAWS padded).
import Base
import ../core.bend as Tar
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./ls14.bend as L14
import ./ls3.bend as L3
import ./ls4.bend as L4
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./rl51.bend as RL51
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/divmod.bend as DM
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/u64/u64.bend as U64

def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      k

# a + x - a == x
def SUBADD(a: Nat, +x: Nat) -> {Nat.sub(Nat.add(a, x), a) == x : Nat}:
  match a:
    case 0n:
      DM.sub0(x)
    case 1n+k:
      SUBADD(k, x)

# c + a == c + b gives a == b
def CANL(c: Nat, +a: Nat, +b: Nat, e: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n:
      e
    case 1n+k:
      CANL(k, a, b, Equal.cong(Nat, Nat, z => pr(z), 1n+Nat.add(k, a), 1n+Nat.add(k, b), e))

# a + c == b + c gives a == b
def CANR(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  CANL(c, a, b, Equal.trans(Nat, Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Arr.C4.Nat.add_comm(c, a),
    Equal.trans(Nat, Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), e, Arr.C4.Nat.add_comm(b, c))))
""")

# WJL
N = "U32.to_nat(n)"
Tn = "U32.to_nat(t)"
Bs = "U64.to_nat(base)"
I = ln("inp")
RW = "RL37.rw(T, t, n)"
BIN = "RL43.bin(inp, base, n)"
A = sub(N, Tn)
BN = add(Bs, N)
R = sub(I, BN)
eS = chain("Nat", [ln("S"), ln(f"List.append(&2, U32, {RW}, {BIN})"), add(ln(RW), ln(BIN)), add(A, ln(BIN)), add(A, R)], [
    cong(LU, "Nat", "z => List.length(&2, U32, z)", "S", f"List.append(&2, U32, {RW}, {BIN})", sym(LU, f"List.append(&2, U32, {RW}, {BIN})", "S", "hJ")),
    f"RL38.LEN_APP({RW}, {BIN})",
    cong("Nat", "Nat", f"z => Nat.add(z, {ln(BIN)})", ln(RW), A, f"RL38.LAL(T, {A}, {Tn})"),
    cong("Nat", "Nat", f"z => Nat.add({A}, z)", ln(BIN), R, f"RL45.DROPLEN(inp, {BN})")])
main = chain("Nat", [add(add(Bs, Tn), ln("S")), add(add(Bs, Tn), add(A, R)), add(Bs, add(Tn, add(A, R))), add(Bs, add(add(Tn, A), R)),
                     add(Bs, add(N, R)), add(BN, R), I], [
    cong("Nat", "Nat", f"z => Nat.add({add(Bs, Tn)}, z)", ln("S"), add(A, R), "eS"),
    f"{AS}({Bs}, {Tn}, {add(A, R)})",
    cong("Nat", "Nat", f"z => Nat.add({Bs}, z)", add(Tn, add(A, R)), add(add(Tn, A), R), sym("Nat", add(add(Tn, A), R), add(Tn, add(A, R)), f"{AS}({Tn}, {A}, {R})")),
    cong("Nat", "Nat", f"z => Nat.add({Bs}, Nat.add(z, {R}))", add(Tn, A), N, f"DM.add_sub({Tn}, {N}, htn)"),
    sym("Nat", add(BN, R), add(Bs, add(N, R)), f"{AS}({Bs}, {N}, {R})"),
    f"DM.add_sub({BN}, {I}, Nt.le.flip({BN}, {I}, hB))"])
P(f"""
# the window's stream left ends the input: base + t + |S| == |inp|
def WJL(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: {LU}, +S: {LU}, w: RL45.WJ(T, t, n, base, eof, inp, S))
    -> {{{add(add(Bs, Tn), ln('S'))} == {I} : Nat}}:
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      +eS = {eS}
                      {main}
""")

# ALN
# inputs: e1: (B2 + S0) + |d ++ rest| == I ; e2: (B3 + T2) + |rest| == I
B2 = "RL41.dd(q2)"
B3 = "RL41.dd(q3)"
S0 = "RL41.dd(qs)"
T2 = "X"
D = "Dn"
RS = "Rn"
P2 = "Pn"
E = add(add(B2, S0), D)
# from e1, e2: add(B3,T2) == E
eE = f"""CANR({add(B3, T2)}, {E}, {RS}, {chain('Nat', [add(add(B3, T2), RS), "I", add(add(B2, S0), add(D, RS)), add(E, RS)], [
    "e2", sym("Nat", add(add(B2, S0), add(D, RS)), "I", "e1"), sym("Nat", add(E, RS), add(add(B2, S0), add(D, RS)), f"{AS}({add(B2, S0)}, {D}, {RS})")])})"""
K = add(add("q2", "qs"), "qp")
# add(B3, add(T2, P2)) == dd(K)
eK = chain("Nat", [add(B3, add(T2, P2)), add(add(B3, T2), P2), add(E, P2), add(add(B2, S0), add(D, P2)), add(add(B2, S0), "RL41.dd(qp)"),
                   add(f"RL41.dd({add('q2', 'qs')})", "RL41.dd(qp)"), f"RL41.dd({K})"], [
    sym("Nat", add(add(B3, T2), P2), add(B3, add(T2, P2)), f"{AS}({B3}, {T2}, {P2})"),
    cong("Nat", "Nat", f"z => Nat.add(z, {P2})", add(B3, T2), E, "eE"),
    f"{AS}({add(B2, S0)}, {D}, {P2})",
    cong("Nat", "Nat", f"z => Nat.add({add(B2, S0)}, z)", add(D, P2), "RL41.dd(qp)", "ep"),
    cong("Nat", "Nat", f"z => Nat.add(z, RL41.dd(qp))", add(B2, S0), f"RL41.dd({add('q2', 'qs')})", sym("Nat", f"RL41.dd({add('q2', 'qs')})", add(B2, S0), "Nt.DDA(q2, qs)")),
    sym("Nat", f"RL41.dd({K})", add(f"RL41.dd({add('q2', 'qs')})", "RL41.dd(qp)"), f"Nt.DDA({add('q2', 'qs')}, qp)")])
fin = chain("Nat", [add(T2, P2), sub(add(B3, add(T2, P2)), B3), sub(f"RL41.dd({K})", B3), f"RL41.dd({sub(K, 'q3')})"], [
    sym("Nat", sub(add(B3, add(T2, P2)), B3), add(T2, P2), f"SUBADD({B3}, {add(T2, P2)})"),
    cong("Nat", "Nat", f"z => Nat.sub(z, {B3})", add(B3, add(T2, P2)), f"RL41.dd({K})", "eK"),
    f"L14.DDSUB({K}, q3)"])
P(f"""
# the Nat core of the alignment: B3 + X == B2 + S0 + D (from the two
# offsets), D + P == dd(qp) give X + P == dd(q2 + qs + qp - q3)
def ALNN(+q2: Nat, +qs: Nat, +q3: Nat, +qp: Nat, +X: Nat, +Dn: Nat, +Rn: Nat, +Pn: Nat, +I: Nat,
    +e1: {{{add(add(B2, S0), add(D, RS))} == I : Nat}}, +e2: {{{add(add(B3, T2), RS)} == I : Nat}},
    +ep: {{{add(D, P2)} == RL41.dd(qp) : Nat}}) -> {{{add(T2, P2)} == RL41.dd({sub(K, 'q3')}) : Nat}}:
  +eE = {eE}
  +eK = {eK}
  {fin}
""")
P(STK)
P(EA)
P(XV)
print("".join(L))
