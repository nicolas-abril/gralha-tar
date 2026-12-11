# L1 (session 3a), part 2a: the walk's visits as inode lists (dfs; EC_DFS
# relates the event counts), Nat sums, sorting keeps counts (KC_KSORT,
# DK_KSORT), the level recurrence (LEVEL: the walk one level deeper meets
# the first level's kids plus the kids of every node met so far), fuel
# facts (DFS_VWF, MONO_ADD) and no cycle through a directory whose walk
# ends (CYC: it never meets itself).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm8.bend as F8
import ./fsl1.bend as L1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Nat sums
# --------

def ADD0(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, ADD0(p))

def ADDS(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), ADDS(p, b))

def ADD1(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, ADDS(a, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a, ADD0(a)))

def ASSOC(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), ASSOC(p, b, c))

def SWAP(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, Nat.add(b, c)), 1n+Nat.add(b, Nat.add(p, c)), Nat.add(b, 1n+Nat.add(p, c)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.add(b, c)), Nat.add(b, Nat.add(p, c)), SWAP(p, b, c)),
        Equal.sym(Nat, Nat.add(b, 1n+Nat.add(p, c)), 1n+Nat.add(b, Nat.add(p, c)), ADDS(b, Nat.add(p, c))))

# rewrite both sides of x <= Y
def LE_RW(+x: Nat, +x2: Nat, +Y: Nat, +Y2: Nat, +ex: {x == x2 : Nat}, +eY: {Y == Y2 : Nat}, +h: {Nat.is_lt(x2, 1n+Y2) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Y) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, 1n+Y), Nat.is_lt(x2, 1n+Y2), True{},
    Equal.trans(Bool, Nat.is_lt(x, 1n+Y), Nat.is_lt(x2, 1n+Y), Nat.is_lt(x2, 1n+Y2),
      Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Y), x, x2, ex),
      Equal.cong(Nat, Bool, z => Nat.is_lt(x2, 1n+z), Y, Y2, eY)), h)

# Visits
# ------

def sk(+ns: List<&2, Fs.Node>, +i: Nat) -> List<&2, Fs.Kid>:
  M.subkids(M.nget(ns, i))

# the inodes the walk below kids meets (vw's order)
def dfs(+f: Nat, kids: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> List<&2, Nat>:
  match f, kids:
    case f, Nil{}:
      []
    case 0n, Con{k, r}:
      []
    case 1n+g, Con{Fs.Kid{name, +i}, +rest}:
      i <> List.append(&2, Nat, dfs(g, sk(ns, i), ns), dfs(1n+g, rest, ns))

def ind(+x: Nat, +y: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(x, y), 1n, 0n)

def nc(xs: List<&2, Nat>, +y: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+x, t}:
      Nat.add(ind(x, y), nc(t, y))

def NC_APP(a: List<&2, Nat>, +b: List<&2, Nat>, +y: Nat) -> {nc(List.append(&2, Nat, a, b), y) == Nat.add(nc(a, y), nc(b, y)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Nat, Nat.add(ind(x, y), nc(List.append(&2, Nat, t, b), y)), Nat.add(ind(x, y), Nat.add(nc(t, y), nc(b, y))), Nat.add(Nat.add(ind(x, y), nc(t, y)), nc(b, y)),
        Equal.cong(Nat, Nat, z => Nat.add(ind(x, y), z), nc(List.append(&2, Nat, t, b), y), Nat.add(nc(t, y), nc(b, y)), NC_APP(t, b, y)),
        Equal.sym(Nat, Nat.add(Nat.add(ind(x, y), nc(t, y)), nc(b, y)), Nat.add(ind(x, y), Nat.add(nc(t, y), nc(b, y))), ASSOC(ind(x, y), nc(t, y), nc(b, y))))

def EC_APP(a: List<&2, L1.Ev>, +b: List<&2, L1.Ev>, +y: Nat) -> {L1.ec(List.append(&2, L1.Ev, a, b), y) == Nat.add(L1.ec(a, y), L1.ec(b, y)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{L1.Ev{+x, +p}, +t}:
      Equal.trans(Nat, Nat.add(ind(x, y), L1.ec(List.append(&2, L1.Ev, t, b), y)), Nat.add(ind(x, y), Nat.add(L1.ec(t, y), L1.ec(b, y))), Nat.add(Nat.add(ind(x, y), L1.ec(t, y)), L1.ec(b, y)),
        Equal.cong(Nat, Nat, z => Nat.add(ind(x, y), z), L1.ec(List.append(&2, L1.Ev, t, b), y), Nat.add(L1.ec(t, y), L1.ec(b, y)), EC_APP(t, b, y)),
        Equal.sym(Nat, Nat.add(Nat.add(ind(x, y), L1.ec(t, y)), L1.ec(b, y)), Nat.add(ind(x, y), Nat.add(L1.ec(t, y), L1.ec(b, y))), ASSOC(ind(x, y), L1.ec(t, y), L1.ec(b, y))))

def DFS0(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> {dfs(0n, ks, ns) == [] : List<&2, Nat>}:
  match ks:
    case Nil{}:
      {==}
    case Con{k, r}:
      {==}

def DFS_NIL(f: Nat, +ns: List<&2, Fs.Node>) -> {dfs(f, [], ns) == [] : List<&2, Nat>}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      {==}

# EC_DFS: the walk's events name y as often as its visits
def EC_DFS(+f: Nat, kids: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +y: Nat) -> {L1.ec(L1.evs(f, kids, w, pre), y) == nc(dfs(f, kids, Fs.nodes(w)), y) : Nat}:
  match f, kids:
    case 0n, Nil{}:
      {==}
    case 1n+g, Nil{}:
      {==}
    case 0n, Con{k, r}:
      {==}
    case 1n+g, Con{Fs.Kid{+name, +i}, +rest}:
      +ns = Fs.nodes(w)
      +p = String.append(pre, name)
      +E1 = L1.evs(g, sk(ns, i), w, String.append(p, "/"))
      +E2 = L1.evs(1n+g, rest, w, pre)
      +D1 = dfs(g, sk(ns, i), ns)
      +D2 = dfs(1n+g, rest, ns)
      Equal.cong(Nat, Nat, z => Nat.add(ind(i, y), z), L1.ec(List.append(&2, L1.Ev, E1, E2), y), nc(List.append(&2, Nat, D1, D2), y),
        Equal.trans(Nat, L1.ec(List.append(&2, L1.Ev, E1, E2), y), Nat.add(L1.ec(E1, y), L1.ec(E2, y)), nc(List.append(&2, Nat, D1, D2), y), EC_APP(E1, E2, y),
          Equal.trans(Nat, Nat.add(L1.ec(E1, y), L1.ec(E2, y)), Nat.add(nc(D1, y), nc(D2, y)), nc(List.append(&2, Nat, D1, D2), y),
            Equal.trans(Nat, Nat.add(L1.ec(E1, y), L1.ec(E2, y)), Nat.add(nc(D1, y), L1.ec(E2, y)), Nat.add(nc(D1, y), nc(D2, y)),
              Equal.cong(Nat, Nat, z => Nat.add(z, L1.ec(E2, y)), L1.ec(E1, y), nc(D1, y), EC_DFS(g, sk(ns, i), w, String.append(p, "/"), y)),
              Equal.cong(Nat, Nat, z => Nat.add(nc(D1, y), z), L1.ec(E2, y), nc(D2, y), EC_DFS(1n+g, rest, w, pre, y))),
            Equal.sym(Nat, nc(List.append(&2, Nat, D1, D2), y), Nat.add(nc(D1, y), nc(D2, y)), NC_APP(D1, D2, y)))))

# one kid's visits below: itself and its walk
def wk(+g: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +y: Nat) -> Nat:
  Nat.add(ind(j, y), nc(dfs(g, sk(ns, j), ns), y))

def NC_CONS(+g: Nat, +n: String, +j: Nat, +r: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat) -> {nc(dfs(1n+g, Fs.Kid{n, j} <> r, ns), y) == Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, r, ns), y)) : Nat}:
  +D1 = dfs(g, sk(ns, j), ns)
  +D2 = dfs(1n+g, r, ns)
  Equal.trans(Nat, Nat.add(ind(j, y), nc(List.append(&2, Nat, D1, D2), y)), Nat.add(ind(j, y), Nat.add(nc(D1, y), nc(D2, y))), Nat.add(Nat.add(ind(j, y), nc(D1, y)), nc(D2, y)),
    Equal.cong(Nat, Nat, z => Nat.add(ind(j, y), z), nc(List.append(&2, Nat, D1, D2), y), Nat.add(nc(D1, y), nc(D2, y)), NC_APP(D1, D2, y)),
    Equal.sym(Nat, Nat.add(Nat.add(ind(j, y), nc(D1, y)), nc(D2, y)), Nat.add(ind(j, y), Nat.add(nc(D1, y), nc(D2, y))), ASSOC(ind(j, y), nc(D1, y), nc(D2, y))))

# Sorting keeps counts
# --------------------

def KCK.b(b: Bool, +k: Fs.Kid, +h: Fs.Kid, +t: List<&2, Fs.Kid>, +kj: Nat, +hj: Nat, +y: Nat,
    +ih: {M.kcount(M.kins(k, t), y) == Nat.add(ind(kj, y), M.kcount(t, y)) : Nat},
    +ehd: {M.kcount(h <> M.kins(k, t), y) == Nat.add(ind(hj, y), M.kcount(M.kins(k, t), y)) : Nat},
    +eall: {M.kcount(k <> (h <> t), y) == Nat.add(ind(kj, y), Nat.add(ind(hj, y), M.kcount(t, y))) : Nat})
    -> {M.kcount(Bool.pick(List<&2, Fs.Kid>, b, k <> (h <> t), h <> M.kins(k, t)), y) == Nat.add(ind(kj, y), Nat.add(ind(hj, y), M.kcount(t, y))) : Nat}:
  match b:
    case True{}:
      eall
    case False{}:
      Equal.trans(Nat, M.kcount(h <> M.kins(k, t), y), Nat.add(ind(hj, y), Nat.add(ind(kj, y), M.kcount(t, y))), Nat.add(ind(kj, y), Nat.add(ind(hj, y), M.kcount(t, y))),
        Equal.trans(Nat, M.kcount(h <> M.kins(k, t), y), Nat.add(ind(hj, y), M.kcount(M.kins(k, t), y)), Nat.add(ind(hj, y), Nat.add(ind(kj, y), M.kcount(t, y))), ehd,
          Equal.cong(Nat, Nat, z => Nat.add(ind(hj, y), z), M.kcount(M.kins(k, t), y), Nat.add(ind(kj, y), M.kcount(t, y)), ih)),
        SWAP(ind(hj, y), ind(kj, y), M.kcount(t, y)))

def KC_KINS(+n: String, +j: Nat, xs: List<&2, Fs.Kid>, +y: Nat) -> {M.kcount(M.kins(Fs.Kid{n, j}, xs), y) == Nat.add(ind(j, y), M.kcount(xs, y)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+hn, +hj}, +t}:
      +k = {Fs.Kid{n, j} : Fs.Kid}
      +h = {Fs.Kid{hn, hj} : Fs.Kid}
      KCK.b(M.sle(n, hn), k, h, t, j, hj, y, KC_KINS(n, j, t, y), {==}, {==})

def KC_KSORT(xs: List<&2, Fs.Kid>, +y: Nat) -> {M.kcount(M.ksort(xs), y) == M.kcount(xs, y) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +j}, +t}:
      Equal.trans(Nat, M.kcount(M.kins(Fs.Kid{n, j}, M.ksort(t)), y), Nat.add(ind(j, y), M.kcount(M.ksort(t), y)), Nat.add(ind(j, y), M.kcount(t, y)),
        KC_KINS(n, j, M.ksort(t), y),
        Equal.cong(Nat, Nat, z => Nat.add(ind(j, y), z), M.kcount(M.ksort(t), y), M.kcount(t, y), KC_KSORT(t, y)))

def DKK.b(b: Bool, +g: Nat, +n: String, +j: Nat, +hn: String, +hj: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat,
    +ih: {nc(dfs(1n+g, M.kins(Fs.Kid{n, j}, t), ns), y) == Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y)) : Nat})
    -> {nc(dfs(1n+g, Bool.pick(List<&2, Fs.Kid>, b, Fs.Kid{n, j} <> (Fs.Kid{hn, hj} <> t), Fs.Kid{hn, hj} <> M.kins(Fs.Kid{n, j}, t)), ns), y) == Nat.add(wk(g, j, ns, y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y))) : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, nc(dfs(1n+g, Fs.Kid{n, j} <> (Fs.Kid{hn, hj} <> t), ns), y), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, Fs.Kid{hn, hj} <> t, ns), y)), Nat.add(wk(g, j, ns, y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y))),
        NC_CONS(g, n, j, Fs.Kid{hn, hj} <> t, ns, y),
        Equal.cong(Nat, Nat, z => Nat.add(wk(g, j, ns, y), z), nc(dfs(1n+g, Fs.Kid{hn, hj} <> t, ns), y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y)), NC_CONS(g, hn, hj, t, ns, y)))
    case False{}:
      +K = M.kins(Fs.Kid{n, j}, t)
      Equal.trans(Nat, nc(dfs(1n+g, Fs.Kid{hn, hj} <> K, ns), y), Nat.add(wk(g, hj, ns, y), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y))), Nat.add(wk(g, j, ns, y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y))),
        Equal.trans(Nat, nc(dfs(1n+g, Fs.Kid{hn, hj} <> K, ns), y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, K, ns), y)), Nat.add(wk(g, hj, ns, y), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y))),
          NC_CONS(g, hn, hj, K, ns, y),
          Equal.cong(Nat, Nat, z => Nat.add(wk(g, hj, ns, y), z), nc(dfs(1n+g, K, ns), y), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y)), ih)),
        SWAP(wk(g, hj, ns, y), wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y)))

def DK_KINS(+g: Nat, +n: String, +j: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat) -> {nc(dfs(1n+g, M.kins(Fs.Kid{n, j}, xs), ns), y) == Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, xs, ns), y)) : Nat}:
  match xs:
    case Nil{}:
      NC_CONS(g, n, j, [], ns, y)
    case Con{Fs.Kid{+hn, +hj}, +t}:
      Equal.trans(Nat, nc(dfs(1n+g, M.kins(Fs.Kid{n, j}, Fs.Kid{hn, hj} <> t), ns), y), Nat.add(wk(g, j, ns, y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y))), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, Fs.Kid{hn, hj} <> t, ns), y)),
        DKK.b(M.sle(n, hn), g, n, j, hn, hj, t, ns, y, DK_KINS(g, n, j, t, ns, y)),
        Equal.cong(Nat, Nat, z => Nat.add(wk(g, j, ns, y), z), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y)), nc(dfs(1n+g, Fs.Kid{hn, hj} <> t, ns), y), Equal.sym(Nat, nc(dfs(1n+g, Fs.Kid{hn, hj} <> t, ns), y), Nat.add(wk(g, hj, ns, y), nc(dfs(1n+g, t, ns), y)), NC_CONS(g, hn, hj, t, ns, y))))

# DK_KSORT: the walk over sorted kids meets each inode as often
def DK_KSORT(+g: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat) -> {nc(dfs(1n+g, M.ksort(xs), ns), y) == nc(dfs(1n+g, xs, ns), y) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +j}, +t}:
      Equal.trans(Nat, nc(dfs(1n+g, M.kins(Fs.Kid{n, j}, M.ksort(t)), ns), y), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, M.ksort(t), ns), y)), nc(dfs(1n+g, Fs.Kid{n, j} <> t, ns), y),
        DK_KINS(g, n, j, M.ksort(t), ns, y),
        Equal.trans(Nat, Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, M.ksort(t), ns), y)), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y)), nc(dfs(1n+g, Fs.Kid{n, j} <> t, ns), y),
          Equal.cong(Nat, Nat, z => Nat.add(wk(g, j, ns, y), z), nc(dfs(1n+g, M.ksort(t), ns), y), nc(dfs(1n+g, t, ns), y), DK_KSORT(g, t, ns, y)),
          Equal.sym(Nat, nc(dfs(1n+g, Fs.Kid{n, j} <> t, ns), y), Nat.add(wk(g, j, ns, y), nc(dfs(1n+g, t, ns), y)), NC_CONS(g, n, j, t, ns, y))))

# The level recurrence
# --------------------

# the kids (in all directories met) of the inodes L
def fc(L: List<&2, Nat>, +xs: List<&2, Fs.Node>, +y: Nat) -> Nat:
  match L:
    case Nil{}:
      0n
    case Con{+x, t}:
      Nat.add(M.kcount(sk(xs, x), y), fc(t, xs, y))

def FC_APP(a: List<&2, Nat>, +b: List<&2, Nat>, +xs: List<&2, Fs.Node>, +y: Nat) -> {fc(List.append(&2, Nat, a, b), xs, y) == Nat.add(fc(a, xs, y), fc(b, xs, y)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +k = M.kcount(sk(xs, x), y)
      Equal.trans(Nat, Nat.add(k, fc(List.append(&2, Nat, t, b), xs, y)), Nat.add(k, Nat.add(fc(t, xs, y), fc(b, xs, y))), Nat.add(Nat.add(k, fc(t, xs, y)), fc(b, xs, y)),
        Equal.cong(Nat, Nat, z => Nat.add(k, z), fc(List.append(&2, Nat, t, b), xs, y), Nat.add(fc(t, xs, y), fc(b, xs, y)), FC_APP(t, b, xs, y)),
        Equal.sym(Nat, Nat.add(Nat.add(k, fc(t, xs, y)), fc(b, xs, y)), Nat.add(k, Nat.add(fc(t, xs, y), fc(b, xs, y))), ASSOC(k, fc(t, xs, y), fc(b, xs, y))))

def ARITH(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> {Nat.add(a, Nat.add(Nat.add(b, c), Nat.add(d, e))) == Nat.add(Nat.add(a, d), Nat.add(b, Nat.add(c, e))) : Nat}:
  +X = Nat.add(b, Nat.add(c, e))
  Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(b, c), Nat.add(d, e))), Nat.add(a, Nat.add(d, X)), Nat.add(Nat.add(a, d), X),
    Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(Nat.add(b, c), Nat.add(d, e)), Nat.add(d, X),
      Equal.trans(Nat, Nat.add(Nat.add(b, c), Nat.add(d, e)), Nat.add(b, Nat.add(c, Nat.add(d, e))), Nat.add(d, X), ASSOC(b, c, Nat.add(d, e)),
        Equal.trans(Nat, Nat.add(b, Nat.add(c, Nat.add(d, e))), Nat.add(b, Nat.add(d, Nat.add(c, e))), Nat.add(d, X),
          Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(c, Nat.add(d, e)), Nat.add(d, Nat.add(c, e)), SWAP(c, d, e)),
          SWAP(b, d, Nat.add(c, e))))),
    Equal.sym(Nat, Nat.add(Nat.add(a, d), X), Nat.add(a, Nat.add(d, X)), ASSOC(a, d, X)))

# LEVEL: one level deeper meets the first level's kids and the kids of all met so far
def LEVEL(+g: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat) -> {nc(dfs(1n+g, ks, ns), y) == Nat.add(M.kcount(ks, y), fc(dfs(g, ks, ns), ns, y)) : Nat}:
  match g, ks:
    case 0n, Nil{}:
      {==}
    case 1n+h, Nil{}:
      {==}
    case 0n, Con{Fs.Kid{+n, +i}, +r}:
      +a = ind(i, y)
      +Er = Equal.trans(Nat, nc(dfs(1n, r, ns), y), Nat.add(M.kcount(r, y), fc(dfs(0n, r, ns), ns, y)), M.kcount(r, y), LEVEL(0n, r, ns, y),
        Equal.trans(Nat, Nat.add(M.kcount(r, y), fc(dfs(0n, r, ns), ns, y)), Nat.add(M.kcount(r, y), 0n), M.kcount(r, y),
          Equal.cong(List<&2, Nat>, Nat, z => Nat.add(M.kcount(r, y), fc(z, ns, y)), dfs(0n, r, ns), [], DFS0(r, ns)), ADD0(M.kcount(r, y))))
      Equal.trans(Nat, Nat.add(a, nc(List.append(&2, Nat, dfs(0n, sk(ns, i), ns), dfs(1n, r, ns)), y)), Nat.add(a, M.kcount(r, y)), Nat.add(Nat.add(a, M.kcount(r, y)), 0n),
        Equal.trans(Nat, Nat.add(a, nc(List.append(&2, Nat, dfs(0n, sk(ns, i), ns), dfs(1n, r, ns)), y)), Nat.add(a, nc(dfs(1n, r, ns), y)), Nat.add(a, M.kcount(r, y)),
          Equal.cong(List<&2, Nat>, Nat, z => Nat.add(a, nc(List.append(&2, Nat, z, dfs(1n, r, ns)), y)), dfs(0n, sk(ns, i), ns), [], DFS0(sk(ns, i), ns)),
          Equal.cong(Nat, Nat, z => Nat.add(a, z), nc(dfs(1n, r, ns), y), M.kcount(r, y), Er)),
        Equal.sym(Nat, Nat.add(Nat.add(a, M.kcount(r, y)), 0n), Nat.add(a, M.kcount(r, y)), ADD0(Nat.add(a, M.kcount(r, y)))))
    case 1n+h, Con{Fs.Kid{+n, +i}, +r}:
      +a = ind(i, y)
      +D1 = dfs(1n+h, sk(ns, i), ns)
      +D2 = dfs(2n+h, r, ns)
      +b = M.kcount(sk(ns, i), y)
      +c = fc(dfs(h, sk(ns, i), ns), ns, y)
      +d = M.kcount(r, y)
      +e = fc(dfs(1n+h, r, ns), ns, y)
      +L = Equal.trans(Nat, Nat.add(a, nc(List.append(&2, Nat, D1, D2), y)), Nat.add(a, Nat.add(nc(D1, y), nc(D2, y))), Nat.add(a, Nat.add(Nat.add(b, c), Nat.add(d, e))),
        Equal.cong(Nat, Nat, z => Nat.add(a, z), nc(List.append(&2, Nat, D1, D2), y), Nat.add(nc(D1, y), nc(D2, y)), NC_APP(D1, D2, y)),
        Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(nc(D1, y), nc(D2, y)), Nat.add(Nat.add(b, c), Nat.add(d, e)),
          Equal.trans(Nat, Nat.add(nc(D1, y), nc(D2, y)), Nat.add(Nat.add(b, c), nc(D2, y)), Nat.add(Nat.add(b, c), Nat.add(d, e)),
            Equal.cong(Nat, Nat, z => Nat.add(z, nc(D2, y)), nc(D1, y), Nat.add(b, c), LEVEL(h, sk(ns, i), ns, y)),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(b, c), z), nc(D2, y), Nat.add(d, e), LEVEL(1n+h, r, ns, y)))))
      +F1a = dfs(h, sk(ns, i), ns)
      +F2a = dfs(1n+h, r, ns)
      +R = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, d), Nat.add(b, z)), fc(List.append(&2, Nat, F1a, F2a), ns, y), Nat.add(c, e), FC_APP(F1a, F2a, ns, y))
      Equal.trans(Nat, Nat.add(a, nc(List.append(&2, Nat, D1, D2), y)), Nat.add(a, Nat.add(Nat.add(b, c), Nat.add(d, e))), Nat.add(Nat.add(a, d), Nat.add(b, fc(List.append(&2, Nat, F1a, F2a), ns, y))), L,
        Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(b, c), Nat.add(d, e))), Nat.add(Nat.add(a, d), Nat.add(b, Nat.add(c, e))), Nat.add(Nat.add(a, d), Nat.add(b, fc(List.append(&2, Nat, F1a, F2a), ns, y))),
          ARITH(a, b, c, d, e), Equal.sym(Nat, Nat.add(Nat.add(a, d), Nat.add(b, fc(List.append(&2, Nat, F1a, F2a), ns, y))), Nat.add(Nat.add(a, d), Nat.add(b, Nat.add(c, e))), R)))

# Fuel
# ----

# DFS_VWF: a walk complete within fuel levels meets the same with more fuel
def DFS_VWF(+fuel: Nat, kids: List<&2, Fs.Kid>, +e: Nat, +ns: List<&2, Fs.Node>, +h: {M.vfull(fuel, kids, ns) == True{} : Bool})
    -> {dfs(Nat.add(fuel, e), kids, ns) == dfs(fuel, kids, ns) : List<&2, Nat>}:
  match fuel, kids:
    case 0n, Nil{}:
      DFS_NIL(e, ns)
    case 1n+g, Nil{}:
      {==}
    case 0n, Con{k, r}:
      Arr.C1.Bool.clash.ft({dfs(e, Con{k, r}, ns) == [] : List<&2, Nat>}, h)
    case 1n+g, Con{Fs.Kid{n, +i}, +rest}:
      +A2 = dfs(Nat.add(g, e), sk(ns, i), ns)
      +A = dfs(g, sk(ns, i), ns)
      +B2 = dfs(1n+Nat.add(g, e), rest, ns)
      +B = dfs(1n+g, rest, ns)
      +h1 = F1.andl(M.vfull(g, sk(ns, i), ns), M.vfull(1n+g, rest, ns), h)
      +h2 = F1.andr(M.vfull(g, sk(ns, i), ns), M.vfull(1n+g, rest, ns), h)
      Equal.trans(List<&2, Nat>, i <> List.append(&2, Nat, A2, B2), i <> List.append(&2, Nat, A, B2), i <> List.append(&2, Nat, A, B),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => i <> List.append(&2, Nat, z, B2), A2, A, DFS_VWF(g, sk(ns, i), e, ns, h1)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => i <> List.append(&2, Nat, A, z), B2, B, DFS_VWF(1n+g, rest, e, ns, h2)))

def NC_CN(+i: Nat, +A: List<&2, Nat>, +B: List<&2, Nat>, +y: Nat) -> {nc(i <> List.append(&2, Nat, A, B), y) == Nat.add(ind(i, y), Nat.add(nc(A, y), nc(B, y))) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(ind(i, y), z), nc(List.append(&2, Nat, A, B), y), Nat.add(nc(A, y), nc(B, y)), NC_APP(A, B, y))

# one more level meets each inode at least as often
def DFS_MONO(+f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat) -> {Nat.is_lt(nc(dfs(f, ks, ns), y), 1n+nc(dfs(1n+f, ks, ns), y)) == True{} : Bool}:
  match f, ks:
    case 0n, Nil{}:
      {==}
    case 1n+g, Nil{}:
      {==}
    case 0n, Con{k, r}:
      {==}
    case 1n+g, Con{Fs.Kid{n, +i}, +r}:
      +A = dfs(g, sk(ns, i), ns)
      +B = dfs(1n+g, r, ns)
      +A2 = dfs(1n+g, sk(ns, i), ns)
      +B2 = dfs(2n+g, r, ns)
      LE_RW(nc(i <> List.append(&2, Nat, A, B), y), Nat.add(ind(i, y), Nat.add(nc(A, y), nc(B, y))), nc(i <> List.append(&2, Nat, A2, B2), y), Nat.add(ind(i, y), Nat.add(nc(A2, y), nc(B2, y))),
        NC_CN(i, A, B, y), NC_CN(i, A2, B2, y),
        Nt.add.le(ind(i, y), Nat.add(nc(A, y), nc(B, y)), ind(i, y), Nat.add(nc(A2, y), nc(B2, y)), Nt.le.refl(ind(i, y)),
          Nt.add.le(nc(A, y), nc(B, y), nc(A2, y), nc(B2, y), DFS_MONO(g, sk(ns, i), ns, y), DFS_MONO(1n+g, r, ns, y))))

def MONO_ADD(d: Nat, +f: Nat, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +y: Nat) -> {Nat.is_lt(nc(dfs(f, ks, ns), y), 1n+nc(dfs(Nat.add(d, f), ks, ns), y)) == True{} : Bool}:
  match d:
    case 0n:
      Nt.le.refl(nc(dfs(f, ks, ns), y))
    case 1n+(+d2):
      Nt.le.trans(nc(dfs(f, ks, ns), y), nc(dfs(Nat.add(d2, f), ks, ns), y), nc(dfs(1n+Nat.add(d2, f), ks, ns), y), MONO_ADD(d2, f, ks, ns, y), DFS_MONO(Nat.add(d2, f), ks, ns, y))

# No cycles
# ---------

def VFU1(+f: Nat, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {M.vfull(f, ks, ns) == True{} : Bool}) -> {M.vfull(1n+f, ks, ns) == True{} : Bool}:
  Equal.trans(Bool, M.vfull(1n+f, ks, ns), M.vfull(Nat.add(f, 1n), ks, ns), True{},
    Equal.cong(Nat, Bool, z => M.vfull(z, ks, ns), 1n+f, Nat.add(f, 1n), Equal.sym(Nat, Nat.add(f, 1n), 1n+f, ADD1(f))), F8.VFU(f, ks, 1n, ns, h))

def APP.c(c1: Nat, +f: Nat, +i: Nat, +r: List<&2, Fs.Kid>, +x: Nat, +ns: List<&2, Fs.Node>,
    +hc1: {nc(dfs(f, sk(ns, i), ns), x) == c1 : Nat},
    +hv: {Bool.and(M.vfull(f, sk(ns, i), ns), M.vfull(1n+f, r, ns)) == True{} : Bool},
    +hn: {Nat.is_eq(Nat.add(nc(dfs(f, sk(ns, i), ns), x), nc(dfs(1n+f, r, ns), x)), 0n) == False{} : Bool},
    ir: @+h1: {M.vfull(1n+f, r, ns) == True{} : Bool} -> @+h2: {Nat.is_eq(nc(dfs(1n+f, r, ns), x), 0n) == False{} : Bool} -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool},
    isb: @+h1: {M.vfull(f, sk(ns, i), ns) == True{} : Bool} -> @+h2: {Nat.is_eq(nc(dfs(f, sk(ns, i), ns), x), 0n) == False{} : Bool} -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool})
    -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool}:
  match c1:
    case 0n:
      +D2 = nc(dfs(1n+f, r, ns), x)
      ir(F1.andr(M.vfull(f, sk(ns, i), ns), M.vfull(1n+f, r, ns), hv),
        Equal.trans(Bool, Nat.is_eq(D2, 0n), Nat.is_eq(Nat.add(nc(dfs(f, sk(ns, i), ns), x), D2), 0n), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(z, D2), 0n), 0n, nc(dfs(f, sk(ns, i), ns), x), Equal.sym(Nat, nc(dfs(f, sk(ns, i), ns), x), 0n, hc1)), hn))
    case 1n+c2:
      isb(F1.andl(M.vfull(f, sk(ns, i), ns), M.vfull(1n+f, r, ns), hv),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), nc(dfs(f, sk(ns, i), ns), x), 1n+c2, hc1))

def APP.b(b: Bool, +f: Nat, +i: Nat, +r: List<&2, Fs.Kid>, +x: Nat, +ns: List<&2, Fs.Node>, +hb: {Nat.is_eq(i, x) == b : Bool},
    +hv: {Bool.and(M.vfull(f, sk(ns, i), ns), M.vfull(1n+f, r, ns)) == True{} : Bool},
    +hn: {Nat.is_eq(Nat.add(Bool.pick(Nat, b, 1n, 0n), nc(List.append(&2, Nat, dfs(f, sk(ns, i), ns), dfs(1n+f, r, ns)), x)), 0n) == False{} : Bool},
    ir: @+h1: {M.vfull(1n+f, r, ns) == True{} : Bool} -> @+h2: {Nat.is_eq(nc(dfs(1n+f, r, ns), x), 0n) == False{} : Bool} -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool},
    isb: @+h1: {M.vfull(f, sk(ns, i), ns) == True{} : Bool} -> @+h2: {Nat.is_eq(nc(dfs(f, sk(ns, i), ns), x), 0n) == False{} : Bool} -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool})
    -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, M.vfull(f, sk(ns, x), ns), M.vfull(f, sk(ns, i), ns), True{},
        Equal.cong(Nat, Bool, z => M.vfull(f, sk(ns, z), ns), x, i, Equal.sym(Nat, i, x, L1.NEQ_S(i, x, hb))),
        F1.andl(M.vfull(f, sk(ns, i), ns), M.vfull(1n+f, r, ns), hv))
    case False{}:
      +A = dfs(f, sk(ns, i), ns)
      +B = dfs(1n+f, r, ns)
      APP.c(nc(A, x), f, i, r, x, ns, {==}, hv,
        Equal.trans(Bool, Nat.is_eq(Nat.add(nc(A, x), nc(B, x)), 0n), Nat.is_eq(nc(List.append(&2, Nat, A, B), x), 0n), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), Nat.add(nc(A, x), nc(B, x)), nc(List.append(&2, Nat, A, B), x), Equal.sym(Nat, nc(List.append(&2, Nat, A, B), x), Nat.add(nc(A, x), nc(B, x)), NC_APP(A, B, x))), hn),
        ir, isb)

# APP: an inode met by a walk complete within 1 + f levels has its own walk complete within f
def APP(+f: Nat, ks: List<&2, Fs.Kid>, +x: Nat, +ns: List<&2, Fs.Node>, +hv: {M.vfull(1n+f, ks, ns) == True{} : Bool}, +hn: {Nat.is_eq(nc(dfs(1n+f, ks, ns), x), 0n) == False{} : Bool})
    -> {M.vfull(f, sk(ns, x), ns) == True{} : Bool}:
  match f, ks:
    case f, Nil{}:
      Arr.C1.Bool.clash.tf({M.vfull(f, sk(ns, x), ns) == True{} : Bool}, hn)
    case 0n, Con{Fs.Kid{n, +i}, +r}:
      APP.b(Nat.is_eq(i, x), 0n, i, r, x, ns, {==}, hv, hn, +h1 => +h2 => APP(0n, r, x, ns, h1, h2),
        +h1 => +h2 => Arr.C1.Bool.clash.tf({M.vfull(0n, sk(ns, x), ns) == True{} : Bool},
          Equal.trans(Bool, True{}, Nat.is_eq(nc(dfs(0n, sk(ns, i), ns), x), 0n), False{},
            Equal.sym(Bool, Nat.is_eq(nc(dfs(0n, sk(ns, i), ns), x), 0n), True{}, Equal.cong(List<&2, Nat>, Bool, z => Nat.is_eq(nc(z, x), 0n), dfs(0n, sk(ns, i), ns), [], DFS0(sk(ns, i), ns))), h2)))
    case 1n+f2, Con{Fs.Kid{n, +i}, +r}:
      APP.b(Nat.is_eq(i, x), 1n+f2, i, r, x, ns, {==}, hv, hn, +h1 => +h2 => APP(1n+f2, r, x, ns, h1, h2),
        +h1 => +h2 => VFU1(f2, sk(ns, x), ns, APP(f2, sk(ns, i), x, ns, h1, h2)))

def CYC.c(v: Nat, +g2: Nat, +c: Nat, +ns: List<&2, Fs.Node>, +hv1: {nc(dfs(1n+g2, sk(ns, c), ns), c) == v : Nat}, +hv: {M.vfull(1n+g2, sk(ns, c), ns) == True{} : Bool},
    ih: @+h: {M.vfull(g2, sk(ns, c), ns) == True{} : Bool} -> {nc(dfs(g2, sk(ns, c), ns), c) == 0n : Nat})
    -> {nc(dfs(1n+g2, sk(ns, c), ns), c) == 0n : Nat}:
  match v:
    case 0n:
      hv1
    case 1n+v2:
      +N1 = nc(dfs(1n+g2, sk(ns, c), ns), c)
      +hg = APP(g2, sk(ns, c), c, ns, hv, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), N1, 1n+v2, hv1))
      +e2 = Equal.trans(List<&2, Nat>, dfs(1n+g2, sk(ns, c), ns), dfs(Nat.add(g2, 1n), sk(ns, c), ns), dfs(g2, sk(ns, c), ns),
        Equal.cong(Nat, List<&2, Nat>, z => dfs(z, sk(ns, c), ns), 1n+g2, Nat.add(g2, 1n), Equal.sym(Nat, Nat.add(g2, 1n), 1n+g2, ADD1(g2))), DFS_VWF(g2, sk(ns, c), 1n, ns, hg))
      +e3 = Equal.trans(Nat, N1, nc(dfs(g2, sk(ns, c), ns), c), 0n, Equal.cong(List<&2, Nat>, Nat, z => nc(z, c), dfs(1n+g2, sk(ns, c), ns), dfs(g2, sk(ns, c), ns), e2), ih(hg))
      Nt.clash0({N1 == 0n : Nat}, v2, Equal.sym(Nat, 1n+v2, 0n, Equal.trans(Nat, 1n+v2, N1, 0n, Equal.sym(Nat, N1, 1n+v2, hv1), e3)))

# CYC: a directory whose walk ends never meets itself
def CYC(g: Nat, +c: Nat, +ns: List<&2, Fs.Node>, +hv: {M.vfull(g, sk(ns, c), ns) == True{} : Bool}) -> {nc(dfs(g, sk(ns, c), ns), c) == 0n : Nat}:
  match g:
    case 0n:
      Equal.cong(List<&2, Nat>, Nat, z => nc(z, c), dfs(0n, sk(ns, c), ns), [], DFS0(sk(ns, c), ns))
    case 1n+(+g2):
      CYC.c(nc(dfs(1n+g2, sk(ns, c), ns), c), g2, c, ns, {==}, hv, +h => CYC(g2, c, ns, h))
