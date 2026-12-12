# bridge-cli L10, part 2: the node list of tar c's world with its archive
# F, NS1 = nset(napp(ns, [NReg{m0, d0}]), c, n_addkid(nget(.., c), t,
# Kid{F, nlen ns})) (M.mknode's: the file appended, the current directory
# c gains the name), agrees with ns along any walk that never meets c and
# stays below nlen ns (av): AGV gives cl8's AG, so the walk is the same
# in both worlds. Frames: G1 (nget past an nset elsewhere), G2 (nget
# below an napp), NLA (an appended file adds no link), NLS/KX/KCA (c's new
# name points at nlen ns only).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./cl8.bend as C8

def AND1(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def AND2(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def NOTT(x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# i < L: L is not i
def LTNE(i: Nat, L: Nat, h: {Nat.is_lt(i, L) == True{} : Bool}) -> {Nat.is_eq(L, i) == False{} : Bool}:
  match i L:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p 1n+q:
      LTNE(p, q, h)

def G1(xs: List<&2, Fs.Node>, c: Nat, +x: Fs.Node, i: Nat, h: {Nat.is_eq(i, c) == False{} : Bool}) -> {M.nget(M.nset(xs, c, x), i) == M.nget(xs, i) : Fs.Node}:
  match xs c i:
    case Nil{} c2 i2:
      {==}
    case Con{hd, t} 0n 0n:
      Arr.C1.Bool.clash.tf({M.nget(M.nset(Con{hd, t}, 0n, x), 0n) == M.nget(Con{hd, t}, 0n) : Fs.Node}, h)
    case Con{hd, t} 0n 1n+q:
      {==}
    case Con{hd, t} 1n+p 0n:
      {==}
    case Con{hd, t} 1n+p 1n+q:
      G1(t, p, x, q, h)

def G2(ns: List<&2, Fs.Node>, +ys: List<&2, Fs.Node>, i: Nat, h: {Nat.is_lt(i, M.nlen(ns)) == True{} : Bool}) -> {M.nget(M.napp(ns, ys), i) == M.nget(ns, i) : Fs.Node}:
  match ns i:
    case Nil{} 0n:
      Arr.C1.Bool.clash.ft({M.nget(M.napp(Nil{}, ys), 0n) == M.nget(Nil{}, 0n) : Fs.Node}, h)
    case Nil{} 1n+q:
      Arr.C1.Bool.clash.ft({M.nget(M.napp(Nil{}, ys), 1n+q) == M.nget(Nil{}, 1n+q) : Fs.Node}, h)
    case Con{hd, t} 0n:
      {==}
    case Con{hd, t} 1n+q:
      G2(t, ys, q, h)

def NLA(ns: List<&2, Fs.Node>, +m0: Fs.Meta, +d0: List<&2, U32>, +i: Nat) -> {M.nlink(M.napp(ns, [Fs.NReg{m0, d0}]), i) == M.nlink(ns, i) : Nat}:
  match ns:
    case Nil{}:
      {==}
    case Con{+hd, t}:
      Equal.cong(Nat, Nat, z => Nat.add(M.kcount(M.kids_of(hd), i), z), M.nlink(M.napp(t, [Fs.NReg{m0, d0}]), i), M.nlink(t, i), NLA(t, m0, d0, i))

def KCA(ks: List<&2, Fs.Kid>, +F: String, +L: Nat, +i: Nat, h: {Nat.is_eq(L, i) == False{} : Bool}) -> {M.kcount(M.kapp(ks, Fs.Kid{F, L}), i) == M.kcount(ks, i) : Nat}:
  match ks:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(L, i), False{}, h) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}
      {==}
    case Con{Fs.Kid{n, +j}, t}:
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Nat.is_eq(j, i), 1n, 0n), z), M.kcount(M.kapp(t, Fs.Kid{F, L}), i), M.kcount(t, i), KCA(t, F, L, i, h))

def KX(y: Fs.Node, +t: U64.U64, +F: String, +L: Nat, +i: Nat, h: {Nat.is_eq(L, i) == False{} : Bool}) -> {M.kcount(M.kids_of(M.n_addkid(y, t, Fs.Kid{F, L})), i) == M.kcount(M.kids_of(y), i) : Nat}:
  match y:
    case Fs.NDir{m, ks}:
      KCA(ks, F, L, i, h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, s}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, z}:
      {==}
    case Fs.NFree{}:
      {==}

def NLS(xs: List<&2, Fs.Node>, c: Nat, +x: Fs.Node, +i: Nat, h: {M.kcount(M.kids_of(x), i) == M.kcount(M.kids_of(M.nget(xs, c)), i) : Nat}) -> {M.nlink(M.nset(xs, c, x), i) == M.nlink(xs, i) : Nat}:
  match xs c:
    case Nil{} c2:
      {==}
    case Con{+hd, t} 0n:
      Equal.cong(Nat, Nat, z => Nat.add(z, M.nlink(t, i)), M.kcount(M.kids_of(x), i), M.kcount(M.kids_of(hd), i), h)
    case Con{+hd, t} 1n+p:
      Equal.cong(Nat, Nat, z => Nat.add(M.kcount(M.kids_of(hd), i), z), M.nlink(M.nset(t, p, x), i), M.nlink(t, i), NLS(t, p, x, i, h))

# tar c's world's nodes with the archive F (data d0, metadata m0) made in c at time t
def ns1(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>) -> List<&2, Fs.Node>:
  M.nset(M.napp(ns, [Fs.NReg{m0, d0}]), c, M.n_addkid(M.nget(M.napp(ns, [Fs.NReg{m0, d0}]), c), t, Fs.Kid{F, M.nlen(ns)}))

# the walk over ks (fuel f, nodes ns) never meets c and stays below L
def av(+f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +L: Nat) -> Bool:
  match f, ks:
    case g, Nil{}:
      True{}
    case 0n, Con{k, r}:
      True{}
    case 1n+g, Con{Fs.Kid{n, +i}, r}:
      Bool.and(Bool.and(Bool.not(Nat.is_eq(i, c)), Nat.is_lt(i, L)), Bool.and(av(g, M.subkids(M.nget(ns, i)), ns, c, L), av(1n+g, r, ns, c, L)))

# one kid: its node and link count are the same in ns1
def KID(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +i: Nat, hne: {Nat.is_eq(i, c) == False{} : Bool}, +hlt: {Nat.is_lt(i, M.nlen(ns)) == True{} : Bool}) -> Sigma<&1, &1, {M.nget(ns1(ns, c, F, t, m0, d0), i) == M.nget(ns, i) : Fs.Node}, _ => {M.nlink(ns1(ns, c, F, t, m0, d0), i) == M.nlink(ns, i) : Nat}>:
  +xs = M.napp(ns, [Fs.NReg{m0, d0}])
  +x = M.n_addkid(M.nget(xs, c), t, Fs.Kid{F, M.nlen(ns)})
  (Equal.trans(Fs.Node, M.nget(M.nset(xs, c, x), i), M.nget(xs, i), M.nget(ns, i), G1(xs, c, x, i, hne), G2(ns, [Fs.NReg{m0, d0}], i, hlt)), Equal.trans(Nat, M.nlink(M.nset(xs, c, x), i), M.nlink(xs, i), M.nlink(ns, i), NLS(xs, c, x, i, KX(M.nget(xs, c), t, F, M.nlen(ns), i, LTNE(i, M.nlen(ns), hlt))), NLA(ns, m0, d0, i)))

def AGK(+g: Nat, +i: Nat, r: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, k: Sigma<&1, &1, {M.nget(ns1(ns, c, F, t, m0, d0), i) == M.nget(ns, i) : Fs.Node}, _ => {M.nlink(ns1(ns, c, F, t, m0, d0), i) == M.nlink(ns, i) : Nat}>, a: C8.AG(g, M.subkids(M.nget(ns, i)), ns, ns1(ns, c, F, t, m0, d0)), b: C8.AG(1n+g, r, ns, ns1(ns, c, F, t, m0, d0))) -> Sigma<&1, &1, {M.nget(ns1(ns, c, F, t, m0, d0), i) == M.nget(ns, i) : Fs.Node}, _ => Sigma<&1, &1, {M.nlink(ns1(ns, c, F, t, m0, d0), i) == M.nlink(ns, i) : Nat}, _ => Sigma<&1, &1, C8.AG(g, M.subkids(M.nget(ns, i)), ns, ns1(ns, c, F, t, m0, d0)), _ => C8.AG(1n+g, r, ns, ns1(ns, c, F, t, m0, d0))>>>:
  match k:
    case (e1, e2):
      (e1, (e2, (a, b)))

def AGV(f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +h: {av(f, ks, ns, c, M.nlen(ns)) == True{} : Bool}) -> C8.AG(f, ks, ns, ns1(ns, c, F, t, m0, d0)):
  match f ks:
    case g Nil{}:
      {==}
    case 0n Con{k, r}:
      {==}
    case 1n+(+g) Con{Fs.Kid{n, +i}, +r}:
      +h1 = AND1(Bool.and(Bool.not(Nat.is_eq(i, c)), Nat.is_lt(i, M.nlen(ns))), Bool.and(av(g, M.subkids(M.nget(ns, i)), ns, c, M.nlen(ns)), av(1n+g, r, ns, c, M.nlen(ns))), h)
      +h2 = AND2(Bool.and(Bool.not(Nat.is_eq(i, c)), Nat.is_lt(i, M.nlen(ns))), Bool.and(av(g, M.subkids(M.nget(ns, i)), ns, c, M.nlen(ns)), av(1n+g, r, ns, c, M.nlen(ns))), h)
      +hne = NOTT(Nat.is_eq(i, c), AND1(Bool.not(Nat.is_eq(i, c)), Nat.is_lt(i, M.nlen(ns)), h1))
      +hlt = AND2(Bool.not(Nat.is_eq(i, c)), Nat.is_lt(i, M.nlen(ns)), h1)
      +ha = AND1(av(g, M.subkids(M.nget(ns, i)), ns, c, M.nlen(ns)), av(1n+g, r, ns, c, M.nlen(ns)), h2)
      +hb = AND2(av(g, M.subkids(M.nget(ns, i)), ns, c, M.nlen(ns)), av(1n+g, r, ns, c, M.nlen(ns)), h2)
      AGK(g, i, r, ns, c, F, t, m0, d0, KID(ns, c, F, t, m0, d0, i, hne, hlt), AGV(g, M.subkids(M.nget(ns, i)), ns, c, F, t, m0, d0, ha), AGV(1n+g, r, ns, c, F, t, m0, d0, hb))
