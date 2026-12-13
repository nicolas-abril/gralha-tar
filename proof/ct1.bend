# bridge-clitgt, part 1: no walked node is the current directory c, from
# J's walk equation alone (cr7 CW) and rt_ok. A COUNT: cnt(f, ks) is the
# number of entries M.vw adds (VWC, exact); if a model frame holds a kid c
# (mcs) -- or the pending member is c (NOCP: its frame Mf{p/, subkids c,
# g} on top, its entry vemit(c) in the walk) -- the left side of CW's
# equation walks all of c's subtree: more than K = cnt(N, subkids c)
# entries (LTW, LTF, LTS). The right side, the roots' walk, has at most K
# (RH): the roots are distinct names (rdist) found among c's kids, each
# adds its kid's count (VRC), and distinct names pick distinct kids (INJ,
# SPLIT); the kids' count is the sorted kids' (KSORT) at any full fuel
# (FI). So K < K. (Hand-written.)
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsl2.bend as FL2
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr12.bend as C12
import ./cl9.bend as C9
import ./cl10.bend as C10

# Counts
# ------

# a node's own entry: none for a free node
def nfr(n: Fs.Node) -> Nat:
  match n:
    case Fs.NFree{}:
      0n
    case _:
      1n

# the entries M.vw adds below ks (its recursion; per kid: the rest's,
# then the kid's subtree's and its own)
def cnt(+f: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> Nat:
  match f, ks:
    case g, Nil{}:
      0n
    case 0n, Con{k, r}:
      0n
    case 1n+g, Con{Fs.Kid{n, +i}, r}:
      Nat.add(cnt(1n+g, r, ns), Nat.add(cnt(g, M.subkids(M.nget(ns, i)), ns), nfr(M.nget(ns, i))))

# one kid's part at fuel 1 + g
def kt(+g: Nat, +i: Nat, +ns: List<&2, Fs.Node>) -> Nat:
  Nat.add(cnt(g, M.subkids(M.nget(ns, i)), ns), nfr(M.nget(ns, i)))

# Arithmetic
# ----------

def AS2(+C: Nat, +B: Nat, +A: Nat, +X: Nat) -> {Nat.add(Nat.add(C, Nat.add(B, A)), X) == Nat.add(C, Nat.add(B, Nat.add(A, X))) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(C, Nat.add(B, A)), X), Nat.add(C, Nat.add(Nat.add(B, A), X)), Nat.add(C, Nat.add(B, Nat.add(A, X))),
    Arr.C4.Nat.add_assoc(C, Nat.add(B, A), X),
    Equal.cong(Nat, Nat, z => Nat.add(C, z), Nat.add(Nat.add(B, A), X), Nat.add(B, Nat.add(A, X)), Arr.C4.Nat.add_assoc(B, A, X)))

def LTA(K: Nat, +x: Nat) -> {Nat.is_lt(K, Nat.add(K, 1n+x)) == True{} : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+k:
      LTA(k, x)

def LTI(K: Nat) -> {Nat.is_lt(K, K) == False{} : Bool}:
  match K:
    case 0n:
      {==}
    case 1n+k:
      LTI(k)

def ADD0(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, ADD0(p))

# Exact counts of the walk
# ------------------------

def VSC(f: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>)
    -> {C12.ln(M.v_seen(f, cd, w, k, m, i, p, nl, xs, hl)) == 1n+List.length(&2, Fs.Xe, xs) : Nat}:
  match f:
    case None{}:
      {==}
    case Some{q}:
      {==}

def VEC(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va) -> {C12.ln(M.vemit(cd, n, i, p, w, acc)) == Nat.add(nfr(n), C12.ln(acc)) : Nat}:
  match n:
    case Fs.NFree{}:
      {==}
    case Fs.NDir{+m, +ks}:
      match acc:
        case M.Va{+xs, +hl}:
          {==}
    case Fs.NReg{+m, +data}:
      match acc:
        case M.Va{+xs, +hl}:
          VSC(M.hfind(hl, i), cd, w, M.ekind(Fs.NReg{m, data}), M.meta_of(Fs.NReg{m, data}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NSym{+m, +tg}:
      match acc:
        case M.Va{+xs, +hl}:
          VSC(M.hfind(hl, i), cd, w, M.ekind(Fs.NSym{m, tg}), M.meta_of(Fs.NSym{m, tg}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NFifo{+m}:
      match acc:
        case M.Va{+xs, +hl}:
          VSC(M.hfind(hl, i), cd, w, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NDev{+m, +b, +ma, +mi}:
      match acc:
        case M.Va{+xs, +hl}:
          VSC(M.hfind(hl, i), cd, w, M.ekind(Fs.NDev{m, b, ma, mi}), M.meta_of(Fs.NDev{m, b, ma, mi}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)

def VWC(+f: Nat, kids: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {C12.ln(M.vw(f, kids, cd, w, pre, acc)) == Nat.add(cnt(f, kids, Fs.nodes(w)), C12.ln(acc)) : Nat}:
  match f kids:
    case g Nil{}:
      {==}
    case 0n Con{k, r}:
      {==}
    case 1n+(+g) Con{Fs.Kid{+name, +i}, +rest}:
      +ns = Fs.nodes(w)
      +p = String.append(pre, name)
      +n = M.nget(ns, i)
      +S = M.subkids(n)
      +V = M.vemit(cd, n, i, p, w, acc)
      +Y = M.vw(g, S, cd, w, String.append(p, "/"), V)
      +C = cnt(1n+g, rest, ns)
      +B = cnt(g, S, ns)
      +A = nfr(n)
      +X = C12.ln(acc)
      Equal.trans(Nat, C12.ln(M.vw(1n+g, rest, cd, w, pre, Y)), Nat.add(C, C12.ln(Y)), Nat.add(Nat.add(C, Nat.add(B, A)), X),
        VWC(1n+g, rest, cd, w, pre, Y),
        Equal.trans(Nat, Nat.add(C, C12.ln(Y)), Nat.add(C, Nat.add(B, Nat.add(A, X))), Nat.add(Nat.add(C, Nat.add(B, A)), X),
          Equal.cong(Nat, Nat, z => Nat.add(C, z), C12.ln(Y), Nat.add(B, Nat.add(A, X)),
            Equal.trans(Nat, C12.ln(Y), Nat.add(B, C12.ln(V)), Nat.add(B, Nat.add(A, X)), VWC(g, S, cd, w, String.append(p, "/"), V),
              Equal.cong(Nat, Nat, z => Nat.add(B, z), C12.ln(V), Nat.add(A, X), VEC(cd, n, i, p, w, acc)))),
          Equal.sym(Nat, Nat.add(Nat.add(C, Nat.add(B, A)), X), Nat.add(C, Nat.add(B, Nat.add(A, X))), AS2(C, B, A, X))))

def CN0(f: Nat, +ns: List<&2, Fs.Node>) -> {cnt(f, Nil{}, ns) == 0n : Nat}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# full fuel: the count does not depend on it
def FI(f1: Nat, f2: Nat, ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h1: {M.vfull(f1, ks, ns) == True{} : Bool}, +h2: {M.vfull(f2, ks, ns) == True{} : Bool})
    -> {cnt(f1, ks, ns) == cnt(f2, ks, ns) : Nat}:
  match f1 f2 ks:
    case a b Nil{}:
      Equal.trans(Nat, cnt(a, Nil{}, ns), 0n, cnt(b, Nil{}, ns), CN0(a, ns), Equal.sym(Nat, cnt(b, Nil{}, ns), 0n, CN0(b, ns)))
    case 0n b Con{k, r}:
      Arr.C1.Bool.clash.ft({cnt(0n, Con{k, r}, ns) == cnt(b, Con{k, r}, ns) : Nat}, h1)
    case 1n+a 0n Con{k, r}:
      Arr.C1.Bool.clash.ft({cnt(1n+a, Con{k, r}, ns) == cnt(0n, Con{k, r}, ns) : Nat}, h2)
    case 1n+(+a) 1n+(+b) Con{Fs.Kid{n, +i}, +r}:
      +S = M.subkids(M.nget(ns, i))
      +F = nfr(M.nget(ns, i))
      +e1 = FI(a, b, S, ns, F1.andl(M.vfull(a, S, ns), M.vfull(1n+a, r, ns), h1), F1.andl(M.vfull(b, S, ns), M.vfull(1n+b, r, ns), h2))
      +e2 = FI(1n+a, 1n+b, r, ns, F1.andr(M.vfull(a, S, ns), M.vfull(1n+a, r, ns), h1), F1.andr(M.vfull(b, S, ns), M.vfull(1n+b, r, ns), h2))
      Equal.trans(Nat, Nat.add(cnt(1n+a, r, ns), Nat.add(cnt(a, S, ns), F)), Nat.add(cnt(1n+b, r, ns), Nat.add(cnt(a, S, ns), F)), Nat.add(cnt(1n+b, r, ns), Nat.add(cnt(b, S, ns), F)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(cnt(a, S, ns), F)), cnt(1n+a, r, ns), cnt(1n+b, r, ns), e2),
        Equal.cong(Nat, Nat, z => Nat.add(cnt(1n+b, r, ns), Nat.add(z, F)), cnt(a, S, ns), cnt(b, S, ns), e1))

# the kids in any order (insertion sort)
def KI.c(c: Bool, +g: Nat, +n: String, +i: Nat, +hn: String, +hi: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +ih: {cnt(1n+g, M.kins(Fs.Kid{n, i}, t), ns) == Nat.add(cnt(1n+g, t, ns), kt(g, i, ns)) : Nat})
    -> {cnt(1n+g, Bool.pick(List<&2, Fs.Kid>, c, Fs.Kid{n, i} <> (Fs.Kid{hn, hi} <> t), Fs.Kid{hn, hi} <> M.kins(Fs.Kid{n, i}, t)), ns) == Nat.add(cnt(1n+g, Fs.Kid{hn, hi} <> t, ns), kt(g, i, ns)) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Nat, Nat.add(cnt(1n+g, M.kins(Fs.Kid{n, i}, t), ns), kt(g, hi, ns)), Nat.add(Nat.add(cnt(1n+g, t, ns), kt(g, i, ns)), kt(g, hi, ns)), Nat.add(Nat.add(cnt(1n+g, t, ns), kt(g, hi, ns)), kt(g, i, ns)),
        Equal.cong(Nat, Nat, z => Nat.add(z, kt(g, hi, ns)), cnt(1n+g, M.kins(Fs.Kid{n, i}, t), ns), Nat.add(cnt(1n+g, t, ns), kt(g, i, ns)), ih),
        Arr.V.Swap.up(cnt(1n+g, t, ns), kt(g, i, ns), kt(g, hi, ns)))

def KINS(+g: Nat, +n: String, +i: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>)
    -> {cnt(1n+g, M.kins(Fs.Kid{n, i}, xs), ns) == Nat.add(cnt(1n+g, xs, ns), kt(g, i, ns)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+hn, +hi}, +t}:
      KI.c(M.sle(n, hn), g, n, i, hn, hi, t, ns, KINS(g, n, i, t, ns))

def KSORT(+g: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> {cnt(1n+g, M.ksort(xs), ns) == cnt(1n+g, xs, ns) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      Equal.trans(Nat, cnt(1n+g, M.kins(Fs.Kid{n, i}, M.ksort(t)), ns), Nat.add(cnt(1n+g, M.ksort(t), ns), kt(g, i, ns)), Nat.add(cnt(1n+g, t, ns), kt(g, i, ns)),
        KINS(g, n, i, M.ksort(t), ns),
        Equal.cong(Nat, Nat, z => Nat.add(z, kt(g, i, ns)), cnt(1n+g, M.ksort(t), ns), cnt(1n+g, t, ns), KSORT(g, t, ns)))

# The left side: a walk through c
# -------------------------------

def NF1(n: Fs.Node, +h: {M.is_dir(n) == True{} : Bool}) -> {nfr(n) == 1n : Nat}:
  match n:
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({nfr(Fs.NFree{}) == 1n : Nat}, h)
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

# a directory i's entry, then the walk below it (full at g): more than
# K_i = cnt(N, subkids i) entries
def LTW(+g: Nat, +N: Nat, +cd: Bool, +w: Fs.World, +i: Nat, +pre: String, +p: String, +acc: M.Va,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), i)) == True{} : Bool},
    +hg: {M.vfull(g, M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)) == True{} : Bool},
    +hN: {M.vfull(N, M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)) == True{} : Bool})
    -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)), C12.ln(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), cd, w, pre, M.vemit(cd, M.nget(Fs.nodes(w), i), i, p, w, acc)))) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +n = M.nget(ns, i)
  +S = M.subkids(n)
  +K = cnt(N, S, ns)
  +X = C12.ln(acc)
  +V = M.vemit(cd, n, i, p, w, acc)
  +L = C12.ln(M.vw(g, S, cd, w, pre, V))
  +e = Equal.trans(Nat, L, Nat.add(cnt(g, S, ns), C12.ln(V)), Nat.add(K, 1n+X),
    VWC(g, S, cd, w, pre, V),
    Equal.trans(Nat, Nat.add(cnt(g, S, ns), C12.ln(V)), Nat.add(K, C12.ln(V)), Nat.add(K, 1n+X),
      Equal.cong(Nat, Nat, z => Nat.add(z, C12.ln(V)), cnt(g, S, ns), K, FI(g, N, S, ns, hg, hN)),
      Equal.cong(Nat, Nat, z => Nat.add(K, z), C12.ln(V), 1n+X,
        Equal.trans(Nat, C12.ln(V), Nat.add(nfr(n), X), 1n+X, VEC(cd, n, i, p, w, acc),
          Equal.cong(Nat, Nat, z => Nat.add(z, X), nfr(n), 1n, NF1(n, hd))))))
  Equal.trans(Bool, Nat.is_lt(K, L), Nat.is_lt(K, Nat.add(K, 1n+X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(K, z), L, Nat.add(K, 1n+X), e), LTA(K, X))

# a kid c at the walk's top level
def mck(+f: Nat, ks: List<&2, Fs.Kid>, +c: Nat) -> Bool:
  match f, ks:
    case g, Nil{}:
      False{}
    case 0n, Con{k, r}:
      False{}
    case 1n+g, Con{Fs.Kid{n, +i}, r}:
      Bool.or(Nat.is_eq(i, c), mck(1n+g, r, c))

# a model frame holding a kid c
def mcs(mfs: List<&2, C4.Mf>, +c: Nat) -> Bool:
  match mfs:
    case Nil{}:
      False{}
    case Con{C4.Mf{pre, ks, +f}, t}:
      Bool.or(mck(f, ks, c), mcs(t, c))

def LTF.c(e: Bool, +g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +N: Nat, +w: Fs.World, +c: Nat, +pre: String, +acc: M.Va,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), c)) == True{} : Bool},
    +hN: {M.vfull(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)) == True{} : Bool},
    +he: {Nat.is_eq(i, c) == e : Bool},
    +hv: {M.vfull(1n+g, Fs.Kid{n, i} <> r, Fs.nodes(w)) == True{} : Bool},
    +hm: {Bool.or(e, mck(1n+g, r, c)) == True{} : Bool},
    ih: @+h: {mck(1n+g, r, c) == True{} : Bool} -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(M.vw(1n+g, r, True{}, w, pre, M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), True{}, w, String.append(String.append(pre, n), "/"), M.vemit(True{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, acc))))) == True{} : Bool})
    -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(M.vw(1n+g, Fs.Kid{n, i} <> r, True{}, w, pre, acc))) == True{} : Bool}:
  match e:
    case False{}:
      ih(hm)
    case True{}:
      +ns = Fs.nodes(w)
      +ei = C10.EQN(i, c, he)
      +Si = M.subkids(M.nget(ns, i))
      +p = String.append(pre, n)
      +Y = M.vw(g, Si, True{}, w, String.append(p, "/"), M.vemit(True{}, M.nget(ns, i), i, p, w, acc))
      +hdi = Equal.trans(Bool, M.is_dir(M.nget(ns, i)), M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Nat, Bool, z => M.is_dir(M.nget(ns, z)), i, c, ei), hd)
      +hNi = Equal.trans(Bool, M.vfull(N, Si, ns), M.vfull(N, M.subkids(M.nget(ns, c)), ns), True{}, Equal.cong(Nat, Bool, z => M.vfull(N, M.subkids(M.nget(ns, z)), ns), i, c, ei), hN)
      +hg = F1.andl(M.vfull(g, Si, ns), M.vfull(1n+g, r, ns), hv)
      +h1 = LTW(g, N, True{}, w, i, String.append(p, "/"), p, acc, hdi, hg, hNi)
      +eK = Equal.cong(Nat, Nat, z => cnt(N, M.subkids(M.nget(ns, z)), ns), c, i, Equal.sym(Nat, i, c, ei))
      +h2 = Nt.lt.rw(cnt(N, M.subkids(M.nget(ns, c)), ns), cnt(N, Si, ns), C12.ln(Y), eK, h1)
      Nt.LTLE(cnt(N, M.subkids(M.nget(ns, c)), ns), C12.ln(Y), C12.ln(M.vw(1n+g, r, True{}, w, pre, Y)), h2, C12.VW_LE(1n+g, r, True{}, w, pre, Y))

# a frame's walk with a kid c (full): more than K entries
def LTF(f: Nat, ks: List<&2, Fs.Kid>, +N: Nat, +w: Fs.World, +c: Nat, +pre: String, +acc: M.Va,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), c)) == True{} : Bool},
    +hN: {M.vfull(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)) == True{} : Bool},
    +hv: {M.vfull(f, ks, Fs.nodes(w)) == True{} : Bool}, +hm: {mck(f, ks, c) == True{} : Bool})
    -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(M.vw(f, ks, True{}, w, pre, acc))) == True{} : Bool}:
  match f ks:
    case g Nil{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(M.vw(g, Nil{}, True{}, w, pre, acc))) == True{} : Bool}, hm)
    case 0n Con{k, r}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(M.vw(0n, Con{k, r}, True{}, w, pre, acc))) == True{} : Bool}, hm)
    case 1n+(+g) Con{Fs.Kid{+n, +i}, +r}:
      +ns = Fs.nodes(w)
      +Si = M.subkids(M.nget(ns, i))
      +p = String.append(pre, n)
      +Y = M.vw(g, Si, True{}, w, String.append(p, "/"), M.vemit(True{}, M.nget(ns, i), i, p, w, acc))
      +hr = F1.andr(M.vfull(g, Si, ns), M.vfull(1n+g, r, ns), hv)
      LTF.c(Nat.is_eq(i, c), g, n, i, r, N, w, c, pre, acc, hd, hN, {==}, hv, hm, +h => LTF(1n+g, r, N, w, c, pre, Y, hd, hN, hr, h))

def LTS.c(e: Bool, +pre: String, +ks: List<&2, Fs.Kid>, +f: Nat, +t: List<&2, C4.Mf>, +N: Nat, +w: Fs.World, +c: Nat, +acc: M.Va,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), c)) == True{} : Bool},
    +hN: {M.vfull(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)) == True{} : Bool},
    +hv: {M.vfull(f, ks, Fs.nodes(w)) == True{} : Bool}, +he: {mck(f, ks, c) == e : Bool}, +hm: {Bool.or(e, mcs(t, c)) == True{} : Bool},
    ih: @+h: {mcs(t, c) == True{} : Bool} -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(C4.vks(t, w, M.vw(f, ks, True{}, w, pre, acc)))) == True{} : Bool})
    -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(C4.vks(t, w, M.vw(f, ks, True{}, w, pre, acc)))) == True{} : Bool}:
  match e:
    case False{}:
      ih(hm)
    case True{}:
      +V = M.vw(f, ks, True{}, w, pre, acc)
      Nt.LTLE(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(V), C12.ln(C4.vks(t, w, V)), LTF(f, ks, N, w, c, pre, acc, hd, hN, hv, he), C12.VKS_LE(t, w, V))

# the frames' walk with a kid c somewhere (all full): more than K entries
def LTS(mfs: List<&2, C4.Mf>, +N: Nat, +w: Fs.World, +c: Nat, +acc: M.Va,
    +hd: {M.is_dir(M.nget(Fs.nodes(w), c)) == True{} : Bool},
    +hN: {M.vfull(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)) == True{} : Bool},
    +hmf: {C4.mfull(mfs, Fs.nodes(w)) == True{} : Bool}, +hm: {mcs(mfs, c) == True{} : Bool})
    -> {Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(C4.vks(mfs, w, acc))) == True{} : Bool}:
  match mfs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(cnt(N, M.subkids(M.nget(Fs.nodes(w), c)), Fs.nodes(w)), C12.ln(C4.vks(Nil{}, w, acc))) == True{} : Bool}, hm)
    case Con{C4.Mf{+pre, +ks, +f}, +t}:
      +ns = Fs.nodes(w)
      +hv = F1.andl(M.vfull(f, ks, ns), C4.mfull(t, ns), hmf)
      +ht = F1.andr(M.vfull(f, ks, ns), C4.mfull(t, ns), hmf)
      LTS.c(mck(f, ks, c), pre, ks, f, t, N, w, c, acc, hd, hN, hv, {==}, hm, +h => LTS(t, N, w, c, M.vw(f, ks, True{}, w, pre, acc), hd, hN, ht, h))

# The right side: the roots' walk
# -------------------------------

def acn(rs: List<&2, String>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(M.cname_ok(b), acn(t))

def rdist(rs: List<&2, String>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+b, +t}:
      Bool.and(M.sfresh(t, b), rdist(t))

def filt(rs: List<&2, String>, +n: String) -> List<&2, String>:
  match rs:
    case Nil{}:
      []
    case Con{+b, +t}:
      Bool.pick(List<&2, String>, String.eq(n, b), filt(t, n), b <> filt(t, n))

# a found kid's part (vroot's fuel N), none for a miss
def kcm(m: Maybe<&2, Nat>, +N: Nat, +ns: List<&2, Fs.Node>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{+i}:
      Nat.add(cnt(N, M.subkids(M.nget(ns, i)), ns), nfr(M.nget(ns, i)))

def rsum(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +N: Nat, +ns: List<&2, Fs.Node>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{+b, t}:
      Nat.add(rsum(t, ks, N, ns), kcm(M.kfind(ks, b), N, ns))

def VRH(+w: Fs.World, +d: Nat, +nm: String, +i: Nat, +p: String, +acc: M.Va)
    -> {C12.ln(M.vroot(M.VHit{d, nm, i}, True{}, w, p, acc)) == Nat.add(Nat.add(cnt(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)), nfr(M.nget(Fs.nodes(w), i))), C12.ln(acc)) : Nat}:
  +ns = Fs.nodes(w)
  +n = M.nget(ns, i)
  +B = cnt(M.nlen(ns), M.subkids(n), ns)
  +V = M.vemit(True{}, n, i, p, w, acc)
  Equal.trans(Nat, C12.ln(M.vw(M.nlen(ns), M.subkids(n), True{}, w, String.append(p, "/"), V)), Nat.add(B, C12.ln(V)), Nat.add(Nat.add(B, nfr(n)), C12.ln(acc)),
    VWC(M.nlen(ns), M.subkids(n), True{}, w, String.append(p, "/"), V),
    Equal.trans(Nat, Nat.add(B, C12.ln(V)), Nat.add(B, Nat.add(nfr(n), C12.ln(acc))), Nat.add(Nat.add(B, nfr(n)), C12.ln(acc)),
      Equal.cong(Nat, Nat, z => Nat.add(B, z), C12.ln(V), Nat.add(nfr(n), C12.ln(acc)), VEC(True{}, n, i, p, w, acc)),
      Equal.sym(Nat, Nat.add(Nat.add(B, nfr(n)), C12.ln(acc)), Nat.add(B, Nat.add(nfr(n), C12.ln(acc))), Arr.C4.Nat.add_assoc(B, nfr(n), C12.ln(acc)))))

def VRN(n: Fs.Node, +w: Fs.World, +c: Nat, +b: String, +i: Nat, +p: String, +acc: M.Va, +hn: {M.nget(Fs.nodes(w), i) == n : Fs.Node})
    -> {C12.ln(M.vroot(F1.rv_lk(M.lk_node(n, i), c, b), True{}, w, p, acc)) == Nat.add(kcm(Some{i}, M.nlen(Fs.nodes(w)), Fs.nodes(w)), C12.ln(acc)) : Nat}:
  match n:
    case Fs.NFree{}:
      +N = M.nlen(Fs.nodes(w))
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFree{}, hn) : {C12.ln(acc) == Nat.add(Nat.add(cnt(N, M.subkids(_), Fs.nodes(w)), nfr(_)), C12.ln(acc)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(cnt(N, Nil{}, Fs.nodes(w)), 0n), C12.ln(acc)), C12.ln(acc), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, 0n), C12.ln(acc)), cnt(N, Nil{}, Fs.nodes(w)), 0n, CN0(N, Fs.nodes(w))))
    case Fs.NDir{m, ks}:
      VRH(w, c, b, i, p, acc)
    case Fs.NReg{m, d}:
      VRH(w, c, b, i, p, acc)
    case Fs.NSym{m, t}:
      VRH(w, c, b, i, p, acc)
    case Fs.NFifo{m}:
      VRH(w, c, b, i, p, acc)
    case Fs.NDev{m, x, y, z}:
      VRH(w, c, b, i, p, acc)

def VRK(m: Maybe<&2, Nat>, +w: Fs.World, +c: Nat, +b: String, +p: String, +acc: M.Va)
    -> {C12.ln(M.vroot(F1.rv_lk(M.lk_find(m, Fs.nodes(w)), c, b), True{}, w, p, acc)) == Nat.add(kcm(m, M.nlen(Fs.nodes(w)), Fs.nodes(w)), C12.ln(acc)) : Nat}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      VRN(M.nget(Fs.nodes(w), i), w, c, b, i, p, acc, {==})

# the roots' walk adds each root's kid's part (names good)
def VRC(rs: List<&2, String>, +w: Fs.World, +acc: M.Va, +ha: {acn(rs) == True{} : Bool})
    -> {C12.ln(M.vroots(rs, True{}, w, acc)) == Nat.add(rsum(rs, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), M.nlen(Fs.nodes(w)), Fs.nodes(w)), C12.ln(acc)) : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +ns = Fs.nodes(w)
      +c = Fs.cwd(w)
      +ks = M.kids_of(M.nget(ns, c))
      +N = M.nlen(ns)
      +mb = M.kfind(ks, b)
      +R = M.vroot(M.res(w, c, b, False{}), True{}, w, M.root_path(b), acc)
      +hc = F1.andl(M.cname_ok(b), acn(t), ha)
      +e1 = Equal.trans(Nat, C12.ln(R), C12.ln(M.vroot(F1.rv_lk(M.lk_find(mb, ns), c, b), True{}, w, M.root_path(b), acc)), Nat.add(kcm(mb, N, ns), C12.ln(acc)),
        Equal.cong(M.Rv, Nat, v => C12.ln(M.vroot(v, True{}, w, M.root_path(b), acc)), M.res(w, c, b, False{}), F1.rv_lk(M.lk_find(mb, ns), c, b), F1.RES(w, c, b, hc)),
        VRK(mb, w, c, b, M.root_path(b), acc))
      Equal.trans(Nat, C12.ln(M.vroots(t, True{}, w, R)), Nat.add(rsum(t, ks, N, ns), C12.ln(R)), Nat.add(Nat.add(rsum(t, ks, N, ns), kcm(mb, N, ns)), C12.ln(acc)),
        VRC(t, w, R, F1.andr(M.cname_ok(b), acn(t), ha)),
        Equal.trans(Nat, Nat.add(rsum(t, ks, N, ns), C12.ln(R)), Nat.add(rsum(t, ks, N, ns), Nat.add(kcm(mb, N, ns), C12.ln(acc))), Nat.add(Nat.add(rsum(t, ks, N, ns), kcm(mb, N, ns)), C12.ln(acc)),
          Equal.cong(Nat, Nat, z => Nat.add(rsum(t, ks, N, ns), z), C12.ln(R), Nat.add(kcm(mb, N, ns), C12.ln(acc)), e1),
          Equal.sym(Nat, Nat.add(Nat.add(rsum(t, ks, N, ns), kcm(mb, N, ns)), C12.ln(acc)), Nat.add(rsum(t, ks, N, ns), Nat.add(kcm(mb, N, ns), C12.ln(acc))), Arr.C4.Nat.add_assoc(rsum(t, ks, N, ns), kcm(mb, N, ns), C12.ln(acc)))))

# String.eq is symmetric
def SSY.f(x: Bool, +a: String, +b: String, +hx: {String.eq(b, a) == x : Bool}, +he: {String.eq(a, b) == False{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      +eba = F1.seqs(b, a, hx)
      +h1 = Equal.trans(Bool, False{}, String.eq(a, b), True{}, Equal.sym(Bool, String.eq(a, b), False{}, he),
        Equal.trans(Bool, String.eq(a, b), String.eq(a, a), True{}, Equal.cong(String, Bool, z => String.eq(a, z), b, a, eba), F1.seq(a)))
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h1)

def SSY(e: Bool, +a: String, +b: String, +he: {String.eq(a, b) == e : Bool}) -> {String.eq(b, a) == e : Bool}:
  match e:
    case True{}:
      +eab = F1.seqs(a, b, he)
      %Equal.sym(String, a, b, eab) : {String.eq(b, _) == True{} : Bool}
      F1.seq(b)
    case False{}:
      SSY.f(String.eq(b, a), a, b, {==}, he)

# a name fresh in t: a kid of that name adds nothing to t's sum
def RSF(t: List<&2, String>, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +N: Nat, +ns: List<&2, Fs.Node>, +h: {M.sfresh(t, n) == True{} : Bool})
    -> {rsum(t, Fs.Kid{n, i} <> r, N, ns) == rsum(t, r, N, ns) : Nat}:
  match t:
    case Nil{}:
      {==}
    case Con{+x, +u}:
      +hx = C9.NOTT(String.eq(x, n), F1.andl(Bool.not(String.eq(x, n)), M.sfresh(u, n), h))
      +hnx = SSY(False{}, x, n, hx)
      +ih = RSF(u, n, i, r, N, ns, F1.andr(Bool.not(String.eq(x, n)), M.sfresh(u, n), h))
      %Equal.sym(Bool, String.eq(n, x), False{}, hnx) : {Nat.add(rsum(u, Fs.Kid{n, i} <> r, N, ns), kcm(Bool.pick(Maybe<&2, Nat>, _, Some{i}, M.kfind(r, x)), N, ns)) == rsum(Con{x, u}, r, N, ns) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(z, kcm(M.kfind(r, x), N, ns)), rsum(u, Fs.Kid{n, i} <> r, N, ns), rsum(u, r, N, ns), ih)

def FLT(t: List<&2, String>, +n: String, +h: {M.sfresh(t, n) == True{} : Bool}) -> {filt(t, n) == t : List<&2, String>}:
  match t:
    case Nil{}:
      {==}
    case Con{+x, +u}:
      +hx = C9.NOTT(String.eq(x, n), F1.andl(Bool.not(String.eq(x, n)), M.sfresh(u, n), h))
      +hnx = SSY(False{}, x, n, hx)
      +ih = FLT(u, n, F1.andr(Bool.not(String.eq(x, n)), M.sfresh(u, n), h))
      %Equal.sym(Bool, String.eq(n, x), False{}, hnx) : {Bool.pick(List<&2, String>, _, filt(u, n), x <> filt(u, n)) == Con{x, u} : List<&2, String>}
      Equal.cong(List<&2, String>, List<&2, String>, z => x <> z, filt(u, n), u, ih)

def SFF.c(e: Bool, +x: String, +u: List<&2, String>, +b: String, +n: String, +ha: {Bool.not(String.eq(x, b)) == True{} : Bool}, +ih: {M.sfresh(filt(u, n), b) == True{} : Bool})
    -> {M.sfresh(Bool.pick(List<&2, String>, e, filt(u, n), x <> filt(u, n)), b) == True{} : Bool}:
  match e:
    case True{}:
      ih
    case False{}:
      F11.ANDT(Bool.not(String.eq(x, b)), M.sfresh(filt(u, n), b), ha, ih)

def SFF(t: List<&2, String>, +b: String, +n: String, +h: {M.sfresh(t, b) == True{} : Bool}) -> {M.sfresh(filt(t, n), b) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+x, +u}:
      SFF.c(String.eq(n, x), x, u, b, n, F1.andl(Bool.not(String.eq(x, b)), M.sfresh(u, b), h), SFF(u, b, n, F1.andr(Bool.not(String.eq(x, b)), M.sfresh(u, b), h)))

def RDF.c(e: Bool, +b: String, +t: List<&2, String>, +n: String, +hs: {M.sfresh(t, b) == True{} : Bool}, +ih: {rdist(filt(t, n)) == True{} : Bool})
    -> {rdist(Bool.pick(List<&2, String>, e, filt(t, n), b <> filt(t, n))) == True{} : Bool}:
  match e:
    case True{}:
      ih
    case False{}:
      F11.ANDT(M.sfresh(filt(t, n), b), rdist(filt(t, n)), SFF(t, b, n, hs), ih)

def RDF(rs: List<&2, String>, +n: String, +h: {rdist(rs) == True{} : Bool}) -> {rdist(filt(rs, n)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      RDF.c(String.eq(n, b), b, t, n, F1.andl(M.sfresh(t, b), rdist(t), h), RDF(t, n, F1.andr(M.sfresh(t, b), rdist(t), h)))

def SPLIT.c(e: Bool, +b: String, +t: List<&2, String>, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +N: Nat, +ns: List<&2, Fs.Node>,
    +he: {String.eq(n, b) == e : Bool}, +hs: {M.sfresh(t, b) == True{} : Bool},
    +ih: {Nat.is_lt(rsum(t, Fs.Kid{n, i} <> r, N, ns), 1n+Nat.add(rsum(filt(t, n), r, N, ns), kcm(Some{i}, N, ns))) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(rsum(t, Fs.Kid{n, i} <> r, N, ns), kcm(Bool.pick(Maybe<&2, Nat>, e, Some{i}, M.kfind(r, b)), N, ns)), 1n+Nat.add(rsum(Bool.pick(List<&2, String>, e, filt(t, n), b <> filt(t, n)), r, N, ns), kcm(Some{i}, N, ns))) == True{} : Bool}:
  match e:
    case True{}:
      +KC = kcm(Some{i}, N, ns)
      +enb = F1.seqs(n, b, he)
      +hsn = Equal.trans(Bool, M.sfresh(t, n), M.sfresh(t, b), True{}, Equal.cong(String, Bool, z => M.sfresh(t, z), n, b, enb), hs)
      +X = Nat.add(rsum(t, r, N, ns), KC)
      +eA = Equal.cong(Nat, Nat, z => Nat.add(z, KC), rsum(t, Fs.Kid{n, i} <> r, N, ns), rsum(t, r, N, ns), RSF(t, n, i, r, N, ns, hsn))
      +eB = Equal.cong(List<&2, String>, Nat, z => Nat.add(rsum(z, r, N, ns), KC), t, filt(t, n), Equal.sym(List<&2, String>, filt(t, n), t, FLT(t, n, hsn)))
      Nt.le.rw(Nat.add(rsum(t, Fs.Kid{n, i} <> r, N, ns), KC), X, Nat.add(rsum(filt(t, n), r, N, ns), KC), eA, Nt.le.rwb(X, X, Nat.add(rsum(filt(t, n), r, N, ns), KC), eB, Nt.le.refl(X)))
    case False{}:
      +KC = kcm(Some{i}, N, ns)
      +Kb = kcm(M.kfind(r, b), N, ns)
      +P = rsum(filt(t, n), r, N, ns)
      Nt.le.rwb(Nat.add(rsum(t, Fs.Kid{n, i} <> r, N, ns), Kb), Nat.add(Nat.add(P, KC), Kb), Nat.add(Nat.add(P, Kb), KC), Arr.V.Swap.up(P, KC, Kb),
        Nt.add.le.l(rsum(t, Fs.Kid{n, i} <> r, N, ns), Nat.add(P, KC), Kb, ih))

# distinct names: the kid named n is counted once at most
def SPLIT(rs: List<&2, String>, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +N: Nat, +ns: List<&2, Fs.Node>, +h: {rdist(rs) == True{} : Bool})
    -> {Nat.is_lt(rsum(rs, Fs.Kid{n, i} <> r, N, ns), 1n+Nat.add(rsum(filt(rs, n), r, N, ns), kcm(Some{i}, N, ns))) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      SPLIT.c(String.eq(n, b), b, t, n, i, r, N, ns, {==}, F1.andl(M.sfresh(t, b), rdist(t), h), SPLIT(t, n, i, r, N, ns, F1.andr(M.sfresh(t, b), rdist(t), h)))

def RS0(rs: List<&2, String>, +N: Nat, +ns: List<&2, Fs.Node>) -> {rsum(rs, Nil{}, N, ns) == 0n : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      Equal.trans(Nat, Nat.add(rsum(t, Nil{}, N, ns), 0n), rsum(t, Nil{}, N, ns), 0n, ADD0(rsum(t, Nil{}, N, ns)), RS0(t, N, ns))

# distinct roots' sum below the kids' count at fuel 1 + N
def INJ(ks: List<&2, Fs.Kid>, +rs: List<&2, String>, +N: Nat, +ns: List<&2, Fs.Node>, +h: {rdist(rs) == True{} : Bool})
    -> {Nat.is_lt(rsum(rs, ks, N, ns), 1n+cnt(1n+N, ks, ns)) == True{} : Bool}:
  match ks:
    case Nil{}:
      Nt.le.rw(rsum(rs, Nil{}, N, ns), 0n, 0n, RS0(rs, N, ns), {==})
    case Con{Fs.Kid{+n, +i}, +r}:
      +KC = kcm(Some{i}, N, ns)
      +P = rsum(filt(rs, n), r, N, ns)
      Nt.le.trans(rsum(rs, Fs.Kid{n, i} <> r, N, ns), Nat.add(P, KC), Nat.add(cnt(1n+N, r, ns), KC),
        SPLIT(rs, n, i, r, N, ns, h),
        Nt.add.le.l(P, cnt(1n+N, r, ns), KC, INJ(r, filt(rs, n), N, ns, RDF(rs, n, h))))

def ROA(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(rs, ks) == True{} : Bool}) -> {acn(rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +A = Bool.and(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)))
      +B = Bool.and(M.sfresh(t, r), M.roots_ok(t, ks))
      F11.ANDT(M.cname_ok(r), acn(t), F1.andl(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)), F1.andl(A, B, h)), ROA(t, ks, F1.andr(M.sfresh(t, r), M.roots_ok(t, ks), F1.andr(A, B, h))))

def ROD(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(rs, ks) == True{} : Bool}) -> {rdist(rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +A = Bool.and(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)))
      +B = Bool.and(M.sfresh(t, r), M.roots_ok(t, ks))
      F11.ANDT(M.sfresh(t, r), rdist(t), F1.andl(M.sfresh(t, r), M.roots_ok(t, ks), F1.andr(A, B, h)), ROD(t, ks, F1.andr(M.sfresh(t, r), M.roots_ok(t, ks), F1.andr(A, B, h))))

# The bound
# ---------

# the current directory c's kids' count, the walk's fuel N = nlen
def kk(+w: Fs.World) -> Nat:
  cnt(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w))

# rt_ok's parts used here
def HD(+w: Fs.World, +roots0: List<&2, String>, +hrt: {M.rt_ok(w, roots0) == True{} : Bool}) -> {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +nr = M.nget(ns, Fs.root(w))
  +nc = M.nget(ns, Fs.cwd(w))
  +N = M.nlen(ns)
  +A = Bool.and(M.is_dir(nr), M.is_dir(nc))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(N, M.subkids(nr), ns), M.vfull(N, M.subkids(nc), ns)))
  +RO = M.roots_ok(roots0, M.kids_of(nc))
  +hfs = F1.andl(M.fs_ok(w), M.ids_ok(w), F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), RO, hrt))
  F1.andr(M.is_dir(nr), M.is_dir(nc), F1.andl(A, B, hfs))

def HN(+w: Fs.World, +roots0: List<&2, String>, +hrt: {M.rt_ok(w, roots0) == True{} : Bool}) -> {M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +nr = M.nget(ns, Fs.root(w))
  +nc = M.nget(ns, Fs.cwd(w))
  +N = M.nlen(ns)
  +A = Bool.and(M.is_dir(nr), M.is_dir(nc))
  +V = Bool.and(M.vfull(N, M.subkids(nr), ns), M.vfull(N, M.subkids(nc), ns))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, Fs.root(w)), V)
  +RO = M.roots_ok(roots0, M.kids_of(nc))
  +hfs = F1.andl(M.fs_ok(w), M.ids_ok(w), F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), RO, hrt))
  F1.andr(M.vfull(N, M.subkids(nr), ns), M.vfull(N, M.subkids(nc), ns), F1.andr(M.nodes_ok(ns, ns, 0n, Fs.root(w)), V, F1.andr(A, B, hfs)))

def HRO(+w: Fs.World, +roots0: List<&2, String>, +hrt: {M.rt_ok(w, roots0) == True{} : Bool}) -> {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool}:
  F1.andr(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), hrt)

# RH: the roots' whole walk has at most K entries
def RH(+w: Fs.World, +roots0: List<&2, String>, +hrt: {M.rt_ok(w, roots0) == True{} : Bool})
    -> {Nat.is_lt(C12.ln(M.vroots(roots0, True{}, w, M.Va{[], []})), 1n+kk(w)) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +nc = M.nget(ns, Fs.cwd(w))
  +ks = M.kids_of(nc)
  +N = M.nlen(ns)
  +hro = HRO(w, roots0, hrt)
  +hN = HN(w, roots0, hrt)
  +R = rsum(roots0, ks, N, ns)
  +e1 = Equal.trans(Nat, C12.ln(M.vroots(roots0, True{}, w, M.Va{[], []})), Nat.add(R, 0n), R, VRC(roots0, w, M.Va{[], []}, ROA(roots0, ks, hro)), ADD0(R))
  +e2 = Equal.trans(Nat, cnt(1n+N, ks, ns), cnt(1n+N, M.ksort(ks), ns), cnt(N, M.ksort(ks), ns),
    Equal.sym(Nat, cnt(1n+N, M.ksort(ks), ns), cnt(1n+N, ks, ns), KSORT(N, ks, ns)),
    FI(1n+N, N, M.ksort(ks), ns, FL2.VFU1(N, M.ksort(ks), ns, hN), hN))
  Nt.le.rw(C12.ln(M.vroots(roots0, True{}, w, M.Va{[], []})), R, kk(w), e1, Nt.le.rwb(R, cnt(1n+N, ks, ns), cnt(N, M.ksort(ks), ns), e2, INJ(ks, roots0, N, ns, ROD(roots0, ks, hro))))

# NOC: no model frame holds a kid c (J's CW and rt_ok)
def NOC(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, roots, mfs, va), +hm: {mcs(mfs, Fs.cwd(w)) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match cw:
    case (+eq, +hb):
      +ns = Fs.nodes(w)
      +K = kk(w)
      +V = C4.vks(mfs, w, va)
      +LR = C12.ln(M.vroots(roots, True{}, w, V))
      +RR = C12.ln(M.vroots(roots0, True{}, w, M.Va{[], []}))
      +hmf = F1.andl(C4.mfull(mfs, ns), Bool.and(C7.kbs(mfs, ns, B40), C7.kbr(roots, w, B40)), hb)
      +h1 = LTS(mfs, M.nlen(ns), w, Fs.cwd(w), va, HD(w, roots0, hrt), HN(w, roots0, hrt), hmf, hm)
      +h3 = Nt.le.rw(LR, RR, K, Equal.cong(M.Va, Nat, v => C12.ln(v), M.vroots(roots, True{}, w, V), M.vroots(roots0, True{}, w, M.Va{[], []}), eq), RH(w, roots0, hrt))
      +hKK = Nt.LTLE(K, C12.ln(V), K, h1, Nt.le.trans(C12.ln(V), LR, K, C12.VRS_LE(roots, True{}, w, V), h3))
      Equal.trans(Bool, False{}, Nat.is_lt(K, K), True{}, Equal.sym(Bool, Nat.is_lt(K, K), False{}, LTI(K)), hKK)

def NOCB.c(e: Bool, +w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, roots, mfs, va), +he: {mcs(mfs, Fs.cwd(w)) == e : Bool}) -> {e == False{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, NOC(w, roots0, B40, roots, mfs, va, hrt, cw, he))

def NOCB(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, roots, mfs, va)) -> {mcs(mfs, Fs.cwd(w)) == False{} : Bool}:
  NOCB.c(mcs(mfs, Fs.cwd(w)), w, roots0, B40, roots, mfs, va, hrt, cw, {==})

# NOCP: the pending member (PK's walk part: its frame on top, its entry
# taken) is not c
def NOCP.c(e: Bool, +w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +p: String, +i: Nat, +g: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, +he: {Nat.is_eq(i, Fs.cwd(w)) == e : Bool},
    cw: C7.CW(w, roots0, B40, roots, C4.Mf{String.append(p, "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> mfs, M.vemit(True{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}))) -> {e == False{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      match cw:
        case (+eq, +hb):
          +ns = Fs.nodes(w)
          +c = Fs.cwd(w)
          +N = M.nlen(ns)
          +ei = C10.EQN(i, c, he)
          +Si = M.subkids(M.nget(ns, i))
          +Y = M.vw(g, Si, True{}, w, String.append(p, "/"), M.vemit(True{}, M.nget(ns, i), i, p, w, M.Va{xs, hl}))
          +V = C4.vks(mfs, w, Y)
          +LR = C12.ln(M.vroots(roots, True{}, w, V))
          +RR = C12.ln(M.vroots(roots0, True{}, w, M.Va{[], []}))
          +MF = Bool.and(M.vfull(g, Si, ns), C4.mfull(mfs, ns))
          +hg = F1.andl(M.vfull(g, Si, ns), C4.mfull(mfs, ns), F1.andl(MF, Bool.and(C7.kbs(C4.Mf{String.append(p, "/"), Si, g} <> mfs, ns, B40), C7.kbr(roots, w, B40)), hb))
          +hdi = Equal.trans(Bool, M.is_dir(M.nget(ns, i)), M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Nat, Bool, z => M.is_dir(M.nget(ns, z)), i, c, ei), HD(w, roots0, hrt))
          +hNi = Equal.trans(Bool, M.vfull(N, Si, ns), M.vfull(N, M.subkids(M.nget(ns, c)), ns), True{}, Equal.cong(Nat, Bool, z => M.vfull(N, M.subkids(M.nget(ns, z)), ns), i, c, ei), HN(w, roots0, hrt))
          +Ki = cnt(N, Si, ns)
          +h1 = LTW(g, N, True{}, w, i, String.append(p, "/"), p, M.Va{xs, hl}, hdi, hg, hNi)
          +eK = Equal.cong(Nat, Nat, z => cnt(N, M.subkids(M.nget(ns, z)), ns), c, i, Equal.sym(Nat, i, c, ei))
          +h3 = Nt.le.rw(LR, RR, Ki, Equal.cong(M.Va, Nat, v => C12.ln(v), M.vroots(roots, True{}, w, V), M.vroots(roots0, True{}, w, M.Va{[], []}), eq), Nt.le.rwb(RR, kk(w), Ki, eK, RH(w, roots0, hrt)))
          +h4 = Nt.le.trans(C12.ln(Y), C12.ln(V), Ki, C12.VKS_LE(mfs, w, Y), Nt.le.trans(C12.ln(V), LR, Ki, C12.VRS_LE(roots, True{}, w, V), h3))
          +hKK = Nt.LTLE(Ki, C12.ln(Y), Ki, h1, h4)
          Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Ki, Ki), True{}, Equal.sym(Bool, Nat.is_lt(Ki, Ki), False{}, LTI(Ki)), hKK))

def NOCP(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +p: String, +i: Nat, +g: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool},
    cw: C7.CW(w, roots0, B40, roots, C4.Mf{String.append(p, "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> mfs, M.vemit(True{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}))) -> {Nat.is_eq(i, Fs.cwd(w)) == False{} : Bool}:
  NOCP.c(Nat.is_eq(i, Fs.cwd(w)), w, roots0, B40, roots, mfs, p, i, g, xs, hl, hrt, {==}, cw)
