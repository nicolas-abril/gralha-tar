# Moving the certificate krel (fsm18) for the simulation and the end:
# KREL_WIDEN (to a larger index range [A, B)), KREL_SH (to a world with
# the same directory shapes: krel reads only is_dir and kids_of of the
# target nodes; shl blanks metadata and non-directories), SH_FINW (the
# deferred metadata pass keeps the shapes), and a target directory's names
# are sorted when they are a certificate's of a sorted source (KREL_NAMES,
# KS_NAMES).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm18.bend as F18
import ../../bend2-libs/proof-kit/array.bend as Arr

# Widening
# --------

def NLTW.c(c: Bool, +j: Nat, +A: Nat, +A2: Nat, +hc: {Nat.is_lt(j, A2) == c : Bool}, +ha: {Nat.is_lt(A, A2) == False{} : Bool}, +hj: {Nat.is_lt(j, A) == False{} : Bool})
    -> {Bool.not(c) == True{} : Bool}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.not(True{}) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(j, A), False{}, Equal.sym(Bool, Nat.is_lt(j, A), True{}, F3.LT_TR(j, A2, A, hc, ha)), hj))
    case False{}:
      {==}

def INR_W(+j: Nat, +A: Nat, +B: Nat, +A2: Nat, +B2: Nat, +ha: {Nat.is_lt(A, A2) == False{} : Bool}, +hb: {Nat.is_lt(B2, B) == False{} : Bool},
    +h: {F18.inr(j, A, B) == True{} : Bool}) -> {F18.inr(j, A2, B2) == True{} : Bool}:
  F11.ANDT(Bool.not(Nat.is_lt(j, A2)), Nat.is_lt(j, B2), NLTW.c(Nat.is_lt(j, A2), j, A, A2, {==}, ha, F18.INR_LO(j, A, B, h)),
    F3.LT_TR(j, B, B2, F18.INR_HI(j, A, B, h), hb))

def KD0_W(+j: Nat, +NS: List<&2, Fs.Node>, +A: Nat, +B: Nat, +A2: Nat, +B2: Nat, +dp: List<&2, F13.Ip>, +i: Nat,
    +ha: {Nat.is_lt(A, A2) == False{} : Bool}, +hb: {Nat.is_lt(B2, B) == False{} : Bool}, +h: {F18.kd0(j, NS, A, B, dp, i) == True{} : Bool})
    -> {F18.kd0(j, NS, A2, B2, dp, i) == True{} : Bool}:
  +X = M.nget(NS, j)
  +R = Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(X)))
  +h1 = F1.andl(Bool.and(M.is_dir(X), F18.inr(j, A, B)), R, h)
  F11.ANDT(Bool.and(M.is_dir(X), F18.inr(j, A2, B2)), R,
    F11.ANDT(M.is_dir(X), F18.inr(j, A2, B2), F1.andl(M.is_dir(X), F18.inr(j, A, B), h1), INR_W(j, A, B, A2, B2, ha, hb, F1.andr(M.is_dir(X), F18.inr(j, A, B), h1))),
    F1.andr(Bool.and(M.is_dir(X), F18.inr(j, A, B)), R, h))

def KW.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +A2: Nat, +B2: Nat,
    +ha: {Nat.is_lt(A, A2) == False{} : Bool}, +hb: {Nat.is_lt(B2, B) == False{} : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im)) == True{} : Bool},
    ih: @+hr: {F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B) == True{} : Bool} -> {F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A2, B2) == True{} : Bool})
    -> {Bool.pick(Bool, b, Bool.and(F18.kd0(j, NS, A2, B2, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A2, B2)), F18.knd(i, j, ns, im)) == True{} : Bool}:
  match b:
    case True{}:
      +S = M.subkids(M.nget(ns, i))
      +K = M.kids_of(M.nget(NS, j))
      F11.ANDT(F18.kd0(j, NS, A2, B2, dp, i), F18.krel(g, S, K, ns, NS, im, dp, A2, B2),
        KD0_W(j, NS, A, B, A2, B2, dp, i, ha, hb, F1.andl(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, K, ns, NS, im, dp, A, B), h)),
        ih(F1.andr(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, K, ns, NS, im, dp, A, B), h)))
    case False{}:
      h

# KREL_WIDEN: krel holds for a larger range A2 <= A, B <= B2
def KREL_WIDEN(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>,
    +A: Nat, +B: Nat, +A2: Nat, +B2: Nat, +ha: {Nat.is_lt(A, A2) == False{} : Bool}, +hb: {Nat.is_lt(B2, B) == False{} : Bool},
    +h: {F18.krel(f, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}) -> {F18.krel(f, ks, kt, ns, NS, im, dp, A2, B2) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({F18.krel(1n+g, Nil{}, Con{y, r2}, ns, NS, im, dp, A2, B2) == True{} : Bool}, h)
    case 1n+g, Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({F18.krel(1n+g, Con{x, r}, Nil{}, ns, NS, im, dp, A2, B2) == True{} : Bool}, h)
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +K = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +P1 = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, K, ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +P2 = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A2, B2, dp, i), F18.krel(g, S, K, ns, NS, im, dp, A2, B2)), F18.knd(i, j, ns, im))
      +hh = F1.andl(Bool.and(String.eq(n, n2), P1), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      +ht = F1.andr(Bool.and(String.eq(n, n2), P1), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      F11.ANDT(Bool.and(String.eq(n, n2), P2), F18.krel(1n+g, r, r2, ns, NS, im, dp, A2, B2),
        F11.ANDT(String.eq(n, n2), P2, F1.andl(String.eq(n, n2), P1, hh),
          KW.k(D, g, i, j, ns, NS, im, dp, A, B, A2, B2, ha, hb, F1.andr(String.eq(n, n2), P1, hh),
            +hr => KREL_WIDEN(g, S, K, ns, NS, im, dp, A, B, A2, B2, ha, hb, hr))),
        KREL_WIDEN(1n+g, r, r2, ns, NS, im, dp, A, B, A2, B2, ha, hb, ht))

# Shapes
# ------

# a node's shape: a directory's names (metadata blanked); nothing else
def sh(n: Fs.Node) -> Fs.Node:
  match n:
    case Fs.NDir{m, ks}:
      Fs.NDir{M.meta_of(Fs.NFree{}), ks}
    case _:
      Fs.NFree{}

def shl(xs: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      sh(h) <> shl(t)

def SHG(xs: List<&2, Fs.Node>, j: Nat) -> {M.nget(shl(xs), j) == sh(M.nget(xs, j)) : Fs.Node}:
  match xs, j:
    case Nil{}, j:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, t}, 1n+p:
      SHG(t, p)

def SH_D(n: Fs.Node) -> {M.is_dir(sh(n)) == M.is_dir(n) : Bool}:
  match n:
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
    case Fs.NFree{}:
      {==}

def SH_K(n: Fs.Node) -> {M.kids_of(sh(n)) == M.kids_of(n) : List<&2, Fs.Kid>}:
  match n:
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
    case Fs.NFree{}:
      {==}

def SHE(+NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +j: Nat, +e: {shl(NS2) == shl(NS) : List<&2, Fs.Node>}) -> {sh(M.nget(NS2, j)) == sh(M.nget(NS, j)) : Fs.Node}:
  Equal.trans(Fs.Node, sh(M.nget(NS2, j)), M.nget(shl(NS2), j), sh(M.nget(NS, j)), Equal.sym(Fs.Node, M.nget(shl(NS2), j), sh(M.nget(NS2, j)), SHG(NS2, j)),
    Equal.trans(Fs.Node, M.nget(shl(NS2), j), M.nget(shl(NS), j), sh(M.nget(NS, j)), Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, j), shl(NS2), shl(NS), e), SHG(NS, j)))

def SHE_D(+NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +j: Nat, +e: {shl(NS2) == shl(NS) : List<&2, Fs.Node>}) -> {M.is_dir(M.nget(NS2, j)) == M.is_dir(M.nget(NS, j)) : Bool}:
  +a = M.nget(NS2, j)
  +b = M.nget(NS, j)
  Equal.trans(Bool, M.is_dir(a), M.is_dir(sh(a)), M.is_dir(b), Equal.sym(Bool, M.is_dir(sh(a)), M.is_dir(a), SH_D(a)),
    Equal.trans(Bool, M.is_dir(sh(a)), M.is_dir(sh(b)), M.is_dir(b), Equal.cong(Fs.Node, Bool, z => M.is_dir(z), sh(a), sh(b), SHE(NS2, NS, j, e)), SH_D(b)))

def SHE_K(+NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +j: Nat, +e: {shl(NS2) == shl(NS) : List<&2, Fs.Node>}) -> {M.kids_of(M.nget(NS2, j)) == M.kids_of(M.nget(NS, j)) : List<&2, Fs.Kid>}:
  -L = List<&2, Fs.Kid>
  +a = M.nget(NS2, j)
  +b = M.nget(NS, j)
  Equal.trans(L, M.kids_of(a), M.kids_of(sh(a)), M.kids_of(b), Equal.sym(L, M.kids_of(sh(a)), M.kids_of(a), SH_K(a)),
    Equal.trans(L, M.kids_of(sh(a)), M.kids_of(sh(b)), M.kids_of(b), Equal.cong(Fs.Node, L, z => M.kids_of(z), sh(a), sh(b), SHE(NS2, NS, j, e)), SH_K(b)))

def KD0_SH(+j: Nat, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +A: Nat, +B: Nat, +dp: List<&2, F13.Ip>, +i: Nat, +e: {shl(NS2) == shl(NS) : List<&2, Fs.Node>})
    -> {F18.kd0(j, NS2, A, B, dp, i) == F18.kd0(j, NS, A, B, dp, i) : Bool}:
  +a = M.nget(NS2, j)
  +b = M.nget(NS, j)
  Equal.trans(Bool, F18.kd0(j, NS2, A, B, dp, i), Bool.and(Bool.and(M.is_dir(b), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(a)))), F18.kd0(j, NS, A, B, dp, i),
    Equal.cong(Bool, Bool, z => Bool.and(Bool.and(z, F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(a)))), M.is_dir(a), M.is_dir(b), SHE_D(NS2, NS, j, e)),
    Equal.cong(List<&2, Fs.Kid>, Bool, z => Bool.and(Bool.and(M.is_dir(b), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(z))), M.kids_of(a), M.kids_of(b), SHE_K(NS2, NS, j, e)))

# KREL_SH: krel only sees the target's shapes
def KREL_SH(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>,
    +A: Nat, +B: Nat, +e: {shl(NS2) == shl(NS) : List<&2, Fs.Node>})
    -> {F18.krel(f, ks, kt, ns, NS2, im, dp, A, B) == F18.krel(f, ks, kt, ns, NS, im, dp, A, B) : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+g, Con{x, r}, Nil{}:
      {==}
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +K2 = M.kids_of(M.nget(NS2, j))
      +K1 = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +E = String.eq(n, n2)
      +N = F18.knd(i, j, ns, im)
      +d2 = F18.kd0(j, NS2, A, B, dp, i)
      +d1 = F18.kd0(j, NS, A, B, dp, i)
      +X1 = Bool.and(d1, F18.krel(g, S, K1, ns, NS, im, dp, A, B))
      +X2 = Bool.and(d2, F18.krel(g, S, K2, ns, NS2, im, dp, A, B))
      +R2 = F18.krel(1n+g, r, r2, ns, NS2, im, dp, A, B)
      +eX = Equal.trans(Bool, X2, Bool.and(d1, F18.krel(g, S, K2, ns, NS2, im, dp, A, B)), X1,
        Equal.cong(Bool, Bool, z => Bool.and(z, F18.krel(g, S, K2, ns, NS2, im, dp, A, B)), d2, d1, KD0_SH(j, NS2, NS, A, B, dp, i, e)),
        Equal.trans(Bool, Bool.and(d1, F18.krel(g, S, K2, ns, NS2, im, dp, A, B)), Bool.and(d1, F18.krel(g, S, K2, ns, NS, im, dp, A, B)), X1,
          Equal.cong(Bool, Bool, z => Bool.and(d1, z), F18.krel(g, S, K2, ns, NS2, im, dp, A, B), F18.krel(g, S, K2, ns, NS, im, dp, A, B), KREL_SH(g, S, K2, ns, NS2, NS, im, dp, A, B, e)),
          Equal.cong(List<&2, Fs.Kid>, Bool, z => Bool.and(d1, F18.krel(g, S, z, ns, NS, im, dp, A, B)), K2, K1, SHE_K(NS2, NS, j, e))))
      Equal.trans(Bool, Bool.and(Bool.and(E, Bool.pick(Bool, D, X2, N)), R2), Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), R2), Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B)),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.and(E, Bool.pick(Bool, D, z, N)), R2), X2, X1, eX),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), z), R2, F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), KREL_SH(1n+g, r, r2, ns, NS2, NS, im, dp, A, B, e)))

# a node replaced by one of the same shape
def SH_SET(xs: List<&2, Fs.Node>, d: Nat, +n: Fs.Node, +h: {sh(n) == sh(M.nget(xs, d)) : Fs.Node}) -> {shl(M.nset(xs, d, n)) == shl(xs) : List<&2, Fs.Node>}:
  match xs, d:
    case Nil{}, d:
      {==}
    case Con{+x, +t}, 0n:
      Equal.cong(Fs.Node, List<&2, Fs.Node>, z => z <> shl(t), sh(n), sh(x), h)
    case Con{+x, +t}, 1n+p:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => sh(x) <> z, shl(M.nset(t, p, n)), shl(t), SH_SET(t, p, n, h))

def SH_DK(n: Fs.Node, +m: Fs.Meta, +hd: {M.is_dir(n) == True{} : Bool}) -> {sh(Fs.NDir{m, M.kids_of(n)}) == sh(n) : Fs.Node}:
  match n:
    case Fs.NDir{x, ks}:
      {==}
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft({sh(Fs.NDir{m, M.kids_of(Fs.NReg{x, d})}) == sh(Fs.NReg{x, d}) : Fs.Node}, hd)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft({sh(Fs.NDir{m, M.kids_of(Fs.NSym{x, t})}) == sh(Fs.NSym{x, t}) : Fs.Node}, hd)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft({sh(Fs.NDir{m, M.kids_of(Fs.NFifo{x})}) == sh(Fs.NFifo{x}) : Fs.Node}, hd)
    case Fs.NDev{x, b, y, z}:
      Arr.C1.Bool.clash.ft({sh(Fs.NDir{m, M.kids_of(Fs.NDev{x, b, y, z})}) == sh(Fs.NDev{x, b, y, z}) : Fs.Node}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({sh(Fs.NDir{m, M.kids_of(Fs.NFree{})}) == sh(Fs.NFree{}) : Fs.Node}, hd)

def NWN(w: Fs.World, +ns: List<&2, Fs.Node>) -> {Fs.nodes(M.w_nodes(w, ns)) == ns : List<&2, Fs.Node>}:
  match w:
    case Fs.World{o, r, c, us, gs, u, g, k, t}:
      {==}

# every annotated target is a directory
def adir(ans: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>) -> Bool:
  match ans:
    case Nil{}:
      True{}
    case Con{F13.Ip{p, +i}, r}:
      Bool.and(M.is_dir(M.nget(ns, i)), adir(r, ns))

def ADIR_SH(ans: List<&2, F13.Ip>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +e: {shl(NS2) == shl(NS) : List<&2, Fs.Node>}, +h: {adir(ans, NS) == True{} : Bool})
    -> {adir(ans, NS2) == True{} : Bool}:
  match ans:
    case Nil{}:
      {==}
    case Con{F13.Ip{p, +i}, +r}:
      +D = M.is_dir(M.nget(NS, i))
      F11.ANDT(M.is_dir(M.nget(NS2, i)), adir(r, NS2),
        Equal.trans(Bool, M.is_dir(M.nget(NS2, i)), D, True{}, SHE_D(NS2, NS, i, e), F1.andl(D, adir(r, NS), h)),
        ADIR_SH(r, NS2, NS, e, F1.andr(D, adir(r, NS), h)))

def ADIR_DFS(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +cw: Nat, +h: {F13.dfs_ok(dfs, ans, ns, cw) == True{} : Bool}) -> {adir(ans, ns) == True{} : Bool}:
  match dfs, ans:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{a, r}:
      Arr.C1.Bool.clash.ft({adir(Con{a, r}, ns) == True{} : Bool}, h)
    case Con{d, t}, Nil{}:
      {==}
    case Con{M.Df{+cs, m, un, gn}, +t}, Con{F13.Ip{+p, +i}, +r}:
      +A1 = Bool.and(F11.cpb(M.sinit(cs), ns, cw, p), F13.meq(M.kfind(M.kids_of(M.nget(ns, p)), M.slast(cs)), i))
      +A2 = Bool.and(M.is_dir(M.nget(ns, i)), M.cname_ok(M.slast(cs)))
      +h1 = F1.andl(Bool.and(A1, A2), F13.dfs_ok(t, r, ns, cw), h)
      F11.ANDT(M.is_dir(M.nget(ns, i)), adir(r, ns), F1.andl(M.is_dir(M.nget(ns, i)), M.cname_ok(M.slast(cs)), F1.andr(A1, A2, h1)),
        ADIR_DFS(t, r, ns, cw, F1.andr(Bool.and(A1, A2), F13.dfs_ok(t, r, ns, cw), h)))

def SH_FIN1(df: M.Df, an: F13.Ip, +w: Fs.World, +h: {adir(an <> [], Fs.nodes(w)) == True{} : Bool}) -> {shl(Fs.nodes(F13.fin1(df, an, w))) == shl(Fs.nodes(w)) : List<&2, Fs.Node>}:
  match df, an:
    case M.Df{cs, +m, +un, +gn}, F13.Ip{p, +i}:
      -L = List<&2, Fs.Node>
      +ns = Fs.nodes(w)
      +n = {Fs.NDir{F4.xm(w, m, un, gn, True{}, M.meta_of(M.nget(ns, i))), M.kids_of(M.nget(ns, i))} : Fs.Node}
      +hd = F1.andl(M.is_dir(M.nget(ns, i)), True{}, h)
      Equal.trans(L, shl(Fs.nodes(M.w_nodes(w, M.nset(ns, i, n)))), shl(M.nset(ns, i, n)), shl(ns),
        Equal.cong(L, L, z => shl(z), Fs.nodes(M.w_nodes(w, M.nset(ns, i, n))), M.nset(ns, i, n), NWN(w, M.nset(ns, i, n))),
        SH_SET(ns, i, n, SH_DK(M.nget(ns, i), F4.xm(w, m, un, gn, True{}, M.meta_of(M.nget(ns, i))), hd)))

# SH_FINW: the deferred metadata pass keeps every shape
def SH_FINW(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, +w: Fs.World, +h: {adir(ans, Fs.nodes(w)) == True{} : Bool})
    -> {shl(Fs.nodes(F13.finw(dfs, ans, w))) == shl(Fs.nodes(w)) : List<&2, Fs.Node>}:
  match dfs, ans:
    case Nil{}, y:
      {==}
    case Con{d, t}, Nil{}:
      {==}
    case Con{+d, +t}, Con{F13.Ip{+p, +i}, +r}:
      -L = List<&2, Fs.Node>
      +a = {F13.Ip{p, i} : F13.Ip}
      +w1 = F13.fin1(d, a, w)
      +D = M.is_dir(M.nget(Fs.nodes(w), i))
      +e1 = SH_FIN1(d, a, w, F11.ANDT(D, True{}, F1.andl(D, adir(r, Fs.nodes(w)), h), {==}))
      Equal.trans(L, shl(Fs.nodes(F13.finw(t, r, w1))), shl(Fs.nodes(w1)), shl(Fs.nodes(w)),
        SH_FINW(t, r, w1, ADIR_SH(r, Fs.nodes(w1), Fs.nodes(w), e1, F1.andr(D, adir(r, Fs.nodes(w)), h))), e1)

# Names
# -----

def knm(ks: List<&2, Fs.Kid>) -> List<&2, String>:
  match ks:
    case Nil{}:
      []
    case Con{k, t}:
      M.kname(k) <> knm(t)

def sn_hd(t: List<&2, String>, +h: String) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{+a, r}:
      Bool.and(M.sle(h, a), sn_hd(r, a))

def ssorted(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      sn_hd(t, h)

def KSN_HD(t: List<&2, Fs.Kid>, +h: Fs.Kid) -> {F9.ks_hd(t, h) == sn_hd(knm(t), M.kname(h)) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      Equal.cong(Bool, Bool, z => Bool.and(M.sle(M.kname(h), M.kname(a)), z), F9.ks_hd(r, a), sn_hd(knm(r), M.kname(a)), KSN_HD(r, a))

def KSN(xs: List<&2, Fs.Kid>) -> {F9.ksorted(xs) == ssorted(knm(xs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      KSN_HD(t, h)

# a certificate with fuel relates names one to one
def KREL_NAMES(+g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +h: {F18.krel(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}) -> {knm(kt) == knm(ks) : List<&2, String>}:
  match ks, kt:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({knm(Con{y, r2}) == knm(Nil{}) : List<&2, String>}, h)
    case Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({knm(Nil{}) == knm(Con{x, r}) : List<&2, String>}, h)
    case Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      -L = List<&2, String>
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +hh = F1.andl(Bool.and(String.eq(n, n2), P), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      +en = F1.seqs(n, n2, F1.andl(String.eq(n, n2), P, hh))
      Equal.trans(L, n2 <> knm(r2), n <> knm(r2), n <> knm(r),
        Equal.cong(String, L, z => z <> knm(r2), n2, n, Equal.sym(String, n, n2, en)),
        Equal.cong(L, L, z => n <> z, knm(r2), knm(r), KREL_NAMES(g, r, r2, ns, NS, im, dp, A, B, F1.andr(Bool.and(String.eq(n, n2), P), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), h))))

# kids with a sorted list's names are sorted
def KS_NAMES(+ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +e: {knm(kt) == knm(ks) : List<&2, String>}, +h: {F9.ksorted(ks) == True{} : Bool}) -> {F9.ksorted(kt) == True{} : Bool}:
  Equal.trans(Bool, F9.ksorted(kt), ssorted(knm(kt)), True{}, KSN(kt),
    Equal.trans(Bool, ssorted(knm(kt)), ssorted(knm(ks)), True{}, Equal.cong(List<&2, String>, Bool, z => ssorted(z), knm(kt), knm(ks), e),
      Equal.trans(Bool, ssorted(knm(ks)), F9.ksorted(ks), True{}, Equal.sym(Bool, F9.ksorted(ks), ssorted(knm(ks)), KSN(ks)), h)))
