# The roots as one kid list: vroots is vw over rk(roots, cwd's kids) at
# fuel 1 + nlen (VROOTS_VW: a root's name is a good single name, found
# in the current directory or skipped); fuel for the target walk: a
# certificate one level deeper than a complete source walk makes the
# target walk complete (KREL_VFULL), and the roots' kid list is complete
# when the current directory's walk is (VF_RK).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm7.bend as F7
import ./fsm8.bend as F8
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm20.bend as F20
import ../../bend2-libs/proof-kit/array.bend as Arr

def rk_c(m: Maybe<&2, Nat>, +b: String, +rest: List<&2, Fs.Kid>) -> List<&2, Fs.Kid>:
  match m:
    case None{}:
      rest
    case Some{+i}:
      Fs.Kid{b, i} <> rest

# the roots found in ks, as kids, in the roots' order
def rk(roots: List<&2, String>, +ks: List<&2, Fs.Kid>) -> List<&2, Fs.Kid>:
  match roots:
    case Nil{}:
      []
    case Con{+b, t}:
      rk_c(M.kfind(ks, b), b, rk(t, ks))

# Roots as a kid list
# -------------------

def RV_N(n: Fs.Node, +i: Nat, +cd: Bool, +w: Fs.World, +b: String, +acc: M.Va, +hn: {M.nget(Fs.nodes(w), i) == n : Fs.Node})
    -> {M.vroot(F1.rv_lk(M.lk_node(n, i), Fs.cwd(w), b), cd, w, b, acc) == M.vw(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), cd, w, String.append(b, "/"), M.vemit(cd, M.nget(Fs.nodes(w), i), i, b, w, acc)) : M.Va}:
  match n:
    case Fs.NFree{}:
      +N = M.nlen(Fs.nodes(w))
      +P = String.append(b, "/")
      Equal.sym(M.Va, M.vw(N, M.subkids(M.nget(Fs.nodes(w), i)), cd, w, P, M.vemit(cd, M.nget(Fs.nodes(w), i), i, b, w, acc)), acc,
        Equal.trans(M.Va, M.vw(N, M.subkids(M.nget(Fs.nodes(w), i)), cd, w, P, M.vemit(cd, M.nget(Fs.nodes(w), i), i, b, w, acc)), M.vw(N, M.subkids(Fs.NFree{}), cd, w, P, M.vemit(cd, Fs.NFree{}, i, b, w, acc)), acc,
          Equal.cong(Fs.Node, M.Va, z => M.vw(N, M.subkids(z), cd, w, P, M.vemit(cd, z, i, b, w, acc)), M.nget(Fs.nodes(w), i), Fs.NFree{}, hn),
          F8.VW_NIL(N, cd, w, P, acc)))
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, bk, x, y}:
      {==}

def VR_M(m: Maybe<&2, Nat>, +b: String, +t: List<&2, String>, +cd: Bool, +w: Fs.World, +acc: M.Va,
    ih: @+a: M.Va -> {M.vroots(t, cd, w, a) == M.vw(1n+M.nlen(Fs.nodes(w)), rk(t, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), cd, w, "", a) : M.Va})
    -> {M.vroots(t, cd, w, M.vroot(F1.rv_lk(M.lk_find(m, Fs.nodes(w)), Fs.cwd(w), b), cd, w, b, acc)) == M.vw(1n+M.nlen(Fs.nodes(w)), rk_c(m, b, rk(t, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))))), cd, w, "", acc) : M.Va}:
  match m:
    case None{}:
      ih(acc)
    case Some{+i}:
      +ns = Fs.nodes(w)
      +X = M.vw(M.nlen(ns), M.subkids(M.nget(ns, i)), cd, w, String.append(b, "/"), M.vemit(cd, M.nget(ns, i), i, b, w, acc))
      Equal.trans(M.Va, M.vroots(t, cd, w, M.vroot(F1.rv_lk(M.lk_node(M.nget(ns, i), i), Fs.cwd(w), b), cd, w, b, acc)), M.vroots(t, cd, w, X), M.vw(1n+M.nlen(ns), rk(t, M.kids_of(M.nget(ns, Fs.cwd(w)))), cd, w, "", X),
        Equal.cong(M.Va, M.Va, z => M.vroots(t, cd, w, z), M.vroot(F1.rv_lk(M.lk_node(M.nget(ns, i), i), Fs.cwd(w), b), cd, w, b, acc), X, RV_N(M.nget(ns, i), i, cd, w, b, acc, {==})),
        ih(X))

# VROOTS_VW: the roots' walk is one vw over their kids
def VROOTS_VW(roots: List<&2, String>, +cd: Bool, +w: Fs.World, +acc: M.Va, +h: {F7.all_cn(roots) == True{} : Bool})
    -> {M.vroots(roots, cd, w, acc) == M.vw(1n+M.nlen(Fs.nodes(w)), rk(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), cd, w, "", acc) : M.Va}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +ns = Fs.nodes(w)
      +cw = Fs.cwd(w)
      +hb = F1.andl(M.cname_ok(b), F7.all_cn(t), h)
      +ht = F1.andr(M.cname_ok(b), F7.all_cn(t), h)
      +R = F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(ns, cw)), b), ns), cw, b)
      +e1 = Equal.cong(String, M.Va, z => M.vroots(t, cd, w, M.vroot(M.res(w, cw, b, False{}), cd, w, z, acc)), M.root_path(b), b, F7.RP(b, hb))
      +e2 = Equal.cong(M.Rv, M.Va, z => M.vroots(t, cd, w, M.vroot(z, cd, w, b, acc)), M.res(w, cw, b, False{}), R, F1.RES(w, cw, b, hb))
      Equal.trans(M.Va, M.vroots(t, cd, w, M.vroot(M.res(w, cw, b, False{}), cd, w, M.root_path(b), acc)), M.vroots(t, cd, w, M.vroot(M.res(w, cw, b, False{}), cd, w, b, acc)), M.vw(1n+M.nlen(ns), rk(Con{b, t}, M.kids_of(M.nget(ns, cw))), cd, w, "", acc), e1,
        Equal.trans(M.Va, M.vroots(t, cd, w, M.vroot(M.res(w, cw, b, False{}), cd, w, b, acc)), M.vroots(t, cd, w, M.vroot(R, cd, w, b, acc)), M.vw(1n+M.nlen(ns), rk(Con{b, t}, M.kids_of(M.nget(ns, cw))), cd, w, "", acc), e2,
          VR_M(M.kfind(M.kids_of(M.nget(ns, cw)), b), b, t, cd, w, acc, +a => VROOTS_VW(t, cd, w, a, ht))))

# Complete walks
# --------------

def SWAP(x: Bool, y: Bool, +z: Bool) -> {Bool.and(x, Bool.and(y, z)) == Bool.and(y, Bool.and(x, z)) : Bool}:
  match x, y:
    case True{}, True{}:
      {==}
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      {==}

def VK.c(c: Bool, +g: Nat, +n: String, +i: Nat, +hn: String, +hi: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +ih: {M.vfull(1n+g, M.kins(Fs.Kid{n, i}, t), ns) == Bool.and(M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(1n+g, t, ns)) : Bool})
    -> {M.vfull(1n+g, Bool.pick(List<&2, Fs.Kid>, c, Fs.Kid{n, i} <> (Fs.Kid{hn, hi} <> t), Fs.Kid{hn, hi} <> M.kins(Fs.Kid{n, i}, t)), ns) == Bool.and(M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(1n+g, Fs.Kid{hn, hi} <> t, ns)) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      +A = M.vfull(g, M.subkids(M.nget(ns, i)), ns)
      +H = M.vfull(g, M.subkids(M.nget(ns, hi)), ns)
      Equal.trans(Bool, Bool.and(H, M.vfull(1n+g, M.kins(Fs.Kid{n, i}, t), ns)), Bool.and(H, Bool.and(A, M.vfull(1n+g, t, ns))), Bool.and(A, Bool.and(H, M.vfull(1n+g, t, ns))),
        Equal.cong(Bool, Bool, z => Bool.and(H, z), M.vfull(1n+g, M.kins(Fs.Kid{n, i}, t), ns), Bool.and(A, M.vfull(1n+g, t, ns)), ih),
        SWAP(H, A, M.vfull(1n+g, t, ns)))

# inserting a kid adds its walk
def VF_KINS(+g: Nat, +n: String, +i: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>)
    -> {M.vfull(1n+g, M.kins(Fs.Kid{n, i}, xs), ns) == Bool.and(M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(1n+g, xs, ns)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+hn, +hi}, +t}:
      VK.c(M.sle(n, hn), g, n, i, hn, hi, t, ns, VF_KINS(g, n, i, t, ns))

def VF_KSORT(+g: Nat, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> {M.vfull(1n+g, M.ksort(xs), ns) == M.vfull(1n+g, xs, ns) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      Equal.trans(Bool, M.vfull(1n+g, M.kins(Fs.Kid{n, i}, M.ksort(t)), ns), Bool.and(M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(1n+g, M.ksort(t), ns)), M.vfull(1n+g, Con{Fs.Kid{n, i}, t}, ns),
        VF_KINS(g, n, i, M.ksort(t), ns),
        Equal.cong(Bool, Bool, z => Bool.and(M.vfull(g, M.subkids(M.nget(ns, i)), ns), z), M.vfull(1n+g, M.ksort(t), ns), M.vfull(1n+g, t, ns), VF_KSORT(g, t, ns)))

def VFK.c(c: Bool, +j: Nat, +t: List<&2, Fs.Kid>, +b: String, +i: Nat, +g: Nat, +ns: List<&2, Fs.Node>,
    +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{j}, M.kfind(t, b)) == Some{i} : Maybe<&2, Nat>}, +hj: {M.vfull(g, M.subkids(M.nget(ns, j)), ns) == True{} : Bool},
    ih: @+h2: {M.kfind(t, b) == Some{i} : Maybe<&2, Nat>} -> {M.vfull(g, M.subkids(M.nget(ns, i)), ns) == True{} : Bool})
    -> {M.vfull(g, M.subkids(M.nget(ns, i)), ns) == True{} : Bool}:
  match c:
    case True{}:
      Equal.trans(Bool, M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(g, M.subkids(M.nget(ns, j)), ns), True{},
        Equal.cong(Nat, Bool, z => M.vfull(g, M.subkids(M.nget(ns, z)), ns), i, j, Equal.sym(Nat, j, i, F16.SOME_INJ(j, i, hf))), hj)
    case False{}:
      ih(hf)

# a kid found in a complete list has a complete walk one level less
def VF_K(+g: Nat, ks: List<&2, Fs.Kid>, +b: String, +i: Nat, +ns: List<&2, Fs.Node>, +hv: {M.vfull(1n+g, ks, ns) == True{} : Bool}, +hf: {M.kfind(ks, b) == Some{i} : Maybe<&2, Nat>})
    -> {M.vfull(g, M.subkids(M.nget(ns, i)), ns) == True{} : Bool}:
  match ks:
    case Nil{}:
      F11.MCL({M.vfull(g, M.subkids(M.nget(ns, i)), ns) == True{} : Bool}, i, hf)
    case Con{Fs.Kid{+m, +j}, +t}:
      +A = M.vfull(g, M.subkids(M.nget(ns, j)), ns)
      VFK.c(String.eq(m, b), j, t, b, i, g, ns, hf, F1.andl(A, M.vfull(1n+g, t, ns), hv),
        +h2 => VF_K(g, t, b, i, ns, F1.andr(A, M.vfull(1n+g, t, ns), hv), h2))

def VR.c(m: Maybe<&2, Nat>, +g: Nat, +b: String, +ks: List<&2, Fs.Kid>, +r: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +hm: {M.kfind(ks, b) == m : Maybe<&2, Nat>},
    +hv: {M.vfull(1n+g, ks, ns) == True{} : Bool}, +hr: {M.vfull(1n+g, r, ns) == True{} : Bool}) -> {M.vfull(1n+g, rk_c(m, b, r), ns) == True{} : Bool}:
  match m:
    case None{}:
      hr
    case Some{+i}:
      F11.ANDT(M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(1n+g, r, ns), VF_K(g, ks, b, i, ns, hv, hm), hr)

def VF_RK0(+g: Nat, roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +hv: {M.vfull(1n+g, ks, ns) == True{} : Bool}) -> {M.vfull(1n+g, rk(roots, ks), ns) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      VR.c(M.kfind(ks, b), g, b, ks, rk(t, ks), ns, {==}, hv, VF_RK0(g, t, ks, ns, hv))

def ntl(xs: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def NLEN_POS(xs: List<&2, Fs.Node>, +d: Nat, +h: {M.is_dir(M.nget(xs, d)) == True{} : Bool}) -> {M.nlen(xs) == 1n+M.nlen(ntl(xs)) : Nat}:
  match xs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.nlen(Nil{}) == 1n+M.nlen(ntl(Nil{})) : Nat}, h)
    case Con{x, t}:
      {==}

# VF_RK: the roots' kids are complete within nlen levels when the current
# directory's walk is
def VF_RK(roots: List<&2, String>, +ns: List<&2, Fs.Node>, +cw: Nat, +hd: {M.is_dir(M.nget(ns, cw)) == True{} : Bool},
    +hv: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, cw)), ns) == True{} : Bool}) -> {M.vfull(M.nlen(ns), rk(roots, M.kids_of(M.nget(ns, cw))), ns) == True{} : Bool}:
  +g = M.nlen(ntl(ns))
  +ks = M.kids_of(M.nget(ns, cw))
  +e = NLEN_POS(ns, cw, hd)
  +hv1 = Equal.trans(Bool, M.vfull(1n+g, ks, ns), M.vfull(1n+g, M.ksort(ks), ns), True{}, Equal.sym(Bool, M.vfull(1n+g, M.ksort(ks), ns), M.vfull(1n+g, ks, ns), VF_KSORT(g, ks, ns)),
    Equal.trans(Bool, M.vfull(1n+g, M.ksort(ks), ns), M.vfull(M.nlen(ns), M.ksort(ks), ns), True{}, Equal.cong(Nat, Bool, z => M.vfull(z, M.ksort(ks), ns), 1n+g, M.nlen(ns), Equal.sym(Nat, M.nlen(ns), 1n+g, e)), hv))
  Equal.trans(Bool, M.vfull(M.nlen(ns), rk(roots, ks), ns), M.vfull(1n+g, rk(roots, ks), ns), True{},
    Equal.cong(Nat, Bool, z => M.vfull(z, rk(roots, ks), ns), M.nlen(ns), 1n+g, e), VF_RK0(g, roots, ks, ns, hv1))

# A target walk is complete
# -------------------------

def isl(k: Fs.EKind) -> Bool:
  match k:
    case Fs.ELink{t}:
      True{}
    case _:
      False{}

def EK_NL(n: Fs.Node, +hd: {M.is_dir(n) == False{} : Bool}, +hf: {M.is_free(n) == False{} : Bool}) -> {isl(M.ekind(n)) == False{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({isl(M.ekind(Fs.NDir{m, ks})) == False{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({isl(M.ekind(Fs.NFree{})) == False{} : Bool}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

# a node whose kind (directories blanked) is a non-directory's is no directory
def ND_EK(x: Fs.Node, +n: Fs.Node, +he: {M.ekind(F17.nd(x)) == M.ekind(n) : Fs.EKind}, +hd: {M.is_dir(n) == False{} : Bool}, +hf: {M.is_free(n) == False{} : Bool})
    -> {M.is_dir(x) == False{} : Bool}:
  match x:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({M.is_dir(Fs.NDir{m, ks}) == False{} : Bool},
        Equal.trans(Bool, True{}, isl(M.ekind(n)), False{}, Equal.cong(Fs.EKind, Bool, z => isl(z), M.ekind(Fs.NFree{}), M.ekind(n), he), EK_NL(n, hd, hf)))
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def KV.k(D: Bool, +h: Nat, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hD: {M.is_dir(M.nget(ns, i)) == D : Bool}, +he: {F20.imk(im, NS) == F20.imks(im, ns) : List<&2, Fs.EKind>},
    +hP: {Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(1n+h, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im)) == True{} : Bool},
    ih: @+hk2: {F18.krel(1n+h, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B) == True{} : Bool} -> {M.vfull(1n+h, M.kids_of(M.nget(NS, j)), NS) == True{} : Bool})
    -> {M.vfull(1n+h, M.subkids(M.nget(NS, j)), NS) == True{} : Bool}:
  match D:
    case True{}:
      +K = M.kids_of(M.nget(NS, j))
      +h0 = F1.andl(F18.kd0(j, NS, A, B, dp, i), F18.krel(1n+h, M.subkids(M.nget(ns, i)), K, ns, NS, im, dp, A, B), hP)
      +hs = F1.andr(F18.pmem(dp, i, j), F9.ksorted(K), F1.andr(Bool.and(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(K)), h0))
      Equal.trans(Bool, M.vfull(1n+h, M.ksort(K), NS), M.vfull(1n+h, K, NS), True{},
        Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(1n+h, z, NS), M.ksort(K), K, F9.KSORT_ID(K, hs)),
        ih(F1.andr(F18.kd0(j, NS, A, B, dp, i), F18.krel(1n+h, M.subkids(M.nget(ns, i)), K, ns, NS, im, dp, A, B), hP)))
    case False{}:
      +n = M.nget(ns, i)
      +hf = F1.nott(M.is_free(n), F1.andl(Bool.not(M.is_free(n)), F13.meq(F17.ilook(im, i), j), hP))
      +hm = F13.MEQ_S(F17.ilook(im, i), j, F1.andr(Bool.not(M.is_free(n)), F13.meq(F17.ilook(im, i), j), hP))
      +hdj = ND_EK(M.nget(NS, j), n, F20.IMK_EQ(im, NS, ns, i, j, he, hm), hD, hf)
      Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(1n+h, z, NS), M.subkids(M.nget(NS, j)), [], F20.KO_ND(M.nget(NS, j), hdj))

# KREL_VFULL: a certificate one level deeper than a complete source walk
# gives a complete target walk
def KREL_VFULL(g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hk: {F18.krel(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}, +hv: {M.vfull(g, ks, ns) == True{} : Bool},
    +he: {F20.imk(im, NS) == F20.imks(im, ns) : List<&2, Fs.EKind>}) -> {M.vfull(1n+g, kt, NS) == True{} : Bool}:
  match g, ks, kt:
    case g, Nil{}, Nil{}:
      {==}
    case g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({M.vfull(1n+g, Con{y, r2}, NS) == True{} : Bool}, hk)
    case g, Con{x, r}, Nil{}:
      {==}
    case 0n, Con{x, r}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({M.vfull(1n, Con{y, r2}, NS) == True{} : Bool}, hv)
    case 1n+(+h), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(1n+h, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P), F18.krel(2n+h, r, r2, ns, NS, im, dp, A, B), hk)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P), F18.krel(2n+h, r, r2, ns, NS, im, dp, A, B), hk)
      +hv1 = F1.andl(M.vfull(h, S, ns), M.vfull(1n+h, r, ns), hv)
      +hv2 = F1.andr(M.vfull(h, S, ns), M.vfull(1n+h, r, ns), hv)
      F11.ANDT(M.vfull(1n+h, M.subkids(M.nget(NS, j)), NS), M.vfull(2n+h, r2, NS),
        KV.k(M.is_dir(M.nget(ns, i)), h, i, j, ns, NS, im, dp, A, B, {==}, he, F1.andr(String.eq(n, n2), P, ha),
          +hk2 => KREL_VFULL(h, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B, hk2, hv1, he)),
        KREL_VFULL(1n+h, r, r2, ns, NS, im, dp, A, B, hb, hv2, he))
