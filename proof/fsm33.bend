# The round trip as root: tar x of the roots' entries into the world with
# the roots removed gives back the roots' trees,
#   rt_ok(w, roots), is_root(w) ->
#   view(fs_apply(entries(w, roots), clear(w, roots)), roots) == expect(w, roots).
# L1 (the counted walk's entries are the plain walk's), the roots as one
# kid list (VROOTS_VW), SIM over it from the cleared world, the deferred
# metadata pass (FIN_ALL, SH_FINW, ND_FINW, FINW_DMK), the target's roots
# are SIM's kids (RKM_KCAT, RK_NAMES, RK_SELF), the target walk complete
# (KREL_VFULL2 + VWF) and the final comparison LS_VIEW.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21a.bend as F21A
import ./fsm21b.bend as F21B
import ./fsm24.bend as F24
import ./fsm25.bend as F25
import ./fsm26.bend as F26
import ./fsm27.bend as F27
import ./fsm28.bend as F28
import ./fsm29.bend as F29
import ./fsm30.bend as F30
import ./fsm31.bend as F31
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# Nat order
# ---------
import ./fsm8.bend as F8
import ./fsm12.bend as F12
import ./fsm15.bend as F15
import ./fsm21.bend as F21
import ./fsm23.bend as F23
import ./fsm32.bend as S
import ./fsl4.bend as L4

# The roots' kid list
# -------------------

def KNF.c(c: Bool, +n: String, +i: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +b: String, +j: Nat, +hc: {String.eq(n, b) == c : Bool},
    +hk: {M.kids_ok(Fs.Kid{n, i} <> t, ns) == True{} : Bool}, +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(t, b)) == Some{j} : Maybe<&2, Nat>},
    ih: @+hk2: {M.kids_ok(t, ns) == True{} : Bool} -> @+e: {M.kfind(t, b) == Some{j} : Maybe<&2, Nat>} -> {M.is_free(M.nget(ns, j)) == False{} : Bool})
    -> {M.is_free(M.nget(ns, j)) == False{} : Bool}:
  match c:
    case True{}:
      +A = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +B = Bool.and(M.kfresh(t, n), M.kids_ok(t, ns))
      Equal.trans(Bool, M.is_free(M.nget(ns, j)), M.is_free(M.nget(ns, i)), False{},
        Equal.cong(Nat, Bool, z => M.is_free(M.nget(ns, z)), j, i, Equal.sym(Nat, i, j, F16.SOME_INJ(i, j, hf))),
        F1.nott(M.is_free(M.nget(ns, i)), F1.andr(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), F1.andl(A, B, hk))))
    case False{}:
      +A = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +B = Bool.and(M.kfresh(t, n), M.kids_ok(t, ns))
      ih(F1.andr(M.kfresh(t, n), M.kids_ok(t, ns), F1.andr(A, B, hk)), hf)

def KF_NF(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +b: String, +j: Nat, +hk: {M.kids_ok(ks, ns) == True{} : Bool}, +hf: {M.kfind(ks, b) == Some{j} : Maybe<&2, Nat>})
    -> {M.is_free(M.nget(ns, j)) == False{} : Bool}:
  match ks:
    case Nil{}:
      F11.MCL({M.is_free(M.nget(ns, j)) == False{} : Bool}, j, hf)
    case Con{Fs.Kid{+n, +i}, +t}:
      KNF.c(String.eq(n, b), n, i, t, ns, b, j, {==}, hk, hf, +hk2 => +e => KF_NF(t, ns, b, j, hk2, e))


def KFR.c(m: Maybe<&2, Nat>, +x: String, +rest: List<&2, Fs.Kid>, +b: String, +hx: {Bool.not(String.eq(x, b)) == True{} : Bool}, +ih: {M.kfresh(rest, b) == True{} : Bool})
    -> {M.kfresh(F23.rk_c(m, x, rest), b) == True{} : Bool}:
  match m:
    case None{}:
      ih
    case Some{+j}:
      F11.ANDT(Bool.not(String.eq(x, b)), M.kfresh(rest, b), hx, ih)

def KFR_RK(t: List<&2, String>, +ks: List<&2, Fs.Kid>, +b: String, +h: {M.sfresh(t, b) == True{} : Bool}) -> {M.kfresh(F23.rk(t, ks), b) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+x, +t2}:
      KFR.c(M.kfind(ks, x), x, F23.rk(t2, ks), b, F1.andl(Bool.not(String.eq(x, b)), M.sfresh(t2, b), h), KFR_RK(t2, ks, b, F1.andr(Bool.not(String.eq(x, b)), M.sfresh(t2, b), h)))

def KOR.c(m: Maybe<&2, Nat>, +b: String, +rest: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +hm: {M.kfind(ks, b) == m : Maybe<&2, Nat>},
    +hsm: {Maybe.is_some(&2, Nat, m) == True{} : Bool}, +hcn: {M.cname_ok(b) == True{} : Bool}, +hfr: {M.kfresh(rest, b) == True{} : Bool},
    +hk: {M.kids_ok(ks, ns) == True{} : Bool}, +ih: {M.kids_ok(rest, ns) == True{} : Bool}) -> {M.kids_ok(F23.rk_c(m, b, rest), ns) == True{} : Bool}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({M.kids_ok(F23.rk_c(None{}, b, rest), ns) == True{} : Bool}, hsm)
    case Some{+j}:
      F11.ANDT(Bool.and(M.cname_ok(b), Bool.not(M.is_free(M.nget(ns, j)))), Bool.and(M.kfresh(rest, b), M.kids_ok(rest, ns)),
        F11.ANDT(M.cname_ok(b), Bool.not(M.is_free(M.nget(ns, j))), hcn, F14.NOTF(M.is_free(M.nget(ns, j)), KF_NF(ks, ns, b, j, hk, hm))),
        F11.ANDT(M.kfresh(rest, b), M.kids_ok(rest, ns), hfr, ih))

# the roots' kids are good kids
def KOK_RK(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +hr: {M.roots_ok(roots, ks) == True{} : Bool}, +hk: {M.kids_ok(ks, ns) == True{} : Bool})
    -> {M.kids_ok(F23.rk(roots, ks), ns) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +A = Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)))
      +B = Bool.and(M.sfresh(t, b), M.roots_ok(t, ks))
      +ha = F1.andl(A, B, hr)
      +hb = F1.andr(A, B, hr)
      KOR.c(M.kfind(ks, b), b, F23.rk(t, ks), ks, ns, {==}, F1.andr(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), ha), F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), ha),
        KFR_RK(t, ks, b, F1.andl(M.sfresh(t, b), M.roots_ok(t, ks), hb)), hk, KOK_RK(t, ks, ns, F1.andr(M.sfresh(t, b), M.roots_ok(t, ks), hb), hk))

def KAB.c(m: Maybe<&2, Nat>, +b: String, +rest: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +hb: {Maybe.is_none(&2, Nat, M.kfind(K, b)) == True{} : Bool},
    +ih: {F28.kabs(rest, K) == True{} : Bool}) -> {F28.kabs(F23.rk_c(m, b, rest), K) == True{} : Bool}:
  match m:
    case None{}:
      ih
    case Some{+j}:
      F11.ANDT(Maybe.is_none(&2, Nat, M.kfind(K, b)), F28.kabs(rest, K), hb, ih)

# the roots' kids miss from the cleared directory
def KABS_RK(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +h: {F12.rabs(roots, K) == True{} : Bool}) -> {F28.kabs(F23.rk(roots, ks), K) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      KAB.c(M.kfind(ks, b), b, F23.rk(t, ks), K, F1.andl(Maybe.is_none(&2, Nat, M.kfind(K, b)), F12.rabs(t, K), h), KABS_RK(t, ks, K, F1.andr(Maybe.is_none(&2, Nat, M.kfind(K, b)), F12.rabs(t, K), h)))

# After the deferred pass
# -----------------------

def HKT_FIN(+hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +N2: List<&2, Fs.Node>, +NSF: List<&2, Fs.Node>, +c0: Nat,
    +e: {F17.ndl(NSF) == F17.ndl(N2) : List<&2, Fs.Node>}, +h: {F28.hok(hl, im, N2, c0) == True{} : Bool})
    -> {F21A.hkt(hl, im, NSF) == F21A.hkt(hl, im, N2) : List<&2, Fs.EKind>}:
  F31.HKT_GROW(hl, im, im, N2, NSF, c0, F17.IPRE_REFL(im),
    Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(N2), F17.ndl(NSF)), F14.ntake(M.nlen(N2), F17.ndl(N2)), F17.ndl(N2),
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => F14.ntake(M.nlen(N2), z), F17.ndl(NSF), F17.ndl(N2), e), F17.NDF_REFL(N2)), h)

def SHL_LEN(xs: List<&2, Fs.Node>) -> {M.nlen(F24.shl(xs)) == M.nlen(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(F24.shl(t)), M.nlen(t), SHL_LEN(t))

def VFULL_SH(+f: Nat, ks: List<&2, Fs.Kid>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +e: {F24.shl(NS2) == F24.shl(NS) : List<&2, Fs.Node>})
    -> {M.vfull(f, ks, NS2) == M.vfull(f, ks, NS) : Bool}:
  match f, ks:
    case f, Nil{}:
      {==}
    case 0n, Con{k, r}:
      {==}
    case 1n+g, Con{Fs.Kid{n, +i}, +r}:
      +S2 = M.ksort(M.kids_of(M.nget(NS2, i)))
      +S = M.ksort(M.kids_of(M.nget(NS, i)))
      +A2 = M.vfull(g, S2, NS2)
      +A = M.vfull(g, S, NS)
      +B2 = M.vfull(1n+g, r, NS2)
      +B = M.vfull(1n+g, r, NS)
      +eA = Equal.trans(Bool, A2, M.vfull(g, S, NS2), A,
        Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(g, M.ksort(z), NS2), M.kids_of(M.nget(NS2, i)), M.kids_of(M.nget(NS, i)), F24.SHE_K(NS2, NS, i, e)),
        VFULL_SH(g, S, NS2, NS, e))
      Equal.trans(Bool, Bool.and(A2, B2), Bool.and(A, B2), Bool.and(A, B), Equal.cong(Bool, Bool, z => Bool.and(z, B2), A2, A, eA),
        Equal.cong(Bool, Bool, z => Bool.and(A, z), B2, B, VFULL_SH(1n+g, r, NS2, NS, e)))

# the deferred pass keeps the world's other fields
def WFLD_FINW(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +r: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +u: U32, +g: U32, +k: U32, +t: U64.U64)
    -> {F13.finw(dfs, ans, Fs.World{NS, r, c, us, gs, u, g, k, t}) == Fs.World{Fs.nodes(F13.finw(dfs, ans, Fs.World{NS, r, c, us, gs, u, g, k, t})), r, c, us, gs, u, g, k, t} : Fs.World}:
  match dfs, ans:
    case Nil{}, y:
      {==}
    case Con{d, t0}, Nil{}:
      {==}
    case Con{M.Df{cs, +m, +un, +gn}, +t0}, Con{F13.Ip{p, +i}, +r0}:
      +W = {Fs.World{NS, r, c, us, gs, u, g, k, t} : Fs.World}
      +X = {Fs.NDir{F4.xm(W, m, un, gn, True{}, M.meta_of(M.nget(NS, i))), M.kids_of(M.nget(NS, i))} : Fs.Node}
      WFLD_FINW(t0, r0, M.nset(NS, i, X), r, c, us, gs, u, g, k, t)

def ADD_SUB(N: Nat, X: Nat, +h: {Nat.is_lt(X, N) == False{} : Bool}) -> {Nat.add(N, Nat.sub(X, N)) == X : Nat}:
  match N, X:
    case 0n, 0n:
      {==}
    case 0n, 1n+x:
      {==}
    case 1n+n, 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+n, Nat.sub(0n, 1n+n)) == 0n : Nat}, h)
    case 1n+n, 1n+x:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(n, Nat.sub(x, n)), x, ADD_SUB(n, x, h))

def FUEL(+N: Nat, +X: Nat, +h: {Nat.is_lt(X, N) == False{} : Bool}) -> {Nat.add(1n+N, Nat.sub(X, N)) == 1n+X : Nat}:
  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(N, Nat.sub(X, N)), X, ADD_SUB(N, X, h))

# A complete target walk (images are non-directories)
# ---------------------------------------------------

def KV2.k(D: Bool, +h: Nat, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hD: {M.is_dir(M.nget(ns, i)) == D : Bool}, +hi: {S.itok(im, NS) == True{} : Bool},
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
      +hm = F13.MEQ_S(F17.ilook(im, i), j, F1.andr(Bool.not(M.is_free(n)), F13.meq(F17.ilook(im, i), j), hP))
      +hnd = S.ITOK_LOOK(im, NS, i, j, hi, hm)
      +hdj = F1.nott(M.is_dir(M.nget(NS, j)), F1.andl(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))), hnd))
      Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(1n+h, z, NS), M.subkids(M.nget(NS, j)), [], F20.KO_ND(M.nget(NS, j), hdj))

def KREL_VFULL2(g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hk: {F18.krel(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}, +hv: {M.vfull(g, ks, ns) == True{} : Bool},
    +hi: {S.itok(im, NS) == True{} : Bool}) -> {M.vfull(1n+g, kt, NS) == True{} : Bool}:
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
      +S0 = M.subkids(M.nget(ns, i))
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(1n+h, S0, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P), F18.krel(2n+h, r, r2, ns, NS, im, dp, A, B), hk)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P), F18.krel(2n+h, r, r2, ns, NS, im, dp, A, B), hk)
      +hv1 = F1.andl(M.vfull(h, S0, ns), M.vfull(1n+h, r, ns), hv)
      +hv2 = F1.andr(M.vfull(h, S0, ns), M.vfull(1n+h, r, ns), hv)
      F11.ANDT(M.vfull(1n+h, M.subkids(M.nget(NS, j)), NS), M.vfull(2n+h, r2, NS),
        KV2.k(M.is_dir(M.nget(ns, i)), h, i, j, ns, NS, im, dp, A, B, {==}, hi, F1.andr(String.eq(n, n2), P, ha),
          +hk2 => KREL_VFULL2(h, S0, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B, hk2, hv1, hi)),
        KREL_VFULL2(1n+h, r, r2, ns, NS, im, dp, A, B, hb, hv2, hi))

def ALLCN_RO(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(rs, ks) == True{} : Bool}) -> {F7.all_cn(rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +A = Bool.and(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)))
      +B = Bool.and(M.sfresh(t, r), M.roots_ok(t, ks))
      F11.ANDT(M.cname_ok(r), F7.all_cn(t), F1.andl(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)), F1.andl(A, B, h)),
        ALLCN_RO(t, ks, F1.andr(M.sfresh(t, r), M.roots_ok(t, ks), F1.andr(A, B, h))))

def FRES_W(+dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +w: Fs.World, +fds: List<&2, M.Fd>, r: F13.FRES(dfs, ans, w, fds))
    -> {M.ps_w(M.x_fin(dfs, M.Ps{w, fds})) == F13.finw(dfs, ans, w) : Fs.World}:
  match r:
    case (+f2, +e):
      Equal.cong(M.Ps, Fs.World, z => M.ps_w(z), M.x_fin(dfs, M.Ps{w, fds}), M.Ps{F13.finw(dfs, ans, w), f2}, e)

# The top lemma
# -------------

def TOP.b(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +cks: List<&2, Fs.Kid>, +NS0: List<&2, Fs.Node>, +dm0: Fs.Meta,
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hdc: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hvc: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool}, +hkc: {M.kids_ok(M.kids_of(M.nget(ns, c)), ns) == True{} : Bool},
    +ecks: {M.kids_of(M.nget(ns, c)) == cks : List<&2, Fs.Kid>},
    +eN0: {M.nlen(NS0) == M.nlen(ns) : Nat},
    +hclr: {M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn} : Fs.World},
    so: S.SO(1n+M.nlen(ns), F23.rk(roots, M.kids_of(M.nget(ns, c))), Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, "", M.Va{[], []},
      M.Xs{M.Ps{M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), []}, []}, rt, c, us, gs, eu, eg, um, tn,
      S.TS{NS0, [], [], [], [], []}, c, F12.krms(roots, cks)))
    -> {M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots)
        == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>}:
  match so:
    case (S.TS{+N2, +D2, +A2, +P2, +Q2, +I2}, (+dm2, (+kt, (a, (+b, (+cc, (+d, (+e, (+f, (+g, (+hs, (+mv, (+gi, (+hE, +hF)))))))))))))):
      -LE = List<&2, Fs.Ent>
      -LK = List<&2, Fs.Kid>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +V0 = {M.Va{[], []} : M.Va}
      +N = M.nlen(ns)
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +K0 = F12.krms(roots, cks)
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      +VS = M.vw(1n+N, ks0, False{}, WW, "", V0)
      +hl = F21A.va_hl(VS)
      +W2 = {Fs.World{N2, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +NSF = Fs.nodes(F13.finw(D2, A2, W2))
      +WFL = {Fs.World{NSF, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +A = M.nlen(NS0)
      +B = M.nlen(N2)
      +hL = S.GI_L(hl, N2, D2, A2, P2, Q2, I2, ns, c, gi)
      +hR = S.GI_R(hl, N2, D2, A2, P2, Q2, I2, ns, c, gi)
      +hok = S.G1(hl, N2, D2, A2, P2, I2, ns, c, hL)
      +hit = S.G3(hl, N2, D2, A2, P2, I2, ns, c, hL)
      +hti = S.G4(hl, N2, D2, A2, P2, I2, ns, c, hL)
      +hdfs = S.G5(N2, D2, A2, P2, ns, c, hR)
      +adir = F24.ADIR_DFS(D2, A2, N2, c, hdfs)
      +hac = ALLCN_RO(roots, M.kids_of(M.nget(ns, c)), hRO)
      +hkd = F12.KOK_KD(cks, ns, Equal.trans(Bool, M.kids_ok(cks, ns), M.kids_ok(M.kids_of(M.nget(ns, c)), ns), True{},
        Equal.cong(LK, Bool, z => M.kids_ok(z, ns), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hkc))
      +hRO2 = Equal.trans(Bool, M.roots_ok(roots, cks), M.roots_ok(roots, M.kids_of(M.nget(ns, c))), True{},
        Equal.cong(LK, Bool, z => M.roots_ok(roots, z), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hRO)
      # the extraction's world
      +x1 = F30.XR_XS(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0), W2, D2, a)
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0)))
      +e1 = Equal.trans(List<&2, Fs.Xe>, M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(M.vroots(roots, False{}, WW, V0)), M.va_xs(VS), L4.L1(roots, WW, h),
        Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), M.vroots(roots, False{}, WW, V0), VS, F23.VROOTS_VW(roots, False{}, WW, V0, hac)))
      +eAp = Equal.trans(Fs.World, M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), M.ps_w(M.xs_fin(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0))), WFL,
        Equal.cong(List<&2, Fs.Xe>, Fs.World, z => M.ps_w(M.xs_fin(M.x_all(List.reverse(&2, Fs.Xe, z), X0))), M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(VS), e1),
        Equal.trans(Fs.World, M.ps_w(M.xs_fin(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0))), M.ps_w(M.xs_fin(M.Xs{M.Ps{W2, F}, D2})), WFL,
          Equal.cong(M.Xs, Fs.World, z => M.ps_w(M.xs_fin(z)), M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0), M.Xs{M.Ps{W2, F}, D2}, x1),
          Equal.trans(Fs.World, M.ps_w(M.x_fin(D2, M.Ps{W2, F})), F13.finw(D2, A2, W2), WFL, FRES_W(D2, A2, W2, F, F13.FIN_ALL(D2, A2, W2, F, hdfs)),
            WFLD_FINW(D2, A2, N2, rt, c, us, gs, eu, eg, um, tn))))
      # the target's roots are SIM's kids
      +shE = F24.SH_FINW(D2, A2, W2, adir)
      +en = Equal.trans(List<&2, String>, F24.knm(kt), F24.knm(ks0), roots, F24.KREL_NAMES(N, ks0, kt, ns, N2, I2, P2, A, B, f), F26.RK_NAMES(roots, M.kids_of(M.nget(ns, c)), hRO))
      +eK = Equal.trans(LK, F23.rk(roots, M.kids_of(M.nget(NSF, c))), F23.rk(roots, F26.kcat(K0, kt)), kt,
        Equal.cong(LK, LK, z => F23.rk(roots, z), M.kids_of(M.nget(NSF, c)), F26.kcat(K0, kt),
          Equal.trans(LK, M.kids_of(M.nget(NSF, c)), M.kids_of(M.nget(N2, c)), F26.kcat(K0, kt), F24.SHE_K(NSF, N2, c, shE),
            Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(N2, c), Fs.NDir{dm2, F26.kcat(K0, kt)}, b))),
        Equal.trans(LK, F23.rk(roots, F26.kcat(K0, kt)), F23.rk(roots, kt), kt, F26.RKM_KCAT(roots, K0, kt, F12.CLEAR_ABS(roots, cks, hkd)),
          Equal.trans(LK, F23.rk(roots, kt), F23.rk(F24.knm(kt), kt), kt, Equal.cong(List<&2, String>, LK, z => F23.rk(z, kt), roots, F24.knm(kt), Equal.sym(List<&2, String>, F24.knm(kt), roots, en)),
            F26.RK_SELF(kt, Equal.trans(Bool, L4.dst(F24.knm(kt)), L4.dst(roots), True{}, Equal.cong(List<&2, String>, Bool, z => L4.dst(z), F24.knm(kt), roots, en), L4.RO_DST(roots, M.kids_of(M.nget(ns, c)), hRO))))))
      # fuel
      +eLF = Equal.trans(Nat, M.nlen(NSF), M.nlen(F24.shl(NSF)), B, Equal.sym(Nat, M.nlen(F24.shl(NSF)), M.nlen(NSF), SHL_LEN(NSF)),
        Equal.trans(Nat, M.nlen(F24.shl(NSF)), M.nlen(F24.shl(N2)), B, Equal.cong(List<&2, Fs.Node>, Nat, z => M.nlen(z), F24.shl(NSF), F24.shl(N2), shE), SHL_LEN(N2)))
      +hge = Equal.trans(Bool, Nat.is_lt(M.nlen(NSF), N), Nat.is_lt(B, A), False{},
        Equal.trans(Bool, Nat.is_lt(M.nlen(NSF), N), Nat.is_lt(B, N), Nat.is_lt(B, A), Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), M.nlen(NSF), B, eLF),
          Equal.cong(Nat, Bool, z => Nat.is_lt(B, z), N, A, Equal.sym(Nat, A, N, eN0))), e)
      +hvf = Equal.trans(Bool, M.vfull(1n+N, kt, NSF), M.vfull(1n+N, kt, N2), True{}, VFULL_SH(1n+N, kt, NSF, N2, shE),
        KREL_VFULL2(N, ks0, kt, ns, N2, I2, P2, A, B, f, F23.VF_RK(roots, ns, c, hdc, hvc), hit))
      +ex = Nat.sub(M.nlen(NSF), N)
      +eF = Equal.trans(M.Va, M.vw(1n+M.nlen(NSF), kt, False{}, WFL, "", V0), M.vw(Nat.add(1n+N, ex), kt, False{}, WFL, "", V0), M.vw(1n+N, kt, False{}, WFL, "", V0),
        Equal.cong(Nat, M.Va, z => M.vw(z, kt, False{}, WFL, "", V0), 1n+M.nlen(NSF), Nat.add(1n+N, ex), Equal.sym(Nat, Nat.add(1n+N, ex), 1n+M.nlen(NSF), FUEL(N, M.nlen(NSF), hge))),
        F8.VWF(1n+N, kt, ex, False{}, WFL, "", V0, hvf))
      # the final comparison
      +LSV = F21.LS_VIEW(1n+N, ks0, kt, WW, WFL, I2, P2, Q2, A, B,
        Equal.trans(Bool, F18.krel(1n+N, ks0, kt, ns, NSF, I2, P2, A, B), F18.krel(1n+N, ks0, kt, ns, N2, I2, P2, A, B), True{}, F24.KREL_SH(1n+N, ks0, kt, ns, NSF, N2, I2, P2, A, B, shE), f),
        Equal.trans(Bool, F21A.kdp(1n+N, ks0, kt, "", ns, NSF, P2, Q2), F21A.kdp(1n+N, ks0, kt, "", ns, N2, P2, Q2), True{}, F21B.KDP_FINW(1n+N, ks0, kt, "", ns, D2, A2, W2, P2, Q2, adir), g),
        Equal.trans(List<&2, Fs.EKind>, F21A.hkt(hl, I2, NSF), F21A.hkt(hl, I2, N2), F21A.hks(hl, ns, us, gs), HKT_FIN(hl, I2, N2, NSF, c, F25.ND_FINW(D2, A2, W2, adir), hok), hE),
        F25.FINW_DMK(D2, A2, P2, Q2, N2, rt, c, us, gs, eu, eg, um, tn, ns, S.G6(N2, D2, A2, P2, ns, c, hR), hF, S.G7(N2, D2, A2, P2, ns, c, hR), adir, S.G8(N2, D2, A2, P2, ns, c, hR), hr, hus, hgs),
        {==}, {==}, hti)
      +vT = M.ents(M.va_xs(M.vw(1n+N, kt, False{}, WFL, "", V0)), [])
      +vS = M.ents(M.va_xs(VS), [])
      +l1 = Equal.trans(LE, M.view(M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), roots), M.view(WFL, roots), vT,
        Equal.cong(Fs.World, LE, z => M.view(z, roots), M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), WFL, eAp),
        Equal.trans(LE, M.view(WFL, roots), M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), F23.rk(roots, M.kids_of(M.nget(NSF, c))), False{}, WFL, "", V0)), []), vT,
          Equal.cong(M.Va, LE, z => M.ents(M.va_xs(z), []), M.vroots(roots, False{}, WFL, V0), M.vw(1n+M.nlen(NSF), F23.rk(roots, M.kids_of(M.nget(NSF, c))), False{}, WFL, "", V0), F23.VROOTS_VW(roots, False{}, WFL, V0, hac)),
          Equal.trans(LE, M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), F23.rk(roots, M.kids_of(M.nget(NSF, c))), False{}, WFL, "", V0)), []), M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), kt, False{}, WFL, "", V0)), []), vT,
            Equal.cong(LK, LE, z => M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), z, False{}, WFL, "", V0)), []), F23.rk(roots, M.kids_of(M.nget(NSF, c))), kt, eK),
            Equal.cong(M.Va, LE, z => M.ents(M.va_xs(z), []), M.vw(1n+M.nlen(NSF), kt, False{}, WFL, "", V0), M.vw(1n+N, kt, False{}, WFL, "", V0), eF))))
      +l2 = Equal.trans(LE, M.expect(WW, roots), M.view(WW, roots), vS,
        Equal.cong(Bool, LE, z => Bool.pick(LE, z, M.view(WW, roots), M.ekx(M.unpriv_ents(M.view(WW, roots), eu, eg, []), M.acct_name(us, eu), M.acct_name(gs, eg))), M.is_root(WW), True{}, hr),
        Equal.cong(M.Va, LE, z => M.ents(M.va_xs(z), []), M.vroots(roots, False{}, WW, V0), VS, F23.VROOTS_VW(roots, False{}, WW, V0, hac)))
      Equal.trans(LE, M.view(M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), roots), vT, M.expect(WW, roots), l1,
        Equal.trans(LE, vT, vS, M.expect(WW, roots), Equal.sym(LE, vS, vT, LSV), Equal.sym(LE, M.expect(WW, roots), vS, l2)))

def NSET_LEN(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node) -> {M.nlen(M.nset(xs, i, n)) == M.nlen(xs) : Nat}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, +t}, 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(M.nset(t, p, n)), M.nlen(t), NSET_LEN(t, p, n))

def NGS(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node, +h: {M.is_dir(M.nget(xs, i)) == True{} : Bool}) -> {M.nget(M.nset(xs, i, n), i) == n : Fs.Node}:
  match xs, i:
    case Nil{}, i:
      Arr.C1.Bool.clash.ft({Fs.NFree{} == n : Fs.Node}, h)
    case Con{h0, t}, 0n:
      {==}
    case Con{h0, t}, 1n+p:
      NGS(t, p, n, h)

def NOK_KIDS(n: Fs.Node, +ns: List<&2, Fs.Node>, +h: {M.node_ok(n, ns) == True{} : Bool}) -> {M.kids_ok(M.kids_of(n), ns) == True{} : Bool}:
  match n:
    case Fs.NDir{+m, +ks}:
      F1.andr(M.meta_ok(m), M.kids_ok(ks, ns), h)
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

def TOP.n(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    nc: Fs.Node, +enc: {M.nget(ns, c) == nc : Fs.Node},
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool},
    +hdc: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hvc: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool})
    -> {M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots)
        == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>}:
  match nc:
    case Fs.NDir{+cm, +cks}:
      -LK = List<&2, Fs.Kid>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +K0 = F12.krms(roots, cks)
      +dm0 = F12.mrms(roots, cm, tn)
      +NS0 = M.nset(ns, c, Fs.NDir{dm0, K0})
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +hclr = F12.CLEAR_W(WW, roots, cm, cks, enc)
      +ecks = Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(ns, c), Fs.NDir{cm, cks}, enc)
      +hkc = NOK_KIDS(M.nget(ns, c), ns, H1.NOK(ns, ns, 0n, rt, c, hno))
      +hkd = F12.KOK_KD(cks, ns, Equal.trans(Bool, M.kids_ok(cks, ns), M.kids_ok(M.kids_of(M.nget(ns, c)), ns), True{},
        Equal.cong(LK, Bool, z => M.kids_ok(z, ns), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hkc))
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      hs = {(Equal.trans(Fs.World, F6.xw(X0), M.clear(WW, roots), Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, {==}, hclr), {==}) : F6.XR(X0, Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, [])}
      so = S.SIM(1n+M.nlen(ns), ks0, WW, rt, "", [], M.Va{[], []}, X0, rt, c, us, gs, eu, eg, um, tn, S.TS{NS0, [], [], [], [], []}, c, dm0, K0,
        hno, {==}, {==}, hr, hus, hgs, KOK_RK(roots, M.kids_of(M.nget(ns, c)), ns, hRO, hkc), {==}, {==}, {==}, NGS(ns, c, Fs.NDir{dm0, K0}, hdc),
        KABS_RK(roots, M.kids_of(M.nget(ns, c)), K0, F12.CLEAR_ABS(roots, cks, hkd)), {==}, {==}, {==}, hs)
      TOP.b(roots, ns, rt, c, us, gs, eu, eg, um, tn, cks, NS0, dm0, h, hr, hus, hgs, hdc, hvc, hRO, hkc, ecks, NSET_LEN(ns, c, Fs.NDir{dm0, K0}), hclr, so)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NReg{m, d}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NReg{m, d}, enc)), hdc))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NSym{m, t}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NSym{m, t}, enc)), hdc))
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFifo{m}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFifo{m}, enc)), hdc))
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NDev{m, b, x, y}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NDev{m, b, x, y}, enc)), hdc))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFree{}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFree{}, enc)), hdc))

# The round trip as root.
def RT_ROOT(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}, +hr: {M.is_root(w) == True{} : Bool})
    -> {M.view(M.fs_apply(M.entries(w, roots), M.clear(w, roots)), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +eu, +eg, +um, +tn}:
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +A = Bool.and(M.fs_ok(WW), M.ids_ok(WW))
      +RO = M.roots_ok(roots, M.kids_of(M.nget(ns, c)))
      +ha = F1.andl(A, RO, h)
      +hRO = F1.andr(A, RO, h)
      +hf = F1.andl(M.fs_ok(WW), M.ids_ok(WW), ha)
      +hi = F1.andr(M.fs_ok(WW), M.ids_ok(WW), ha)
      +D = Bool.and(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)))
      +V = Bool.and(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns))
      +hD = F1.andl(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), V), hf)
      +hNV = F1.andr(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), V), hf)
      +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), V, hNV)
      +hV = F1.andr(M.nodes_ok(ns, ns, 0n, rt), V, hNV)
      TOP.n(roots, ns, rt, c, us, gs, eu, eg, um, tn, M.nget(ns, c), {==}, h, hr,
        F1.andl(M.accts_ok(us), M.accts_ok(gs), hi), F1.andr(M.accts_ok(us), M.accts_ok(gs), hi), hno,
        F1.andr(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)), hD),
        F1.andr(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns), hV), hRO)
