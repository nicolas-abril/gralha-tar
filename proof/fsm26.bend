# Helpers for the simulation and the top lemma: a symlink's metadata set
# as root is its entry's (XM_SYM); kid list concatenation (kcat, KF_KCAT,
# KCAT_KAPP); the roots' kid list in the extracted current directory is
# the certificate's (RKM_KCAT, RK_SKIP, RK_SELF, RK_NAMES); pair-list
# inclusion (psub) and the certificate moved along it (KREL_TR2: slice,
# image prefix, pair inclusion).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm12.bend as F12
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm15.bend as F15
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm23.bend as F23
import ./fsm24.bend as F24
import ./fsl4.bend as L4
import ../../bend2-libs/proof-kit/array.bend as Arr

# A symlink's metadata
# --------------------

def MS_S(m: Fs.Meta, b: Fs.Meta, +uid: U32, +gid: U32, +hu: {uid == M.m_uid(m) : U32}, +hg: {gid == M.m_gid(m) : U32})
    -> {M.m_sym(M.meta_set(b, True{}, True{}, uid, gid, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))) == M.m_sym(m) : Fs.Meta}:
  match m:
    case Fs.Meta{md, +t, +x, +u, +g}:
      match b:
        case Fs.Meta{bm, bt, bx, bu, bg}:
          Equal.trans(Fs.Meta, Fs.Meta{511, t, x, uid, gid}, Fs.Meta{511, t, x, u, gid}, Fs.Meta{511, t, x, u, g},
            Equal.cong(U32, Fs.Meta, z => Fs.Meta{511, t, x, z, gid}, uid, u, hu),
            Equal.cong(U32, Fs.Meta, z => Fs.Meta{511, t, x, u, z}, gid, g, hg))

# XM_SYM: as root, a symlink's metadata (mode not set) shows as its entry's
def XM_SYM(+W: Fs.World, +m: Fs.Meta, +b: Fs.Meta, +hr: {M.is_root(W) == True{} : Bool},
    +hus: {M.accts_ok(Fs.users(W)) == True{} : Bool}, +hgs: {M.accts_ok(Fs.groups(W)) == True{} : Bool})
    -> {M.m_sym(F4.xm(W, m, M.acct_name(Fs.users(W), M.m_uid(m)), M.acct_name(Fs.groups(W), M.m_gid(m)), False{}, b)) == M.m_sym(m) : Fs.Meta}:
  +X = M.x_uid(W, M.acct_name(Fs.users(W), M.m_uid(m)), m)
  +Y = M.x_gid(W, M.acct_name(Fs.groups(W), M.m_gid(m)), m)
  Equal.trans(Fs.Meta, M.m_sym(M.meta_set(b, M.is_root(W), M.is_root(W), X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))), M.m_sym(M.meta_set(b, True{}, True{}, X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))), M.m_sym(m),
    Equal.cong(Bool, Fs.Meta, z => M.m_sym(M.meta_set(b, z, z, X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))), M.is_root(W), True{}, hr),
    MS_S(m, b, X, Y, F15.AN(Fs.users(W), M.m_uid(m), hus), F15.AN(Fs.groups(W), M.m_gid(m), hgs)))

# Kid lists
# ---------

def kcat(a: List<&2, Fs.Kid>, b: List<&2, Fs.Kid>) -> List<&2, Fs.Kid>:
  match a:
    case Nil{}:
      b
    case Con{h, t}:
      h <> kcat(t, b)

def KCAT_NIL(a: List<&2, Fs.Kid>) -> {kcat(a, []) == a : List<&2, Fs.Kid>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, Fs.Kid>, List<&2, Fs.Kid>, z => h <> z, kcat(t, []), t, KCAT_NIL(t))

def KCAT_KAPP(a: List<&2, Fs.Kid>, +x: Fs.Kid, +b: List<&2, Fs.Kid>) -> {kcat(M.kapp(a, x), b) == kcat(a, x <> b) : List<&2, Fs.Kid>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, Fs.Kid>, List<&2, Fs.Kid>, z => h <> z, kcat(M.kapp(t, x), b), kcat(t, x <> b), KCAT_KAPP(t, x, b))

def NONE_OF(m: Maybe<&2, Nat>, +h: {Maybe.is_none(&2, Nat, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{k}:
      Arr.C1.Bool.clash.ft({Some{k} == None{} : Maybe<&2, Nat>}, h)

def KFK.c(c: Bool, +i: Nat, +A: Maybe<&2, Nat>, +B: Maybe<&2, Nat>, +C: Maybe<&2, Nat>,
    +h: {Bool.pick(Maybe<&2, Nat>, c, Some{i}, A) == None{} : Maybe<&2, Nat>}, ih: @+hA: {A == None{} : Maybe<&2, Nat>} -> {B == C : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, c, Some{i}, B) == C : Maybe<&2, Nat>}:
  match c:
    case True{}:
      F11.MCL({Some{i} == C : Maybe<&2, Nat>}, i, Equal.sym(Maybe<&2, Nat>, Some{i}, None{}, h))
    case False{}:
      ih(h)

# a name missing from a: found in kcat(a, b) as in b
def KF_KCAT(a: List<&2, Fs.Kid>, +b: List<&2, Fs.Kid>, +x: String, +h: {M.kfind(a, x) == None{} : Maybe<&2, Nat>}) -> {M.kfind(kcat(a, b), x) == M.kfind(b, x) : Maybe<&2, Nat>}:
  match a:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KFK.c(String.eq(m, x), i, M.kfind(t, x), M.kfind(kcat(t, b), x), M.kfind(b, x), h, +hA => KF_KCAT(t, b, x, hA))

# The roots' kids
# ---------------

# roots missing from a: their kids in kcat(a, b) are those in b
def RKM_KCAT(roots: List<&2, String>, +a: List<&2, Fs.Kid>, +b: List<&2, Fs.Kid>, +h: {F12.rabs(roots, a) == True{} : Bool}) -> {F23.rk(roots, kcat(a, b)) == F23.rk(roots, b) : List<&2, Fs.Kid>}:
  match roots:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      -L = List<&2, Fs.Kid>
      +h1 = NONE_OF(M.kfind(a, r), F1.andl(Maybe.is_none(&2, Nat, M.kfind(a, r)), F12.rabs(t, a), h))
      +e1 = KF_KCAT(a, b, r, h1)
      Equal.trans(L, F23.rk_c(M.kfind(kcat(a, b), r), r, F23.rk(t, kcat(a, b))), F23.rk_c(M.kfind(b, r), r, F23.rk(t, kcat(a, b))), F23.rk_c(M.kfind(b, r), r, F23.rk(t, b)),
        Equal.cong(Maybe<&2, Nat>, L, z => F23.rk_c(z, r, F23.rk(t, kcat(a, b))), M.kfind(kcat(a, b), r), M.kfind(b, r), e1),
        Equal.cong(L, L, z => F23.rk_c(M.kfind(b, r), r, z), F23.rk(t, kcat(a, b)), F23.rk(t, b), RKM_KCAT(t, a, b, F1.andr(Maybe.is_none(&2, Nat, M.kfind(a, r)), F12.rabs(t, a), h))))

# roots other than b skip a kid named b
def RK_SKIP(roots: List<&2, String>, +b: String, +j: Nat, +y: List<&2, Fs.Kid>, +h: {M.sfresh(roots, b) == True{} : Bool}) -> {F23.rk(roots, Fs.Kid{b, j} <> y) == F23.rk(roots, y) : List<&2, Fs.Kid>}:
  match roots:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      -L = List<&2, Fs.Kid>
      +K = {Fs.Kid{b, j} <> y : List<&2, Fs.Kid>}
      +ne = F14.SEQ_SYM(r, b, F1.nott(String.eq(r, b), F1.andl(Bool.not(String.eq(r, b)), M.sfresh(t, b), h)))
      Equal.trans(L, F23.rk_c(Bool.pick(Maybe<&2, Nat>, String.eq(b, r), Some{j}, M.kfind(y, r)), r, F23.rk(t, K)), F23.rk_c(M.kfind(y, r), r, F23.rk(t, K)), F23.rk_c(M.kfind(y, r), r, F23.rk(t, y)),
        Equal.cong(Bool, L, z => F23.rk_c(Bool.pick(Maybe<&2, Nat>, z, Some{j}, M.kfind(y, r)), r, F23.rk(t, K)), String.eq(b, r), False{}, ne),
        Equal.cong(L, L, z => F23.rk_c(M.kfind(y, r), r, z), F23.rk(t, K), F23.rk(t, y), RK_SKIP(t, b, j, y, F1.andr(Bool.not(String.eq(r, b)), M.sfresh(t, b), h))))

# a kid list with distinct names: its own names pick it whole
def RK_SELF(kt: List<&2, Fs.Kid>, +h: {L4.dst(F24.knm(kt)) == True{} : Bool}) -> {F23.rk(F24.knm(kt), kt) == kt : List<&2, Fs.Kid>}:
  match kt:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+b, +j}, +r}:
      -L = List<&2, Fs.Kid>
      +N = F24.knm(r)
      +K = {Fs.Kid{b, j} <> r : List<&2, Fs.Kid>}
      +hf = F1.andl(M.sfresh(N, b), L4.dst(N), h)
      +hd = F1.andr(M.sfresh(N, b), L4.dst(N), h)
      Equal.trans(L, F23.rk_c(Bool.pick(Maybe<&2, Nat>, String.eq(b, b), Some{j}, M.kfind(r, b)), b, F23.rk(N, K)), F23.rk_c(Some{j}, b, F23.rk(N, K)), K,
        Equal.cong(Bool, L, z => F23.rk_c(Bool.pick(Maybe<&2, Nat>, z, Some{j}, M.kfind(r, b)), b, F23.rk(N, K)), String.eq(b, b), True{}, F1.seq(b)),
        Equal.cong(L, L, z => Fs.Kid{b, j} <> z, F23.rk(N, K), r,
          Equal.trans(L, F23.rk(N, K), F23.rk(N, r), r, RK_SKIP(N, b, j, r, hf), RK_SELF(r, hd))))

def RN.c(m: Maybe<&2, Nat>, +r: String, +rest: List<&2, Fs.Kid>, +t: List<&2, String>, +hs: {Maybe.is_some(&2, Nat, m) == True{} : Bool}, +e: {F24.knm(rest) == t : List<&2, String>})
    -> {F24.knm(F23.rk_c(m, r, rest)) == r <> t : List<&2, String>}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({F24.knm(F23.rk_c(None{}, r, rest)) == r <> t : List<&2, String>}, hs)
    case Some{i}:
      Equal.cong(List<&2, String>, List<&2, String>, z => r <> z, F24.knm(rest), t, e)

# all roots found: the roots' kids carry the roots' names
def RK_NAMES(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(roots, ks) == True{} : Bool}) -> {F24.knm(F23.rk(roots, ks)) == roots : List<&2, String>}:
  match roots:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +A = Bool.and(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)))
      +B = Bool.and(M.sfresh(t, r), M.roots_ok(t, ks))
      RN.c(M.kfind(ks, r), r, F23.rk(t, ks), t, F1.andr(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)), F1.andl(A, B, h)),
        RK_NAMES(t, ks, F1.andr(M.sfresh(t, r), M.roots_ok(t, ks), F1.andr(A, B, h))))

# Pair lists
# ----------

# every pair of a is in b
def psub(a: List<&2, F13.Ip>, +b: List<&2, F13.Ip>) -> Bool:
  match a:
    case Nil{}:
      True{}
    case Con{F13.Ip{+i, +j}, t}:
      Bool.and(F18.pmem(b, i, j), psub(t, b))

def PS.c(c: Bool, +p: Nat, +q: Nat, +i: Nat, +j: Nat, +t: List<&2, F13.Ip>, +b: List<&2, F13.Ip>,
    +hc: {Bool.and(Nat.is_eq(p, i), Nat.is_eq(q, j)) == c : Bool}, +h: {Bool.or(c, F18.pmem(t, i, j)) == True{} : Bool}, +hpq: {F18.pmem(b, p, q) == True{} : Bool},
    ih: @+e: {F18.pmem(t, i, j) == True{} : Bool} -> {F18.pmem(b, i, j) == True{} : Bool}) -> {F18.pmem(b, i, j) == True{} : Bool}:
  match c:
    case True{}:
      +epi = F11.NEQ_S(p, i, F1.andl(Nat.is_eq(p, i), Nat.is_eq(q, j), hc))
      +eqj = F11.NEQ_S(q, j, F1.andr(Nat.is_eq(p, i), Nat.is_eq(q, j), hc))
      Equal.trans(Bool, F18.pmem(b, i, j), F18.pmem(b, p, q), True{},
        Equal.trans(Bool, F18.pmem(b, i, j), F18.pmem(b, p, j), F18.pmem(b, p, q),
          Equal.cong(Nat, Bool, z => F18.pmem(b, z, j), i, p, Equal.sym(Nat, p, i, epi)),
          Equal.cong(Nat, Bool, z => F18.pmem(b, p, z), j, q, Equal.sym(Nat, q, j, eqj))), hpq)
    case False{}:
      ih(h)

def PMEM_SUB(a: List<&2, F13.Ip>, +b: List<&2, F13.Ip>, +i: Nat, +j: Nat, +hs: {psub(a, b) == True{} : Bool}, +h: {F18.pmem(a, i, j) == True{} : Bool}) -> {F18.pmem(b, i, j) == True{} : Bool}:
  match a:
    case Nil{}:
      Arr.C1.Bool.clash.ft({F18.pmem(b, i, j) == True{} : Bool}, h)
    case Con{F13.Ip{+p, +q}, +t}:
      PS.c(Bool.and(Nat.is_eq(p, i), Nat.is_eq(q, j)), p, q, i, j, t, b, {==}, h, F1.andl(F18.pmem(b, p, q), psub(t, b), hs),
        +e => PMEM_SUB(t, b, i, j, F1.andr(F18.pmem(b, p, q), psub(t, b), hs), e))

def PSUB_WK(a: List<&2, F13.Ip>, +b: List<&2, F13.Ip>, +x: F13.Ip, +h: {psub(a, b) == True{} : Bool}) -> {psub(a, x <> b) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{F13.Ip{+i, +j}, +t}:
      F11.ANDT(F18.pmem(x <> b, i, j), psub(t, x <> b), F18.ORT2(F17.ipe(x, F13.Ip{i, j}), F18.pmem(b, i, j), F1.andl(F18.pmem(b, i, j), psub(t, b), h)),
        PSUB_WK(t, b, x, F1.andr(F18.pmem(b, i, j), psub(t, b), h)))

def PSUB_REFL(a: List<&2, F13.Ip>) -> {psub(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{F13.Ip{+i, +j}, +t}:
      +x = {F13.Ip{i, j} : F13.Ip}
      F11.ANDT(F18.pmem(x <> t, i, j), psub(t, x <> t), F18.ORT(F17.ipe(x, x), F18.pmem(t, i, j), F17.IPE_R(x)), PSUB_WK(t, t, x, PSUB_REFL(t)))

def PSUB_TR(a: List<&2, F13.Ip>, +b: List<&2, F13.Ip>, +c: List<&2, F13.Ip>, +h1: {psub(a, b) == True{} : Bool}, +h2: {psub(b, c) == True{} : Bool}) -> {psub(a, c) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{F13.Ip{+i, +j}, +t}:
      F11.ANDT(F18.pmem(c, i, j), psub(t, c), PMEM_SUB(b, c, i, j, h2, F1.andl(F18.pmem(b, i, j), psub(t, b), h1)),
        PSUB_TR(t, b, c, F1.andr(F18.pmem(b, i, j), psub(t, b), h1), h2))

# The certificate moved: slice kept, image list extended, pairs included
# ---------------------------------------------------------------------

def KD0_TR2(+j: Nat, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +A: Nat, +B: Nat, +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +i: Nat,
    +e: {M.nget(NS2, j) == M.nget(NS, j) : Fs.Node}, +hp: {psub(dp, dp2) == True{} : Bool}, +h: {F18.kd0(j, NS, A, B, dp, i) == True{} : Bool})
    -> {F18.kd0(j, NS2, A, B, dp2, i) == True{} : Bool}:
  +X = M.nget(NS, j)
  +h1 = F1.andl(Bool.and(M.is_dir(X), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(X))), h)
  +h2 = F1.andr(Bool.and(M.is_dir(X), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(X))), h)
  Equal.trans(Bool, F18.kd0(j, NS2, A, B, dp2, i), Bool.and(Bool.and(M.is_dir(X), F18.inr(j, A, B)), Bool.and(F18.pmem(dp2, i, j), F9.ksorted(M.kids_of(X)))), True{},
    Equal.cong(Fs.Node, Bool, z => Bool.and(Bool.and(M.is_dir(z), F18.inr(j, A, B)), Bool.and(F18.pmem(dp2, i, j), F9.ksorted(M.kids_of(z)))), M.nget(NS2, j), X, e),
    F11.ANDT(Bool.and(M.is_dir(X), F18.inr(j, A, B)), Bool.and(F18.pmem(dp2, i, j), F9.ksorted(M.kids_of(X))), h1,
      F11.ANDT(F18.pmem(dp2, i, j), F9.ksorted(M.kids_of(X)), PMEM_SUB(dp, dp2, i, j, hp, F1.andl(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(X)), h2)), F1.andr(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(X)), h2))))

def KT2.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>,
    +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>}, +hi: {F17.ipre(im, im2) == True{} : Bool}, +hp: {psub(dp, dp2) == True{} : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im)) == True{} : Bool},
    ih: @+kt: List<&2, Fs.Kid> -> @+hr: {F18.krel(g, M.subkids(M.nget(ns, i)), kt, ns, NS, im, dp, A, B) == True{} : Bool} -> {F18.krel(g, M.subkids(M.nget(ns, i)), kt, ns, NS2, im2, dp2, A, B) == True{} : Bool})
    -> {Bool.pick(Bool, b, Bool.and(F18.kd0(j, NS2, A, B, dp2, i), F18.krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B)), F18.knd(i, j, ns, im2)) == True{} : Bool}:
  match b:
    case True{}:
      +S = M.subkids(M.nget(ns, i))
      +h0 = F1.andl(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B), h)
      +hr = F1.andr(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B), h)
      +hin = F1.andr(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B), F1.andl(Bool.and(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(M.nget(NS, j)))), h0))
      +e = F17.SL_GET(A, B, NS2, NS, j, hs, F18.INR_LO(j, A, B, hin), F18.INR_HI(j, A, B, hin))
      +ek = Equal.cong(Fs.Node, Bool, z => F18.krel(g, S, M.kids_of(z), ns, NS2, im2, dp2, A, B), M.nget(NS2, j), M.nget(NS, j), e)
      F11.ANDT(F18.kd0(j, NS2, A, B, dp2, i), F18.krel(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B),
        KD0_TR2(j, NS, NS2, A, B, dp, dp2, i, e, hp, h0),
        Equal.trans(Bool, F18.krel(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS2, im2, dp2, A, B), True{}, ek,
          ih(M.kids_of(M.nget(NS, j)), hr)))
    case False{}:
      F18.KND_TR(i, j, ns, im, im2, hi, h)

# KREL_TR2: krel in a world with the same slice [A, B), a longer image
# list and a pair list including the old one
def KREL_TR2(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>}, +hi: {F17.ipre(im, im2) == True{} : Bool}, +hp: {psub(dp, dp2) == True{} : Bool},
    +h: {F18.krel(f, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}) -> {F18.krel(f, ks, kt, ns, NS2, im2, dp2, A, B) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({F18.krel(1n+g, Nil{}, Con{y, r2}, ns, NS2, im2, dp2, A, B) == True{} : Bool}, h)
    case 1n+g, Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({F18.krel(1n+g, Con{x, r}, Nil{}, ns, NS2, im2, dp2, A, B) == True{} : Bool}, h)
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +P1 = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +P2 = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS2, A, B, dp2, i), F18.krel(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B)), F18.knd(i, j, ns, im2))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P1), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P1), F18.krel(1n+g, r, r2, ns, NS, im, dp, A, B), h)
      F11.ANDT(Bool.and(String.eq(n, n2), P2), F18.krel(1n+g, r, r2, ns, NS2, im2, dp2, A, B),
        F11.ANDT(String.eq(n, n2), P2, F1.andl(String.eq(n, n2), P1, ha),
          KT2.k(D, g, i, j, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, F1.andr(String.eq(n, n2), P1, ha),
            +kt => +hr => KREL_TR2(g, S, kt, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, hr))),
        KREL_TR2(1n+g, r, r2, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, hb))
