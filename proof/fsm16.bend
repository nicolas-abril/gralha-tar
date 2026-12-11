# Data forms of two linear facts, for the simulation's inductions.
# VPD(pre, cs): the split state after pre is ("", reverse cs), an
# equation (reusable at every step), giving fsm7's VP (VPD_VP) and its
# children's (VPDS). tres(cs, ns, d): the directory cs leads to from d
# (good names, directories), computed; TRES_CPB / CPB_TRES relate it to
# cpb, so it survives growing (TRES_GROW).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm7.bend as F7
import ./fsm11.bend as F11
import ../../bend2-libs/proof-kit/array.bend as Arr

# Split states
# ------------

type Sps is Data:
  Sps{cur: String, acc: List<&2, String>}

def spst(s: String, +cur: String, +acc: List<&2, String>) -> Sps:
  match s:
    case SNil{}:
      Sps{cur, acc}
    case SCon{Chr{+x}, t}:
      spst(t, M.sp_cur(U32.is_eq(x, 47), x, cur), M.sp_acc(U32.is_eq(x, 47), cur, acc))

def spst2(st: Sps, +b: String) -> Sps:
  match st:
    case Sps{c, a}:
      spst(b, c, a)

def sp_of(st: Sps, +x: String) -> List<&2, String>:
  match st:
    case Sps{c, a}:
      M.sp(x, c, a)

def SP_SPLIT(a: String, +x: String, +cur: String, +acc: List<&2, String>) -> {M.sp(String.append(a, x), cur, acc) == sp_of(spst(a, cur, acc), x) : List<&2, String>}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, +t}:
      SP_SPLIT(t, x, M.sp_cur(U32.is_eq(y, 47), y, cur), M.sp_acc(U32.is_eq(y, 47), cur, acc))

def SPST_APP(a: String, +b: String, +cur: String, +acc: List<&2, String>) -> {spst(String.append(a, b), cur, acc) == spst2(spst(a, cur, acc), b) : Sps}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+y}, +t}:
      SPST_APP(t, b, M.sp_cur(U32.is_eq(y, 47), y, cur), M.sp_acc(U32.is_eq(y, 47), cur, acc))

def SPST_C(s: String, +cur: String, +acc: List<&2, String>, +h: {M.cbytes(s) == True{} : Bool}) -> {spst(s, cur, acc) == Sps{M.srev(s, cur), acc} : Sps}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(Sps, spst(t, M.sp_cur(U32.is_eq(x, 47), x, cur), M.sp_acc(U32.is_eq(x, 47), cur, acc)), spst(t, SCon{Chr{x}, cur}, acc), Sps{M.srev(t, SCon{Chr{x}, cur}), acc},
        Equal.cong(Bool, Sps, b => spst(t, M.sp_cur(b, x, cur), M.sp_acc(b, cur, acc)), U32.is_eq(x, 47), False{}, F1.cb_sl(x, t, h)),
        SPST_C(t, SCon{Chr{x}, cur}, acc, F1.cb_tl(x, t, h)))

# pre splits as cs, as an equation
def VPD(+pre: String, +cs: List<&2, String>) -> Type:
  {spst(pre, "", []) == Sps{"", List.reverse(&2, String, cs)} : Sps}

def VPD0() -> VPD("", []):
  {==}

def VPD_VP(+pre: String, +cs: List<&2, String>, +h: {spst(pre, "", []) == Sps{"", List.reverse(&2, String, cs)} : Sps}) -> F7.VP(pre, cs):
  +x => Equal.trans(List<&2, String>, M.sp(String.append(pre, x), "", []), sp_of(spst(pre, "", []), x), M.sp(x, "", List.reverse(&2, String, cs)),
    SP_SPLIT(pre, x, "", []),
    Equal.cong(Sps, List<&2, String>, st => sp_of(st, x), spst(pre, "", []), Sps{"", List.reverse(&2, String, cs)}, h))

# VPDS: a directory's prefix for its children
def VPDS(+pre: String, +cs: List<&2, String>, +n: String, +hn: {M.cname_ok(n) == True{} : Bool}, +h: {spst(pre, "", []) == Sps{"", List.reverse(&2, String, cs)} : Sps})
    -> VPD(String.append(String.append(pre, n), "/"), M.sapp(cs, [n])):
  -L = List<&2, String>
  +R = List.reverse(&2, String, cs)
  +pn = String.append(pre, n)
  +e01 = SPST_APP(pn, "/", "", [])
  +e12 = Equal.cong(Sps, Sps, z => spst2(z, "/"), spst(pn, "", []), spst2(spst(pre, "", []), n), SPST_APP(pre, n, "", []))
  +e23 = Equal.cong(Sps, Sps, z => spst2(spst2(z, n), "/"), spst(pre, "", []), Sps{"", R}, h)
  +e34 = Equal.cong(Sps, Sps, z => spst2(z, "/"), spst(n, "", R), Sps{M.srev(n, ""), R}, SPST_C(n, "", R, F1.cn_cb(n, hn)))
  +e45 = Equal.cong(L, Sps, z => Sps{"", z}, M.push(M.srev(n, ""), R), n <> R, F7.PUSHN(n, R, hn))
  +e56 = Equal.cong(L, Sps, z => Sps{"", z}, n <> R, List.reverse(&2, String, M.sapp(cs, [n])), Equal.sym(L, List.reverse(&2, String, M.sapp(cs, [n])), n <> R, F7.REV_SNOC(cs, n)))
  Equal.trans(Sps, spst(String.append(pn, "/"), "", []), spst2(spst(pn, "", []), "/"), Sps{"", List.reverse(&2, String, M.sapp(cs, [n]))}, e01,
  Equal.trans(Sps, spst2(spst(pn, "", []), "/"), spst2(spst2(spst(pre, "", []), n), "/"), Sps{"", List.reverse(&2, String, M.sapp(cs, [n]))}, e12,
  Equal.trans(Sps, spst2(spst2(spst(pre, "", []), n), "/"), spst2(spst(n, "", R), "/"), Sps{"", List.reverse(&2, String, M.sapp(cs, [n]))}, e23,
  Equal.trans(Sps, spst2(spst(n, "", R), "/"), Sps{"", M.push(M.srev(n, ""), R)}, Sps{"", List.reverse(&2, String, M.sapp(cs, [n]))}, e34,
  Equal.trans(Sps, Sps{"", M.push(M.srev(n, ""), R)}, Sps{"", n <> R}, Sps{"", List.reverse(&2, String, M.sapp(cs, [n]))}, e45, e56)))))

# Computed paths
# --------------

def tres(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat) -> Maybe<&2, Nat>:
  match cs:
    case Nil{}:
      Some{d}
    case Con{+c, t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      Bool.pick(Maybe<&2, Nat>, Bool.and(Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c)), M.is_dir(M.nget(ns, M.mdef(K, 0n)))), tres(t, ns, M.mdef(K, 0n)), None{})

def SOME_INJ(+a: Nat, +b: Nat, +h: {Some{a} == Some{b} : Maybe<&2, Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, z => M.mdef(z, 0n), Some{a}, Some{b}, h)

def TC.c(b: Bool, +A: Bool, +D: Bool, +t: List<&2, String>, +ns: List<&2, Fs.Node>, +I: Nat, +e: Nat, +P: Bool,
    +hb: {Bool.and(A, D) == b : Bool}, +hP: {P == Bool.and(A, Bool.and(D, F11.cpb(t, ns, I, e))) : Bool},
    +h: {Bool.pick(Maybe<&2, Nat>, b, tres(t, ns, I), None{}) == Some{e} : Maybe<&2, Nat>},
    ih: @+hi: {tres(t, ns, I) == Some{e} : Maybe<&2, Nat>} -> {F11.cpb(t, ns, I, e) == True{} : Bool}) -> {P == True{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, P, Bool.and(A, Bool.and(D, F11.cpb(t, ns, I, e))), True{}, hP,
        F11.ANDT(A, Bool.and(D, F11.cpb(t, ns, I, e)), F1.andl(A, D, hb), F11.ANDT(D, F11.cpb(t, ns, I, e), F1.andr(A, D, hb), ih(h))))
    case False{}:
      F11.MCL({P == True{} : Bool}, e, h)

def TRES_CPB(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat, +h: {tres(cs, ns, d) == Some{e} : Maybe<&2, Nat>}) -> {F11.cpb(cs, ns, d, e) == True{} : Bool}:
  match cs:
    case Nil{}:
      Equal.trans(Bool, Nat.is_eq(d, e), Nat.is_eq(e, e), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, e), d, e, SOME_INJ(d, e, h)), F11.NEQ_R(e))
    case Con{+c, +t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      +I = M.mdef(K, 0n)
      +A = Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c))
      +D = M.is_dir(M.nget(ns, I))
      TC.c(Bool.and(A, D), A, D, t, ns, I, e, F11.cpb(Con{c, t}, ns, d, e), {==}, {==}, h, +hi => TRES_CPB(t, ns, I, e, hi))

def CPB_TRES(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat, +h: {F11.cpb(cs, ns, d, e) == True{} : Bool}) -> {tres(cs, ns, d) == Some{e} : Maybe<&2, Nat>}:
  match cs:
    case Nil{}:
      Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, d, e, F11.NEQ_S(d, e, h))
    case Con{+c, +t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      +I = M.mdef(K, 0n)
      +A = Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c))
      +D = M.is_dir(M.nget(ns, I))
      +ha = F1.andl(A, Bool.and(D, F11.cpb(t, ns, I, e)), h)
      +hb = F1.andr(A, Bool.and(D, F11.cpb(t, ns, I, e)), h)
      +had = F11.ANDT(A, D, ha, F1.andl(D, F11.cpb(t, ns, I, e), hb))
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, Bool.and(A, D), tres(t, ns, I), None{}), tres(t, ns, I), Some{e},
        Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, tres(t, ns, I), None{}), Bool.and(A, D), True{}, had),
        CPB_TRES(t, ns, I, e, F1.andr(D, F11.cpb(t, ns, I, e), hb)))

def TRES_GROW(+cs: List<&2, String>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +d: Nat, +e: Nat, +hg: {F11.grows(ns, ns2) == True{} : Bool}, +h: {tres(cs, ns, d) == Some{e} : Maybe<&2, Nat>})
    -> {tres(cs, ns2, d) == Some{e} : Maybe<&2, Nat>}:
  CPB_TRES(cs, ns2, d, e, F11.CPB_GROW(cs, ns, ns2, d, e, hg, TRES_CPB(cs, ns, d, e, h)))
