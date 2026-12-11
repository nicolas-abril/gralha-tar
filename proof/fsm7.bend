# The view's paths, cleaned: a root's path is its name (RP); a path
# built as the view builds it (pre ++ name, pre = path ++ "/") from good
# names cs has the components cs ++ [name] (VP, COMPS_P), and clean gives
# them back (CLEAN_P), their sinit and slast being cs and name.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Lists of names
# --------------

def RVG(cs: List<&2, String>, +b: List<&2, String>, +acc: List<&2, String>) -> {List.reverse.go(&2, String, List.reverse.go(&2, String, cs, b), acc) == List.reverse.go(&2, String, b, M.sapp(cs, acc)) : List<&2, String>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RVG(t, h <> b, acc)

# reversing name <> reverse(cs): cs ++ [name]
def REV2(+cs: List<&2, String>, +n: String) -> {List.reverse(&2, String, n <> List.reverse(&2, String, cs)) == M.sapp(cs, [n]) : List<&2, String>}:
  RVG(cs, [], [n])

def REV_SNOC.g(cs: List<&2, String>, +n: String, +acc: List<&2, String>) -> {List.reverse.go(&2, String, M.sapp(cs, [n]), acc) == n <> List.reverse.go(&2, String, cs, acc) : List<&2, String>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      REV_SNOC.g(t, n, h <> acc)

def REV_SNOC(+cs: List<&2, String>, +n: String) -> {List.reverse(&2, String, M.sapp(cs, [n])) == n <> List.reverse(&2, String, cs) : List<&2, String>}:
  REV_SNOC.g(cs, n, [])

def SINIT_SNOC.c(t: List<&2, String>, +h: String, +n: String) -> {M.sinit(h <> M.sapp(t, [n])) == h <> t : List<&2, String>}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, b}:
      Equal.cong(List<&2, String>, List<&2, String>, z => h <> z, M.sinit(a <> M.sapp(b, [n])), a <> b, SINIT_SNOC.c(b, a, n))

def SINIT_SNOC(cs: List<&2, String>, +n: String) -> {M.sinit(M.sapp(cs, [n])) == cs : List<&2, String>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      SINIT_SNOC.c(t, h, n)

def SLAST_SNOC.c(t: List<&2, String>, +h: String, +n: String) -> {M.slast(h <> M.sapp(t, [n])) == n : String}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, b}:
      SLAST_SNOC.c(b, a, n)

# every name good
def SLAST_SNOC(cs: List<&2, String>, +n: String) -> {M.slast(M.sapp(cs, [n])) == n : String}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      SLAST_SNOC.c(t, h, n)

def all_cn(cs: List<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, t}:
      Bool.and(M.cname_ok(c), all_cn(t))

def ALLC_SNOC(cs: List<&2, String>, +n: String, +h: {all_cn(cs) == True{} : Bool}, +hn: {M.cname_ok(n) == True{} : Bool}) -> {all_cn(M.sapp(cs, [n])) == True{} : Bool}:
  match cs:
    case Nil{}:
      Equal.cong(Bool, Bool, b => Bool.and(b, True{}), M.cname_ok(n), True{}, hn)
    case Con{+c, +t}:
      +hc = F1.andl(M.cname_ok(c), all_cn(t), h)
      Equal.trans(Bool, Bool.and(M.cname_ok(c), all_cn(M.sapp(t, [n]))), Bool.and(True{}, all_cn(M.sapp(t, [n]))), True{},
        Equal.cong(Bool, Bool, b => Bool.and(b, all_cn(M.sapp(t, [n]))), M.cname_ok(c), True{}, hc),
        ALLC_SNOC(t, n, F1.andr(M.cname_ok(c), all_cn(t), h), hn))

def ND_C(+c: String, +t: List<&2, String>, +hd: {M.is_dot(c) == False{} : Bool}) -> {M.no_dots(c <> t) == c <> M.no_dots(t) : List<&2, String>}:
  Equal.cong(Bool, List<&2, String>, b => M.sapp(Bool.pick(List<&2, String>, b, [], [c]), M.no_dots(t)), M.is_dot(c), False{}, hd)

def NODOTS(cs: List<&2, String>, +h: {all_cn(cs) == True{} : Bool}) -> {M.no_dots(cs) == cs : List<&2, String>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +hc = F1.andl(M.cname_ok(c), all_cn(t), h)
      +hd = Nt.ORL(M.is_dot(c), M.is_dotdot(c), F1.cn_dots(c, hc))
      Equal.trans(List<&2, String>, M.no_dots(c <> t), c <> M.no_dots(t), c <> t, ND_C(c, t, hd),
        Equal.cong(List<&2, String>, List<&2, String>, z => c <> z, M.no_dots(t), t, NODOTS(t, F1.andr(M.cname_ok(c), all_cn(t), h))))

def SNOC_NE(cs: List<&2, String>, +n: String) -> {List.is_empty(&2, String, M.sapp(cs, [n])) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# a good name is a safe component (no NUL: cbytes keeps bytes above 0)
def U0(b: Bool, +x: U32, +hb: {U32.is_eq(x, 0) == b : Bool}, +h: {U32.is_lt(0, x) == True{} : Bool}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  match b:
    case True{}:
      +e = Nt.ueq(x, 0, hb)
      Arr.C1.Bool.clash.ft({U32.is_eq(x, 0) == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_lt(0, x), True{}, Equal.cong(U32, Bool, z => U32.is_lt(0, z), 0, x, Equal.sym(U32, x, 0, e)), h))
    case False{}:
      hb

def ANDT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(a, b), Bool.and(True{}, b), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, b), a, True{}, ha), hb)

def CB_NS(s: String, +h: {M.cbytes(s) == True{} : Bool}) -> {M.nslnul(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +A = Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47)))
      +h1 = F1.andl(A, M.cbytes(t), h)
      +ht = F1.andr(A, M.cbytes(t), h)
      +h0 = F1.andl(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47)), h1)
      +hz = F1.andl(U32.is_lt(0, x), U32.is_lt(x, 256), h0)
      +hs = F1.nott(U32.is_eq(x, 47), F1.andr(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47)), h1))
      +ea = Equal.cong(Bool, Bool, b => Bool.and(Bool.not(Bool.or(b, U32.is_eq(x, 47))), M.nslnul(t)), U32.is_eq(x, 0), False{}, U0(U32.is_eq(x, 0), x, {==}, hz))
      +eb = Equal.cong(Bool, Bool, b => Bool.and(Bool.not(Bool.or(False{}, b)), M.nslnul(t)), U32.is_eq(x, 47), False{}, hs)
      Equal.trans(Bool, Bool.and(Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))), M.nslnul(t)), Bool.and(Bool.not(Bool.or(False{}, U32.is_eq(x, 47))), M.nslnul(t)), True{}, ea,
        Equal.trans(Bool, Bool.and(Bool.not(Bool.or(False{}, U32.is_eq(x, 47))), M.nslnul(t)), Bool.and(Bool.not(Bool.or(False{}, False{})), M.nslnul(t)), True{}, eb, CB_NS(t, ht)))

def CN_SAFE(+s: String, +h: {M.cname_ok(s) == True{} : Bool}) -> {M.safe_c(s) == True{} : Bool}:
  +NE = Bool.not(String.is_empty(s))
  +ND = Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s)))
  +ha = F1.andl(Bool.and(NE, M.cbytes(s)), ND, h)
  ANDT(Bool.and(NE, M.nslnul(s)), ND, ANDT(NE, M.nslnul(s), F1.andl(NE, M.cbytes(s), ha), CB_NS(s, F1.andr(NE, M.cbytes(s), ha))), F1.andr(Bool.and(NE, M.cbytes(s)), ND, h))

def ALLS(cs: List<&2, String>, +h: {all_cn(cs) == True{} : Bool}) -> {M.all_safe(cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      ANDT(M.safe_c(c), M.all_safe(t), CN_SAFE(c, F1.andl(M.cname_ok(c), all_cn(t), h)), ALLS(t, F1.andr(M.cname_ok(c), all_cn(t), h)))

# CLEAN_P: a path whose components are good names cs ++ [n]: cleaned, the same
def CLEAN_P(+p: String, +cs: List<&2, String>, +n: String, +hp: {M.comps(p) == M.sapp(cs, [n]) : List<&2, String>}, +h: {all_cn(cs) == True{} : Bool}, +hn: {M.cname_ok(n) == True{} : Bool})
    -> {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}:
  -R = Maybe<&2, List<&2, String>>
  -L = List<&2, String>
  +X = M.sapp(cs, [n])
  +ha = ALLC_SNOC(cs, n, h, hn)
  +hne = Equal.cong(Bool, Bool, b => Bool.not(b), List.is_empty(&2, String, X), False{}, SNOC_NE(cs, n))
  +hok = ANDT(Bool.not(List.is_empty(&2, String, X)), M.all_safe(X), hne, ALLS(X, ha))
  +e1 = Equal.cong(L, R, z => M.clean_go(M.cs_ok(M.no_dots(z)), M.no_dots(z)), M.comps(p), X, hp)
  +e2 = Equal.cong(L, R, z => M.clean_go(M.cs_ok(z), z), M.no_dots(X), X, NODOTS(X, ha))
  +e3 = Equal.cong(Bool, R, b => M.clean_go(b, X), M.cs_ok(X), True{}, hok)
  Equal.trans(R, M.clean(p), M.clean_go(M.cs_ok(M.no_dots(X)), M.no_dots(X)), Some{X}, e1,
  Equal.trans(R, M.clean_go(M.cs_ok(M.no_dots(X)), M.no_dots(X)), M.clean_go(M.cs_ok(X), X), Some{X}, e2, e3))

# Splitting the view's paths
# --------------------------

def SAA(a: String, +b: String, +c: String) -> {String.append(String.append(a, b), c) == String.append(a, String.append(b, c)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      Equal.cong(String, String, z => SCon{h, z}, String.append(String.append(t, b), c), String.append(t, String.append(b, c)), SAA(t, b, c))

# a name without '/' goes onto the current component
def SP_C(s: String, +y: String, +cur: String, +acc: List<&2, String>, +h: {M.cbytes(s) == True{} : Bool}) -> {M.sp(String.append(s, y), cur, acc) == M.sp(y, M.srev(s, cur), acc) : List<&2, String>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(List<&2, String>, M.sp(String.append(t, y), M.sp_cur(U32.is_eq(x, 47), x, cur), M.sp_acc(U32.is_eq(x, 47), cur, acc)), M.sp(String.append(t, y), SCon{Chr{x}, cur}, acc), M.sp(y, M.srev(t, SCon{Chr{x}, cur}), acc),
        Equal.cong(Bool, List<&2, String>, b => M.sp(String.append(t, y), M.sp_cur(b, x, cur), M.sp_acc(b, cur, acc)), U32.is_eq(x, 47), False{}, F1.cb_sl(x, t, h)),
        SP_C(t, y, SCon{Chr{x}, cur}, acc, F1.cb_tl(x, t, h)))

def SRN(s: String, +h: {String.is_empty(s) == False{} : Bool}) -> {String.is_empty(M.srev(s, "")) == False{} : Bool}:
  match s:
    case SNil{}:
      h
    case SCon{+c, +t}:
      F1.srev_ne(t, c, "")

def SRR(+s: String) -> {M.srev(M.srev(s, ""), "") == s : String}:
  Equal.trans(String, M.srev(M.srev(s, ""), ""), String.append(s, ""), s, F1.srev2(s, "", ""), F1.sapp0(s))

# a good name's component, pushed
def PUSHN(+n: String, +acc: List<&2, String>, +hn: {M.cname_ok(n) == True{} : Bool}) -> {M.push(M.srev(n, ""), acc) == n <> acc : List<&2, String>}:
  Equal.trans(List<&2, String>, M.push(M.srev(n, ""), acc), M.srev(M.srev(n, ""), "") <> acc, n <> acc,
    F1.push_ne(M.srev(n, ""), acc, SRN(n, F1.cn_ne(n, hn))),
    Equal.cong(String, List<&2, String>, z => z <> acc, M.srev(M.srev(n, ""), ""), n, SRR(n)))

# pre splits as the components cs, then whatever follows
def VP(+pre: String, +cs: List<&2, String>) -> Type:
  @+x: String -> {M.sp(String.append(pre, x), "", []) == M.sp(x, "", List.reverse(&2, String, cs)) : List<&2, String>}

def VP0() -> VP("", []):
  +x => {==}

def VPS.x(+pre: String, +cs: List<&2, String>, +n: String, +x: String, +hn: {M.cname_ok(n) == True{} : Bool}, hv: VP(pre, cs))
    -> {M.sp(String.append(String.append(String.append(pre, n), "/"), x), "", []) == M.sp(x, "", List.reverse(&2, String, M.sapp(cs, [n]))) : List<&2, String>}:
  -L = List<&2, String>
  +R = List.reverse(&2, String, cs)
  +y = String.append(n, String.append("/", x))
  +e1 = Equal.cong(String, L, z => M.sp(z, "", []), String.append(String.append(String.append(pre, n), "/"), x), String.append(pre, y),
    Equal.trans(String, String.append(String.append(String.append(pre, n), "/"), x), String.append(String.append(pre, n), String.append("/", x)), String.append(pre, y),
      SAA(String.append(pre, n), "/", x), SAA(pre, n, String.append("/", x))))
  +e3 = SP_C(n, String.append("/", x), "", R, F1.cn_cb(n, hn))
  +e4 = Equal.cong(L, L, z => M.sp(x, "", z), M.push(M.srev(n, ""), R), n <> R, PUSHN(n, R, hn))
  +e5 = Equal.cong(L, L, z => M.sp(x, "", z), n <> R, List.reverse(&2, String, M.sapp(cs, [n])), Equal.sym(L, List.reverse(&2, String, M.sapp(cs, [n])), n <> R, REV_SNOC(cs, n)))
  Equal.trans(L, M.sp(String.append(String.append(String.append(pre, n), "/"), x), "", []), M.sp(String.append(pre, y), "", []), M.sp(x, "", List.reverse(&2, String, M.sapp(cs, [n]))), e1,
  Equal.trans(L, M.sp(String.append(pre, y), "", []), M.sp(y, "", R), M.sp(x, "", List.reverse(&2, String, M.sapp(cs, [n]))), hv(y),
  Equal.trans(L, M.sp(y, "", R), M.sp(String.append("/", x), M.srev(n, ""), R), M.sp(x, "", List.reverse(&2, String, M.sapp(cs, [n]))), e3,
  Equal.trans(L, M.sp(x, "", M.push(M.srev(n, ""), R)), M.sp(x, "", n <> R), M.sp(x, "", List.reverse(&2, String, M.sapp(cs, [n]))), e4, e5))))

# VPS: a directory's prefix for its children
def VPS(+pre: String, +cs: List<&2, String>, +n: String, +hn: {M.cname_ok(n) == True{} : Bool}, hv: VP(pre, cs)) -> VP(String.append(String.append(pre, n), "/"), M.sapp(cs, [n])):
  +x => VPS.x(pre, cs, n, x, hn, hv)

# COMPS_P: a child's path, its components
def COMPS_P(+pre: String, +cs: List<&2, String>, +n: String, +hn: {M.cname_ok(n) == True{} : Bool}, hv: VP(pre, cs)) -> {M.comps(String.append(pre, n)) == M.sapp(cs, [n]) : List<&2, String>}:
  -L = List<&2, String>
  +R = List.reverse(&2, String, cs)
  Equal.trans(L, M.sp(String.append(pre, n), "", []), M.sp(n, "", R), M.sapp(cs, [n]), hv(n),
  Equal.trans(L, M.sp(n, "", R), List.reverse(&2, String, M.push(M.srev(n, ""), R)), M.sapp(cs, [n]), F1.sp1(n, "", R, F1.cn_cb(n, hn)),
  Equal.trans(L, List.reverse(&2, String, M.push(M.srev(n, ""), R)), List.reverse(&2, String, n <> R), M.sapp(cs, [n]),
    Equal.cong(L, L, z => List.reverse(&2, String, z), M.push(M.srev(n, ""), R), n <> R, PUSHN(n, R, hn)), REV2(cs, n))))

# A root's path
# -------------

def DS_ID(s: String, +h: {M.cbytes(s) == True{} : Bool}) -> {M.drop_sl(s) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.cong(Bool, String, b => Bool.pick(String, b, M.drop_sl(t), SCon{Chr{x}, t}), U32.is_eq(x, 47), False{}, F1.cb_sl(x, t, h))

def CB_SREV(s: String, +acc: String, +h: {M.cbytes(s) == True{} : Bool}, +ha: {M.cbytes(acc) == True{} : Bool}) -> {M.cbytes(M.srev(s, acc)) == True{} : Bool}:
  match s:
    case SNil{}:
      ha
    case SCon{Chr{+x}, +t}:
      +hx = F1.andl(Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47))), M.cbytes(t), h)
      CB_SREV(t, SCon{Chr{x}, acc}, F1.cb_tl(x, t, h),
        Equal.trans(Bool, Bool.and(Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47))), M.cbytes(acc)), Bool.and(True{}, M.cbytes(acc)), True{},
          Equal.cong(Bool, Bool, b => Bool.and(b, M.cbytes(acc)), Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47))), True{}, hx), ha))

# RP: a good name's archive path is itself
def RP(+b: String, +h: {M.cname_ok(b) == True{} : Bool}) -> {M.root_path(b) == b : String}:
  +hb = F1.cn_cb(b, h)
  +r = M.srev(b, "")
  +e1 = Equal.cong(String, String, z => Bool.pick(String, String.is_empty(M.drop_sl(M.srev(z, ""))), ".", M.srev(M.drop_sl(M.srev(z, "")), "")), M.drop_sl(b), b, DS_ID(b, hb))
  +e2 = Equal.cong(String, String, z => Bool.pick(String, String.is_empty(z), ".", M.srev(z, "")), M.drop_sl(r), r, DS_ID(r, CB_SREV(b, "", hb, {==})))
  +e3 = Equal.cong(Bool, String, x => Bool.pick(String, x, ".", M.srev(r, "")), String.is_empty(r), False{}, SRN(b, F1.cn_ne(b, h)))
  Equal.trans(String, M.root_path(b), Bool.pick(String, String.is_empty(M.drop_sl(r)), ".", M.srev(M.drop_sl(r), "")), b, e1,
  Equal.trans(String, Bool.pick(String, String.is_empty(M.drop_sl(r)), ".", M.srev(M.drop_sl(r), "")), Bool.pick(String, String.is_empty(r), ".", M.srev(r, "")), b, e2,
  Equal.trans(String, Bool.pick(String, String.is_empty(r), ".", M.srev(r, "")), M.srev(r, ""), b, e3, SRR(b))))

# a root's children's prefix
def VP_ROOT(+b: String, +h: {M.cname_ok(b) == True{} : Bool}) -> VP(String.append(b, "/"), [b]):
  VPS("", [], b, h, VP0())
