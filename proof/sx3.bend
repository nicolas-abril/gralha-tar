# tar_safe_any on the real machine, layer 3: names. A member's
# components (core.bend's comps: '/'-separated, empty and "." ones
# dropped) are non-empty, hold no '/' and are not "."; when the member is
# not skipped (has_dd: no ".." and no NUL byte, lnil: some component)
# every one is a safe component (M.safe_c) and the list passes M.cs_ok;
# the plan's parents to open (a suffix of the components but the last)
# and its last component are then safe too.
import Base
import ../fsm.bend as M
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./sx1.bend as S
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr

# no '/'
def nsl(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(Bool.not(U32.is_eq(c, 47)), nsl(t))

# a component comps keeps
def cpok(+w: String) -> Bool:
  Bool.and(Bool.not(String.eq(w, "")), Bool.and(Bool.not(String.eq(w, ".")), nsl(w)))

def allp(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      Bool.and(cpok(h), allp(t))

# Bool
# ----

def OR_F1(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def OR_F2(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

def NOTF(b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.not(True{}) == True{} : Bool}, h)
    case False{}:
      {==}

def NOTT(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# Components
# ----------

def NSL_REV(s: String, +acc: String, +hs: {nsl(s) == True{} : Bool}, +ha: {nsl(acc) == True{} : Bool}) -> {nsl(Ustar.srev(s, acc)) == True{} : Bool}:
  match s:
    case SNil{}:
      ha
    case SCon{Chr{+c}, +t}:
      NSL_REV(t, SCon{Chr{c}, acc}, F1.andr(Bool.not(U32.is_eq(c, 47)), nsl(t), hs),
        G.AND(Bool.not(U32.is_eq(c, 47)), nsl(acc), F1.andl(Bool.not(U32.is_eq(c, 47)), nsl(t), hs), ha))

def CPUSH.c(b: Bool, +w: String, +acc: List<&2, String>, +hb: {Bool.or(String.eq(w, ""), String.eq(w, ".")) == b : Bool}, +hw: {nsl(w) == True{} : Bool}, +ha: {allp(acc) == True{} : Bool})
    -> {allp(Bool.pick(List<&2, String>, b, acc, w <> acc)) == True{} : Bool}:
  match b:
    case True{}:
      ha
    case False{}:
      G.AND(cpok(w), allp(acc),
        G.AND(Bool.not(String.eq(w, "")), Bool.and(Bool.not(String.eq(w, ".")), nsl(w)), NOTF(String.eq(w, ""), OR_F1(String.eq(w, ""), String.eq(w, "."), hb)),
          G.AND(Bool.not(String.eq(w, ".")), nsl(w), NOTF(String.eq(w, "."), OR_F2(String.eq(w, ""), String.eq(w, "."), hb)), hw)),
        ha)

def CPUSH(+cur: String, +acc: List<&2, String>, +hc: {nsl(cur) == True{} : Bool}, +ha: {allp(acc) == True{} : Bool}) -> {allp(Tar.cpush(cur, acc)) == True{} : Bool}:
  +w = Ustar.srev(cur, "")
  CPUSH.c(Bool.or(String.eq(w, ""), String.eq(w, ".")), w, acc, {==}, NSL_REV(cur, "", hc, {==}), ha)

def COMPS_GO(s: String, sl: Bool, +cur: String, +acc: List<&2, String>, +hsl: {Ustar.head_is(s, 47) == sl : Bool}, +hc: {nsl(cur) == True{} : Bool}, +ha: {allp(acc) == True{} : Bool})
    -> {allp(Tar.comps_go(s, cur, acc, sl)) == True{} : Bool}:
  match s, sl:
    case SNil{}, b:
      CPUSH(cur, acc, hc, ha)
    case SCon{h, +t}, True{}:
      COMPS_GO(t, Ustar.head_is(t, 47), "", Tar.cpush(cur, acc), {==}, {==}, CPUSH(cur, acc, hc, ha))
    case SCon{Chr{+c}, +t}, False{}:
      COMPS_GO(t, Ustar.head_is(t, 47), SCon{Chr{c}, cur}, acc, {==}, G.AND(Bool.not(U32.is_eq(c, 47)), nsl(cur), NOTF(U32.is_eq(c, 47), hsl), hc), ha)

def REV(xs: List<&2, String>, +acc: List<&2, String>, +hx: {allp(xs) == True{} : Bool}, +ha: {allp(acc) == True{} : Bool}) -> {allp(List.reverse.go(&2, String, xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+h, +t}:
      REV(t, h <> acc, F1.andr(cpok(h), allp(t), hx), G.AND(cpok(h), allp(acc), F1.andl(cpok(h), allp(t), hx), ha))

def COMPS(+s: String) -> {allp(Tar.comps(s)) == True{} : Bool}:
  REV(Tar.comps_go(s, "", [], Ustar.head_is(s, 47)), [], COMPS_GO(s, Ustar.head_is(s, 47), "", [], {==}, {==}, {==}), {==})

# Safe components
# ---------------

def NE(w: String, +h: {Bool.not(String.eq(w, "")) == True{} : Bool}) -> {Bool.not(String.is_empty(w)) == True{} : Bool}:
  match w:
    case SNil{}:
      Arr.C1.Bool.clash.ft({Bool.not(String.is_empty(SNil{})) == True{} : Bool}, h)
    case SCon{c, t}:
      {==}

def NSLNUL.c(b0: Bool, b47: Bool, +t: String, +h0: {Bool.or(b0, Tar.has_nul(t)) == False{} : Bool}, +h47: {Bool.and(Bool.not(b47), nsl(t)) == True{} : Bool},
    ih: @+a: {nsl(t) == True{} : Bool} -> @+b: {Tar.has_nul(t) == False{} : Bool} -> {M.nslnul(t) == True{} : Bool})
    -> {Bool.and(Bool.not(Bool.or(b0, b47)), M.nslnul(t)) == True{} : Bool}:
  match b0, b47:
    case True{}, y:
      Arr.C1.Bool.clash.tf({Bool.and(Bool.not(Bool.or(True{}, y)), M.nslnul(t)) == True{} : Bool}, h0)
    case False{}, True{}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.not(Bool.or(False{}, True{})), M.nslnul(t)) == True{} : Bool}, h47)
    case False{}, False{}:
      ih(h47, h0)

def NSLNUL(w: String, +h1: {nsl(w) == True{} : Bool}, +h2: {Tar.has_nul(w) == False{} : Bool}) -> {M.nslnul(w) == True{} : Bool}:
  match w:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      NSLNUL.c(U32.is_eq(c, 0), U32.is_eq(c, 47), t, h2, h1, a => b => NSLNUL(t, a, b))

def OR3A(a: Bool, -b: Bool, -c: Bool, +h: {(a || b || c) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def OR3B(a: Bool, b: Bool, -c: Bool, +h: {(a || b || c) == False{} : Bool}) -> {b == False{} : Bool}:
  match a, b:
    case True{}, y:
      Arr.C1.Bool.clash.tf({y == False{} : Bool}, h)
    case False{}, True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}, False{}:
      {==}

def OR3C(a: Bool, b: Bool, +c: Bool, +h: {(a || b || c) == False{} : Bool}) -> {c == False{} : Bool}:
  match a, b:
    case True{}, y:
      Arr.C1.Bool.clash.tf({c == False{} : Bool}, h)
    case False{}, True{}:
      Arr.C1.Bool.clash.tf({c == False{} : Bool}, h)
    case False{}, False{}:
      h

def SAFE1(+w: String, +hp: {cpok(w) == True{} : Bool}, +hdd: {String.eq(w, "..") == False{} : Bool}, +hn: {Tar.has_nul(w) == False{} : Bool}) -> {M.safe_c(w) == True{} : Bool}:
  +h2 = F1.andr(Bool.not(String.eq(w, "")), Bool.and(Bool.not(String.eq(w, ".")), nsl(w)), hp)
  +hdot = Equal.sym(Bool, String.eq(w, "."), False{}, NOTT(String.eq(w, "."), F1.andl(Bool.not(String.eq(w, ".")), nsl(w), h2)))
  +hdd2 = Equal.sym(Bool, String.eq(w, ".."), False{}, hdd)
  G.AND(Bool.and(Bool.not(String.is_empty(w)), M.nslnul(w)), Bool.not(Bool.or(M.is_dot(w), M.is_dotdot(w))),
    G.AND(Bool.not(String.is_empty(w)), M.nslnul(w), NE(w, F1.andl(Bool.not(String.eq(w, "")), Bool.and(Bool.not(String.eq(w, ".")), nsl(w)), hp)),
      NSLNUL(w, F1.andr(Bool.not(String.eq(w, ".")), nsl(w), h2), hn)),
    {
      %hdot : {Bool.not(Bool.or(_, String.eq(w, ".."))) == True{} : Bool}
      %hdd2 : {Bool.not(Bool.or(False{}, _)) == True{} : Bool}
      {==}
    : {Bool.not(Bool.or(M.is_dot(w), M.is_dotdot(w))) == True{} : Bool}})

def SAFE_ALL(cs: List<&2, String>, +hp: {allp(cs) == True{} : Bool}, +hd: {Tar.has_dd(cs) == False{} : Bool}) -> {M.all_safe(cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      G.AND(M.safe_c(c), M.all_safe(t),
        SAFE1(c, F1.andl(cpok(c), allp(t), hp), OR3A(String.eq(c, ".."), Tar.has_nul(c), Tar.has_dd(t), hd), OR3B(String.eq(c, ".."), Tar.has_nul(c), Tar.has_dd(t), hd)),
        SAFE_ALL(t, F1.andr(cpok(c), allp(t), hp), OR3C(String.eq(c, ".."), Tar.has_nul(c), Tar.has_dd(t), hd)))

def CSOK(cs: List<&2, String>, +hp: {allp(cs) == True{} : Bool}, +hn: {Tar.lnil(cs) == False{} : Bool}, +hd: {Tar.has_dd(cs) == False{} : Bool}) -> {M.cs_ok(cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.tf({M.cs_ok(Nil{}) == True{} : Bool}, hn)
    case Con{+c, +t}:
      SAFE_ALL(c <> t, hp, hd)

# a name's components, when the member is not skipped
def NAME(+s: String, +hn: {Tar.lnil(Tar.comps(s)) == False{} : Bool}, +hd: {Tar.has_dd(Tar.comps(s)) == False{} : Bool}) -> {M.cs_ok(Tar.comps(s)) == True{} : Bool}:
  CSOK(Tar.comps(s), COMPS(s), hn, hd)

# The plan's parts
# ----------------

def ALL_INI(cs: List<&2, String>, +h: {M.all_safe(cs) == True{} : Bool}) -> {M.all_safe(Tar.ini(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, t}:
      match t:
        case Nil{}:
          {==}
        case Con{+c2, +t2}:
          G.AND(M.safe_c(c), M.all_safe(Tar.ini(c2 <> t2)), F1.andl(M.safe_c(c), M.all_safe(c2 <> t2), h), ALL_INI(c2 <> t2, F1.andr(M.safe_c(c), M.all_safe(c2 <> t2), h)))

def ALL_DROP(n: Nat, xs: List<&2, String>, +h: {M.all_safe(xs) == True{} : Bool}) -> {M.all_safe(Tar.ldrop(n, xs)) == True{} : Bool}:
  match n, xs:
    case 0n, r:
      h
    case 1n+p, Nil{}:
      {==}
    case 1n+p, Con{+c, +t}:
      ALL_DROP(p, t, F1.andr(M.safe_c(c), M.all_safe(t), h))

def LST(cs: List<&2, String>, +h: {M.cs_ok(cs) == True{} : Bool}) -> {M.safe_c(Tar.lst(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.safe_c(Tar.lst(Nil{})) == True{} : Bool}, h)
    case Con{+c, t}:
      match t:
        case Nil{}:
          F1.andl(M.safe_c(c), True{}, h)
        case Con{+c2, +t2}:
          LST(c2 <> t2, F1.andr(M.safe_c(c), M.all_safe(c2 <> t2), h))
