# fsm.bend's basics: string equality, the node list's frame lemmas, a
# good single name's components, and what resolving it from a directory
# gives (the lookup in that directory: RES).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk

# Bool and equality
# -----------------

def andl(a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def andr(a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)

def nott(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def seq(s: String) -> {String.eq(s, s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      Equal.trans(Bool, String.eq.go(t, t, U32.is_eq(x, x)), String.eq.go(t, t, True{}), True{},
        Equal.cong(Bool, Bool, c => String.eq.go(t, t, c), U32.is_eq(x, x), True{}, Nt.ueqr(x)), seq(t))

def seqs.go(c: Bool, +x: U32, +y: U32, +t1: String, +t2: String, +hc: {U32.is_eq(x, y) == c : Bool}, +h: {String.eq.go(t1, t2, c) == True{} : Bool}, ih: @e: {String.eq(t1, t2) == True{} : Bool} -> {t1 == t2 : String}) -> {SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}:
  match c:
    case True{}:
      +ex = Nt.ueq(x, y, hc)
      +et = ih(h)
      Equal.trans(String, SCon{Chr{x}, t1}, SCon{Chr{y}, t1}, SCon{Chr{y}, t2},
        Equal.cong(U32, String, z => SCon{Chr{z}, t1}, x, y, ex),
        Equal.cong(String, String, z => SCon{Chr{y}, z}, t1, t2, et))
    case False{}:
      Arr.C1.Bool.clash.ft({SCon{Chr{x}, t1} == SCon{Chr{y}, t2} : String}, h)

# String.eq says equal
def seqs(a: String, b: String, +h: {String.eq(a, b) == True{} : Bool}) -> {a == b : String}:
  match a, b:
    case SNil{}, SNil{}:
      {==}
    case SNil{}, SCon{y, t}:
      Arr.C1.Bool.clash.ft({SNil{} == SCon{y, t} : String}, h)
    case SCon{x, t}, SNil{}:
      Arr.C1.Bool.clash.ft({SCon{x, t} == SNil{} : String}, h)
    case SCon{Chr{+x}, +t1}, SCon{Chr{+y}, +t2}:
      seqs.go(U32.is_eq(x, y), x, y, t1, t2, {==}, h, e => seqs(t1, t2, e))

# The node list
# -------------

def ngs_eq(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node, +h: {Nat.is_lt(i, M.nlen(xs)) == True{} : Bool}) -> {M.nget(M.nset(xs, i, n), i) == n : Fs.Node}:
  match xs, i:
    case Nil{}, i:
      Nt.clash.lt0({Fs.NFree{} == n : Fs.Node}, i, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+p:
      ngs_eq(t, p, n, h)

def ngs_ne(xs: List<&2, Fs.Node>, i: Nat, j: Nat, +n: Fs.Node, +h: {Nat.is_eq(i, j) == False{} : Bool}) -> {M.nget(M.nset(xs, i, n), j) == M.nget(xs, j) : Fs.Node}:
  match xs, i, j:
    case Nil{}, i, j:
      {==}
    case Con{x, t}, 0n, 0n:
      Arr.C1.Bool.clash.tf({M.nget(M.nset(Con{x, t}, 0n, n), 0n) == M.nget(Con{x, t}, 0n) : Fs.Node}, h)
    case Con{x, t}, 0n, 1n+q:
      {==}
    case Con{x, t}, 1n+p, 0n:
      {==}
    case Con{x, t}, 1n+p, 1n+q:
      ngs_ne(t, p, q, n, h)

def nlen_set(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node) -> {M.nlen(M.nset(xs, i, n)) == M.nlen(xs) : Nat}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(M.nset(t, p, n)), M.nlen(t), nlen_set(t, p, n))

def ngapp_lt(xs: List<&2, Fs.Node>, +ys: List<&2, Fs.Node>, j: Nat, +h: {Nat.is_lt(j, M.nlen(xs)) == True{} : Bool}) -> {M.nget(M.napp(xs, ys), j) == M.nget(xs, j) : Fs.Node}:
  match xs, j:
    case Nil{}, j:
      Nt.clash.lt0({M.nget(ys, j) == Fs.NFree{} : Fs.Node}, j, h)
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+q:
      ngapp_lt(t, ys, q, h)

def ngapp_len(xs: List<&2, Fs.Node>, +n: Fs.Node) -> {M.nget(M.napp(xs, [n]), M.nlen(xs)) == n : Fs.Node}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      ngapp_len(t, n)

def nlen_app(xs: List<&2, Fs.Node>, +n: Fs.Node) -> {M.nlen(M.napp(xs, [n])) == 1n+M.nlen(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, t}:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(M.napp(t, [n])), 1n+M.nlen(t), nlen_app(t, n))

# A single name's components
# --------------------------

def sapp0(s: String) -> {String.append(s, "") == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      Equal.cong(String, String, z => SCon{h, z}, String.append(t, ""), t, sapp0(t))

def srev2(s: String, +a: String, +b: String) -> {M.srev(M.srev(s, a), b) == M.srev(a, String.append(s, b)) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      srev2(t, SCon{h, a}, b)

def srev_ne(s: String, +h: Char, +a: String) -> {String.is_empty(M.srev(s, SCon{h, a})) == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{+x, t}:
      srev_ne(t, x, SCon{h, a})

def push_ne(r: String, +acc: List<&2, String>, +h: {String.is_empty(r) == False{} : Bool}) -> {M.push(r, acc) == M.srev(r, "") <> acc : List<&2, String>}:
  match r:
    case SNil{}:
      Arr.C1.Bool.clash.tf({M.push(SNil{}, acc) == M.srev(SNil{}, "") <> acc : List<&2, String>}, h)
    case SCon{x, t}:
      {==}

def sp_go(+x: U32, +t: String, +cur: String, +acc: List<&2, String>, +hc: {U32.is_eq(x, 47) == False{} : Bool}, +ih: {M.sp(t, SCon{Chr{x}, cur}, acc) == List.reverse(&2, String, M.push(M.srev(t, SCon{Chr{x}, cur}), acc)) : List<&2, String>}) -> {M.sp(SCon{Chr{x}, t}, cur, acc) == List.reverse(&2, String, M.push(M.srev(t, SCon{Chr{x}, cur}), acc)) : List<&2, String>}:
  -L = List<&2, String>
  Equal.trans(L, M.sp(t, M.sp_cur(U32.is_eq(x, 47), x, cur), M.sp_acc(U32.is_eq(x, 47), cur, acc)), M.sp(t, SCon{Chr{x}, cur}, acc), List.reverse(&2, String, M.push(M.srev(t, SCon{Chr{x}, cur}), acc)),
    Equal.cong(Bool, L, b => M.sp(t, M.sp_cur(b, x, cur), M.sp_acc(b, cur, acc)), U32.is_eq(x, 47), False{}, hc), ih)

def cb_sl(+x: U32, +t: String, +h: {M.cbytes(SCon{Chr{x}, t}) == True{} : Bool}) -> {U32.is_eq(x, 47) == False{} : Bool}:
  +h1 = andl(Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47))), M.cbytes(t), h)
  nott(U32.is_eq(x, 47), andr(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47)), h1))

def cb_tl(+x: U32, +t: String, +h: {M.cbytes(SCon{Chr{x}, t}) == True{} : Bool}) -> {M.cbytes(t) == True{} : Bool}:
  andr(Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47))), M.cbytes(t), h)

# a name without '/' is one component, onto what came before
def sp1(s: String, +cur: String, +acc: List<&2, String>, +h: {M.cbytes(s) == True{} : Bool}) -> {M.sp(s, cur, acc) == List.reverse(&2, String, M.push(M.srev(s, cur), acc)) : List<&2, String>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      sp_go(x, t, cur, acc, cb_sl(x, t, h), sp1(t, SCon{Chr{x}, cur}, acc, cb_tl(x, t, h)))

def comps1(s: String, +h: {M.cbytes(s) == True{} : Bool}, +hn: {String.is_empty(s) == False{} : Bool}) -> {M.comps(s) == [s] : List<&2, String>}:
  match s:
    case SNil{}:
      Arr.C1.Bool.clash.tf({M.comps(SNil{}) == [SNil{}] : List<&2, String>}, hn)
    case SCon{+c, +t}:
      -L = List<&2, String>
      +S = {SCon{c, t} : String}
      +R = M.srev(t, SCon{c, ""})
      +e1 = sp1(S, "", [], h)
      +e2 = push_ne(R, [], srev_ne(t, c, ""))
      +e3 = Equal.trans(String, M.srev(R, ""), M.srev("", String.append(S, "")), S, srev2(S, "", ""), sapp0(S))
      Equal.trans(L, M.sp(S, "", []), List.reverse(&2, String, M.push(R, [])), [S], e1,
        Equal.trans(L, List.reverse(&2, String, M.push(R, [])), List.reverse(&2, String, [M.srev(R, "")]), [S],
          Equal.cong(L, L, z => List.reverse(&2, String, z), M.push(R, []), [M.srev(R, "")], e2),
          Equal.cong(String, L, z => [z], M.srev(R, ""), S, e3)))

# Resolving a single good name
# ----------------------------

# what a looked-up component resolves to, its symlink not followed
def rv_lk(l: M.Lk, +d: Nat, +c: String) -> M.Rv:
  match l:
    case M.LMiss{}:
      M.VMiss{d, c}
    case M.LDir{i}:
      M.VHit{d, c, i}
    case M.LSym{i, t}:
      M.VHit{d, c, i}
    case M.LFile{i}:
      M.VHit{d, c, i}

def RS1(l: M.Lk, +ns: List<&2, Fs.Node>, +rt: Nat, +d: Nat, +c: String) -> {M.resolve(M.sym_fuel(), [c], l, ns, rt, d, ".", d, False{}) == rv_lk(l, d, c) : M.Rv}:
  match l:
    case M.LMiss{}:
      {==}
    case M.LDir{i}:
      {==}
    case M.LSym{i, t}:
      {==}
    case M.LFile{i}:
      {==}

def is_ch_c(+x: U32, +t: String, +h: {U32.is_eq(x, 47) == False{} : Bool}) -> {M.is_ch(SCon{Chr{x}, t}, 47) == False{} : Bool}:
  h

def cn_ne(+s: String, +h: {M.cname_ok(s) == True{} : Bool}) -> {String.is_empty(s) == False{} : Bool}:
  nott(String.is_empty(s), andl(Bool.not(String.is_empty(s)), M.cbytes(s), andl(Bool.and(Bool.not(String.is_empty(s)), M.cbytes(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))), h)))

def cn_cb(+s: String, +h: {M.cname_ok(s) == True{} : Bool}) -> {M.cbytes(s) == True{} : Bool}:
  andr(Bool.not(String.is_empty(s)), M.cbytes(s), andl(Bool.and(Bool.not(String.is_empty(s)), M.cbytes(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))), h))

def cn_dots(+s: String, +h: {M.cname_ok(s) == True{} : Bool}) -> {Bool.or(M.is_dot(s), M.is_dotdot(s)) == False{} : Bool}:
  nott(Bool.or(M.is_dot(s), M.is_dotdot(s)), andr(Bool.and(Bool.not(String.is_empty(s)), M.cbytes(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))), h))

def LKN(a: Bool, b: Bool, +ns: List<&2, Fs.Node>, +rt: Nat, +d: Nat, +c: String, +h: {Bool.or(a, b) == False{} : Bool}) -> {M.lk_name(a, b, ns, rt, d, c) == M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns) : M.Lk}:
  match a, b:
    case True{}, b:
      Arr.C1.Bool.clash.tf({M.lk_name(True{}, b, ns, rt, d, c) == M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns) : M.Lk}, h)
    case False{}, True{}:
      Arr.C1.Bool.clash.tf({M.lk_name(False{}, True{}, ns, rt, d, c) == M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns) : M.Lk}, h)
    case False{}, False{}:
      {==}

# a good name names what its directory holds under it
def LK(+ns: List<&2, Fs.Node>, +rt: Nat, +d: Nat, +c: String, +h: {M.cname_ok(c) == True{} : Bool}) -> {M.lk(ns, rt, d, c) == M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns) : M.Lk}:
  LKN(M.is_dot(c), M.is_dotdot(c), ns, rt, d, c, cn_dots(c, h))

def RES.c(+w: Fs.World, +d: Nat, +x: U32, +t: String, +h: {M.cname_ok(SCon{Chr{x}, t}) == True{} : Bool}) -> {M.res(w, d, SCon{Chr{x}, t}, False{}) == rv_lk(M.lk(Fs.nodes(w), Fs.root(w), d, SCon{Chr{x}, t}), d, SCon{Chr{x}, t}) : M.Rv}:
  -V = M.Rv
  -L = List<&2, String>
  +S = {SCon{Chr{x}, t} : String}
  +ns = Fs.nodes(w)
  +rt = Fs.root(w)
  +F = M.sym_fuel()
  +A = M.abs_start(M.is_ch(S, 47), rt, d)
  +hb = cn_cb(S, h)
  +eA = Equal.cong(Bool, Nat, b => M.abs_start(b, rt, d), M.is_ch(S, 47), False{}, cb_sl(x, t, hb))
  +e2 = Equal.cong(Nat, V, z => M.resolve(F, M.comps(S), M.lk_head(ns, rt, z, M.comps(S)), ns, rt, z, ".", z, False{}), A, d, eA)
  +e3 = Equal.cong(L, V, z => M.resolve(F, z, M.lk_head(ns, rt, d, z), ns, rt, d, ".", d, False{}), M.comps(S), [S], comps1(S, hb, cn_ne(S, h)))
  Equal.trans(V, M.res(w, d, S, False{}), M.resolve(F, M.comps(S), M.lk_head(ns, rt, d, M.comps(S)), ns, rt, d, ".", d, False{}), rv_lk(M.lk(ns, rt, d, S), d, S), e2,
    Equal.trans(V, M.resolve(F, M.comps(S), M.lk_head(ns, rt, d, M.comps(S)), ns, rt, d, ".", d, False{}), M.resolve(F, [S], M.lk(ns, rt, d, S), ns, rt, d, ".", d, False{}), rv_lk(M.lk(ns, rt, d, S), d, S), e3,
      RS1(M.lk(ns, rt, d, S), ns, rt, d, S)))

# RES: resolving a good single name from directory d, its symlink not
# followed: the lookup in d
def RES(+w: Fs.World, +d: Nat, c: String, +h: {M.cname_ok(c) == True{} : Bool}) -> {M.res(w, d, c, False{}) == rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c), Fs.nodes(w)), d, c) : M.Rv}:
  match c:
    case SNil{}:
      Arr.C1.Bool.clash.ft({M.res(w, d, SNil{}, False{}) == rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), SNil{}), Fs.nodes(w)), d, SNil{}) : M.Rv}, h)
    case SCon{Chr{+x}, +t}:
      +S = {SCon{Chr{x}, t} : String}
      +ns = Fs.nodes(w)
      Equal.trans(M.Rv, M.res(w, d, S, False{}), rv_lk(M.lk(ns, Fs.root(w), d, S), d, S), rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), S), ns), d, S), RES.c(w, d, x, t, h),
        Equal.cong(M.Lk, M.Rv, l => rv_lk(l, d, S), M.lk(ns, Fs.root(w), d, S), M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), S), ns), LK(ns, Fs.root(w), d, S, h)))
