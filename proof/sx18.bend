# tar_safe on the real machine, layer 18 (imported by sx11): a Bool view
# of sx11's stack invariant J, for the reading states.
#
# J(stk, xr) holds the stack's ghosts as equations (S8.gin, a Type): a
# proof of it can be used once. The reader layer's states carry their
# invariant through many branches (and the walk copies it), so their
# invariant is a Bool: jb(stk, xr) (xs_ok, swa, and ginb: each stack
# word's ghost compared with meq, M.seq on the paths). sx11's JB2J / J2JB
# convert (GINB_S: meq true gives the equation; GINB_C: meq is reflexive).
# rdb(w, x, xr): a reading state's want's descriptor is no stack word, its
# Xs is tar x's, its stack fine (sx2.rd's shape over the replay).
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./fst6.bend as X6
import ./sx2.bend as X
import ./sx8.bend as S8
import ./sx9.bend as S9
import ../../bend2-libs/proof-kit/array.bend as Arr

# Paths compared
# --------------

def meq(a: Maybe<&2, List<&2, String>>, b: Maybe<&2, List<&2, String>>) -> Bool:
  match a, b:
    case None{}, None{}:
      True{}
    case Some{x}, Some{y}:
      M.seq(x, y)
    case None{}, Some{y}:
      False{}
    case Some{x}, None{}:
      False{}

def SEQ_R(cs: List<&2, String>) -> {M.seq(cs, cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      G.AND(String.eq(c, c), M.seq(t, t), F1.seq(c), SEQ_R(t))

def SEQ_S(xs: List<&2, String>, ys: List<&2, String>, +h: {M.seq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, String>}:
  match xs, ys:
    case Nil{}, Nil{}:
      {==}
    case Con{+a, +t}, Con{+b, +u}:
      +e1 = F1.seqs(a, b, F1.andl(String.eq(a, b), M.seq(t, u), h))
      +e2 = SEQ_S(t, u, F1.andr(String.eq(a, b), M.seq(t, u), h))
      %e1 : {Con{a, t} == Con{_, u} : List<&2, String>}
      %e2 : {Con{a, t} == Con{a, _} : List<&2, String>}
      {==}
    case Nil{}, Con{b, u}:
      Arr.C1.Bool.clash.ft({Nil{} == Con{b, u} : List<&2, String>}, h)
    case Con{a, t}, Nil{}:
      Arr.C1.Bool.clash.ft({Con{a, t} == Nil{} : List<&2, String>}, h)

def MEQ_R(a: Maybe<&2, List<&2, String>>) -> {meq(a, a) == True{} : Bool}:
  match a:
    case None{}:
      {==}
    case Some{+x}:
      SEQ_R(x)

def MEQ_S(a: Maybe<&2, List<&2, String>>, b: Maybe<&2, List<&2, String>>, +h: {meq(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, List<&2, String>>}:
  match a, b:
    case None{}, None{}:
      {==}
    case Some{+x}, Some{+y}:
      %SEQ_S(x, y, h) : {Some{x} == Some{_} : Maybe<&2, List<&2, String>>}
      {==}
    case None{}, Some{y}:
      Arr.C1.Bool.clash.ft({None{} == Some{y} : Maybe<&2, List<&2, String>>}, h)
    case Some{x}, None{}:
      Arr.C1.Bool.clash.ft({Some{x} == None{} : Maybe<&2, List<&2, String>>}, h)

# The stack's ghosts, as a Bool
# -----------------------------

def ginb(stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>) -> Bool:
  match stk:
    case Nil{}:
      True{}
    case Con{Tar.Pd{+n, +fd}, +t}:
      Bool.and(meq(T.gfind(gs, U32.to_nat(fd)), Some{n <> S8.spath(t)}), ginb(t, gs))

def GINB_S(stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, +h: {ginb(stk, gs) == True{} : Bool}) -> S8.gin(stk, gs):
  match stk:
    case Nil{}:
      Unit{}
    case Con{Tar.Pd{+n, +fd}, +t}:
      +a = meq(T.gfind(gs, U32.to_nat(fd)), Some{n <> S8.spath(t)})
      (MEQ_S(T.gfind(gs, U32.to_nat(fd)), Some{n <> S8.spath(t)}, F1.andl(a, ginb(t, gs), h)), GINB_S(t, gs, F1.andr(a, ginb(t, gs), h)))

def GINB_C(stk: List<&2, Tar.Pd>, +gs: List<&2, T.Gh>, h: S8.gin(stk, gs)) -> {ginb(stk, gs) == True{} : Bool}:
  match stk, h:
    case Nil{}, u:
      {==}
    case Con{Tar.Pd{+n, +fd}, +t}, (+e, r):
      +q = {Some{n <> S8.spath(t)} : Maybe<&2, List<&2, String>>}
      G.AND(meq(T.gfind(gs, U32.to_nat(fd)), q), ginb(t, gs), {
          %Equal.sym(Maybe<&2, List<&2, String>>, T.gfind(gs, U32.to_nat(fd)), q, e) : {meq(_, q) == True{} : Bool}
          MEQ_R(q)
        : {meq(T.gfind(gs, U32.to_nat(fd)), q) == True{} : Bool}}, GINB_C(t, gs, r))

# J as a Bool
def jb(+stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Bool:
  Bool.and(S9.xs_ok(stk, xr), Bool.and(S9.swa(stk), ginb(stk, X6.xgs(xr))))

def JB_AI(+stk: List<&2, Tar.Pd>, xr: T.Xr, +h: {jb(stk, xr) == True{} : Bool}) -> {T.all_inside(X6.xms(xr)) == True{} : Bool}:
  match xr:
    case T.Xr{+ps, +gs, +ms}:
      F1.andl(T.all_inside(ms), T.gw(S8.sg(stk), ps), F1.andl(S9.xs_ok(stk, T.Xr{ps, gs, ms}), Bool.and(S9.swa(stk), ginb(stk, gs)), h))

# Reading states
# --------------

# a want's data descriptor is no stack word
def wdb(w: Tar.Want, +stk: List<&2, Tar.Pd>) -> Bool:
  match w:
    case Tar.WHead{t}:
      True{}
    case Tar.WData{fd, m, left, t, pad}:
      T.gnot(S8.sg(stk), U32.to_nat(fd))
    case Tar.WSkip{left, t, pad}:
      True{}
    case Tar.WEnd{}:
      True{}
    case Tar.WMeta{m, t}:
      True{}

def xrb(+x: Tar.Xs, +xr: T.Xr) -> Bool:
  Bool.and(X.xok(x), jb(Tar.xs_stk(x), xr))

def rdb(w: Tar.Want, +x: Tar.Xs, +xr: T.Xr) -> Bool:
  Bool.and(wdb(w, Tar.xs_stk(x)), xrb(x, xr))

# SXMeta: the data descriptor whose metadata is set too
def rdmb(+fd: U32, w: Tar.Want, +x: Tar.Xs, +xr: T.Xr) -> Bool:
  Bool.and(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), rdb(w, x, xr))

def XRB_AI(+x: Tar.Xs, +xr: T.Xr, +h: {xrb(x, xr) == True{} : Bool}) -> {T.all_inside(X6.xms(xr)) == True{} : Bool}:
  JB_AI(Tar.xs_stk(x), xr, F1.andr(X.xok(x), jb(Tar.xs_stk(x), xr), h))

def RDB_AI(w: Tar.Want, +x: Tar.Xs, +xr: T.Xr, +h: {rdb(w, x, xr) == True{} : Bool}) -> {T.all_inside(X6.xms(xr)) == True{} : Bool}:
  match w:
    case Tar.WHead{t}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), h))
    case Tar.WData{+fd2, m, left, t, pad}:
      XRB_AI(x, xr, F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd2)), xrb(x, xr), h))
    case Tar.WSkip{left, t, pad}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), h))
    case Tar.WEnd{}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), h))
    case Tar.WMeta{m, t}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), h))

def RDMB_AI(+fd: U32, w: Tar.Want, +x: Tar.Xs, +xr: T.Xr, +h: {rdmb(fd, w, x, xr) == True{} : Bool}) -> {T.all_inside(X6.xms(xr)) == True{} : Bool}:
  match w:
    case Tar.WHead{t}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), Bool.and(True{}, xrb(x, xr)), h)))
    case Tar.WData{+fd2, m, left, t, pad}:
      XRB_AI(x, xr, F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd2)), xrb(x, xr), F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), Bool.and(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd2)), xrb(x, xr)), h)))
    case Tar.WSkip{left, t, pad}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), Bool.and(True{}, xrb(x, xr)), h)))
    case Tar.WEnd{}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), Bool.and(True{}, xrb(x, xr)), h)))
    case Tar.WMeta{m, t}:
      XRB_AI(x, xr, F1.andr(True{}, xrb(x, xr), F1.andr(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), Bool.and(True{}, xrb(x, xr)), h)))
