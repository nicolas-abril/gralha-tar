# tar t (run_list), part 12: DEFER0. Under run_list's ps0 = Ps{w_empty(),
# []} a directory member's fstatat (ls4's sdir) never answers "directory",
# so ls4 K53's dxs(sdir(ps0, x, last), mc, x) is x: nothing is deferred,
# and xs_take_defer stays [] for ls11 ENDR.
#   RES0: resolving components from w_empty's root (its only node, no
#     kids) hits nothing unless every component is "." or "..".
#   RESN: res(w_empty, 0, s) hits nothing for s non-empty whose comps are
#     not all dots.
#   ATN:  at(ps0, d, s, False): the cwd as RESN; a descriptor: no fds, an
#     error.
#   NH:   a stat answer that is no hit defers nothing.
#   DEFER0: dxs(sdir(ps0, x, last), mc, x) == x (last non-empty, its comps
#     not all dots: a member's last component is a safe name).
#   DF_*: x's deferred list through popn, pusha, xs_bad, bx, lkx.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./ls3.bend as L3
import ./ls4.bend as L4
import ../../bend2-libs/proof-kit/array.bend as Arr

def ps0() -> M.Ps:
  M.Ps{Tar.w_empty(), []}

# a dot or dot-dot component
def isd(+c: String) -> Bool:
  Bool.or(M.is_dot(c), M.is_dotdot(c))

# every component a dot or dot-dot
def alld(cs: List<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, t}:
      Bool.and(isd(c), alld(t))

def hitp(rv: M.Rv) -> Bool:
  match rv:
    case M.VHit{d, nm, i}:
      True{}
    case M.VMiss{d, nm}:
      False{}
    case M.VErr{e}:
      False{}

def RES0.c(+p: Nat, d1: Bool, d2: Bool, +c: String, rest: List<&2, String>, +pd: Nat, +pn: String, +fol: Bool,
    h: {Bool.and(Bool.or(d1, d2), alld(rest)) == False{} : Bool},
    ih: @hh: {alld(rest) == False{} : Bool} -> {hitp(M.resolve(1n+p, rest, M.lk_head(Fs.nodes(Tar.w_empty()), 0n, 0n, rest), Fs.nodes(Tar.w_empty()), 0n, 0n, c, 0n, fol)) == False{} : Bool})
    -> {hitp(M.resolve(1n+p, Con{c, rest}, M.lk_name(d1, d2, Fs.nodes(Tar.w_empty()), 0n, 0n, c), Fs.nodes(Tar.w_empty()), 0n, pd, pn, 0n, fol)) == False{} : Bool}:
  match d1, d2:
    case True{}, y:
      ih(h)
    case False{}, True{}:
      ih(h)
    case False{}, False{}:
      match rest:
        case Nil{}:
          {==}
        case Con{+r, +t}:
          {==}

def RES0(+p: Nat, cs: List<&2, String>, +pd: Nat, +pn: String, +fol: Bool, h: {alld(cs) == False{} : Bool})
    -> {hitp(M.resolve(1n+p, cs, M.lk_head(Fs.nodes(Tar.w_empty()), 0n, 0n, cs), Fs.nodes(Tar.w_empty()), 0n, pd, pn, 0n, fol)) == False{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.tf({hitp(M.resolve(1n+p, [], M.lk_head(Fs.nodes(Tar.w_empty()), 0n, 0n, []), Fs.nodes(Tar.w_empty()), 0n, pd, pn, 0n, fol)) == False{} : Bool}, h)
    case Con{+c, +rest}:
      RES0.c(p, M.is_dot(c), M.is_dotdot(c), c, rest, pd, pn, fol, h, hh => RES0(p, rest, 0n, c, fol, hh))

def ABS(b: Bool) -> {M.abs_start(b, 0n, 0n) == 0n : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def RESN(+s: String, +he: {String.is_empty(s) == False{} : Bool}, +ha: {alld(M.comps(s)) == False{} : Bool})
    -> {hitp(M.res(Tar.w_empty(), 0n, s, False{})) == False{} : Bool}:
  %Equal.sym(Bool, String.is_empty(s), False{}, he) : {hitp(M.res_go(_, Tar.w_empty(), 0n, s, False{})) == False{} : Bool}
  %Equal.sym(Nat, M.abs_start(M.is_ch(s, 47), 0n, 0n), 0n, ABS(M.is_ch(s, 47))) : {hitp(M.resolve(40n, M.comps(s), M.lk_head(Fs.nodes(Tar.w_empty()), 0n, _, M.comps(s)), Fs.nodes(Tar.w_empty()), 0n, _, ".", _, False{})) == False{} : Bool}
  RES0(39n, M.comps(s), 0n, ".", False{}, ha)

def ATN(d: M.Dir, +s: String, +he: {String.is_empty(s) == False{} : Bool}, +ha: {alld(M.comps(s)) == False{} : Bool})
    -> {hitp(M.at(ps0(), d, s, False{})) == False{} : Bool}:
  match d:
    case M.DCwd{}:
      RESN(s, he, ha)
    case M.DFd{k}:
      {==}

def NH.e(e: M.Er, +mc: Tar.Mc, +x: Tar.Xs) -> {L4.dxs(Tar.st_ans(M.SErr{e}), mc, x) == x : Tar.Xs}:
  match e:
    case M.ENoEnt{}:
      {==}
    case M.EExist{}:
      {==}
    case M.ENotDir{}:
      {==}
    case M.ENotEmpty{}:
      {==}
    case M.EIsDir{}:
      {==}
    case M.EOther{}:
      {==}

def NH(rv: M.Rv, +mc: Tar.Mc, +x: Tar.Xs, h: {hitp(rv) == False{} : Bool})
    -> {L4.dxs(Tar.st_ans(M.st_rv(rv, Fs.nodes(Tar.w_empty()))), mc, x) == x : Tar.Xs}:
  match rv:
    case M.VHit{d, nm, i}:
      Arr.C1.Bool.clash.tf({L4.dxs(Tar.st_ans(M.st_rv(M.VHit{d, nm, i}, Fs.nodes(Tar.w_empty()))), mc, x) == x : Tar.Xs}, h)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      NH.e(e, mc, x)

# the stat ls4's sdir asks, at any directory word t
def SD(+t: U32, +last: String, +mc: Tar.Mc, +x: Tar.Xs, +he: {String.is_empty(last) == False{} : Bool}, +ha: {alld(M.comps(last)) == False{} : Bool})
    -> {L4.dxs(Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(last), Bool.not(U32.is_eq(t, 4294967295))), ps0(), t, last, Tar.u_nz(0))), mc, x) == x : Tar.Xs}:
  %Equal.sym(Bool, String.is_empty(last), False{}, he) : {L4.dxs(Tar.st_ans(Tar.m_stat(Bool.and(_, Bool.not(U32.is_eq(t, 4294967295))), ps0(), t, last, Tar.u_nz(0))), mc, x) == x : Tar.Xs}
  %Equal.sym(Bool, String.is_empty(last), False{}, he) : {L4.dxs(Tar.st_ans(M.st_rv(Bool.pick(M.Rv, _, M.at(ps0(), Tar.m_dir(t), ".", Tar.u_nz(0)), M.at(ps0(), Tar.m_dir(t), last, Tar.u_nz(0))), Fs.nodes(Tar.w_empty()))), mc, x) == x : Tar.Xs}
  NH(M.at(ps0(), Tar.m_dir(t), last, Tar.u_nz(0)), mc, x, ATN(Tar.m_dir(t), last, he, ha))

def DEFER0(+x: Tar.Xs, +last: String, +mc: Tar.Mc, +he: {String.is_empty(last) == False{} : Bool}, +ha: {alld(M.comps(last)) == False{} : Bool})
    -> {L4.dxs(L4.sdir(ps0(), x, last), mc, x) == x : Tar.Xs}:
  SD(Tar.xs_top(x), last, mc, x, he, ha)

# the deferred list through the member's moves
def DF_POP(+x: Tar.Xs) -> {Tar.xs_take_defer(Tar.xs_pop(x)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match x:
    case Tar.Xs{+on, stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      match stk:
        case Nil{}:
          {==}
        case Con{+p, +t}:
          {==}

def DF_PUSH(+x: Tar.Xs, +c: String, +fd: U32) -> {Tar.xs_take_defer(Tar.xs_push(x, c, fd)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def DF_BAD(+x: Tar.Xs) -> {Tar.xs_take_defer(Tar.xs_bad(x)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def DF_POPN(p: Nat, +x: Tar.Xs) -> {Tar.xs_take_defer(L3.popn(p, x)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(List<&2, Tar.Dm>, Tar.xs_take_defer(L3.popn(q, Tar.xs_pop(x))), Tar.xs_take_defer(Tar.xs_pop(x)), Tar.xs_take_defer(x), DF_POPN(q, Tar.xs_pop(x)), DF_POP(x))

def DF_PUSHA(todo: List<&2, String>, +x: Tar.Xs, +n: U32) -> {Tar.xs_take_defer(L3.pusha(todo, x, n)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, t}:
      Equal.trans(List<&2, Tar.Dm>, Tar.xs_take_defer(L3.pusha(t, Tar.xs_push(x, c, n), (n + 1 : U32))), Tar.xs_take_defer(Tar.xs_push(x, c, n)), Tar.xs_take_defer(x), DF_PUSHA(t, Tar.xs_push(x, c, n), (n + 1 : U32)), DF_PUSH(x, c, n))

# the parents' moves: pusha(todo, popn(p, x), n)
def DF_PAR(+todo: List<&2, String>, +p: Nat, +x: Tar.Xs, +n: U32) -> {Tar.xs_take_defer(L3.pusha(todo, L3.popn(p, x), n)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  Equal.trans(List<&2, Tar.Dm>, Tar.xs_take_defer(L3.pusha(todo, L3.popn(p, x), n)), Tar.xs_take_defer(L3.popn(p, x)), Tar.xs_take_defer(x), DF_PUSHA(todo, L3.popn(p, x), n), DF_POPN(p, x))

def DF_BX(b: Bool, +x: Tar.Xs) -> {Tar.xs_take_defer(L4.bx(b, x)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match b:
    case True{}:
      DF_BAD(x)
    case False{}:
      {==}

def DF_LKX(b: Bool, b2: Bool, +x: Tar.Xs) -> {Tar.xs_take_defer(L4.lkx(b, b2, x)) == Tar.xs_take_defer(x) : List<&2, Tar.Dm>}:
  match b:
    case True{}:
      DF_BAD(x)
    case False{}:
      DF_BX(b2, x)
