# tar t (run_list), part 4: a member's fs layer under OqY, per kind, on
# ce8's driver fyr (2 units per request: send, answer). As non-root
# (OqY answers QWho with uid 1) and not verbose, x_pick goes to x_own:
#   SK_EMPTY / SK_UNSAFE: an empty name (a no-op QWho) or an unsafe one
#     (a message, x bad) is skipped.
#   SK_DEV:  a device (51, 52) is skipped at x_udev (a message, x bad).
#   PICK:    else x_go(mc, x): ls3 PAR_Y (parents) and then, from
#            x_go(Mc{m, [], ..}, x) with m's kind K:
#   K48: unlink, open (descriptor n): FxData{x, n, m}, counter n + 1.
#   K53: mkdirat, fstatat (m_other: any answer): FxSkip{dxs(..)} (the
#        directory deferred or not: dxs, by the stat's answer).
#   K50: unlink, symlinkat, lmeta: FxSkip{x} (a NUL in the target:
#        skipped, x bad).
#   K54: unlink, mknodat (a FIFO as non-root), lmeta: FxSkip{x}.
#   K49: a link to itself skipped (x bad); else unlink, the target's
#        parents opened (L = |ini(comps link)|, descriptors n..), linkat,
#        the L descriptors closed: FxSkip{x}, counter oyn(ini tc, n); an
#        unsafe or empty target: skipped, x bad.
# Each result is closed: fyr(N + F, ..) == FyX{R, mwy(n', ..)} for every F
# (N one more than the units used). The log, ps, inp, out, th, tr, ms are
# untouched (only QEntry and writes move the log). XK_*: x's walk fields
# (xk: all but stk, defer, bad) are kept by every move. FYN_LE: fyn(F, z)
# <= F (ce8's answers handed on, rl29 FXN_LE's twin).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./ce8.bend as CE8
import ./ls3.bend as L3
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# x's walk fields (all but the stack, the deferred list and bad)
type Xk is Data:
  Xk{on: Bool, root: Bool, slash: Bool, at: U32, kv: List<&2, Tar.Kv>, cu: Tar.Ic, cg: Tar.Ic, uw: U32, gw: U32, gk: List<&2, Tar.Kv>}

def xk(+x: Tar.Xs) -> Xk:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Xk{on, root, slash, at, kv, cu, cg, uw, gw, gk}

def XK_BAD(+x: Tar.Xs) -> {xk(Tar.xs_bad(x)) == xk(x) : Xk}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XK_POP(+x: Tar.Xs) -> {xk(Tar.xs_pop(x)) == xk(x) : Xk}:
  match x:
    case Tar.Xs{+on, stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      match stk:
        case Nil{}:
          {==}
        case Con{+p, +t}:
          {==}

def XK_PUSH(+x: Tar.Xs, +c: String, +fd: U32) -> {xk(Tar.xs_push(x, c, fd)) == xk(x) : Xk}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XK_DEFER(+x: Tar.Xs, -d: Tar.Dm) -> {xk(Tar.xs_defer(x, d)) == xk(x) : Xk}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XK_POPN(p: Nat, +x: Tar.Xs) -> {xk(L3.popn(p, x)) == xk(x) : Xk}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(Xk, xk(L3.popn(q, Tar.xs_pop(x))), xk(Tar.xs_pop(x)), xk(x), XK_POPN(q, Tar.xs_pop(x)), XK_POP(x))

def XK_PUSHA(todo: List<&2, String>, +x: Tar.Xs, +n: U32) -> {xk(L3.pusha(todo, x, n)) == xk(x) : Xk}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, t}:
      Equal.trans(Xk, xk(L3.pusha(t, Tar.xs_push(x, c, n), (n + 1 : U32))), xk(Tar.xs_push(x, c, n)), xk(x), XK_PUSHA(t, Tar.xs_push(x, c, n), (n + 1 : U32)), XK_PUSH(x, c, n))

# the root flag through the parents' moves
def XR_POP(+x: Tar.Xs) -> {Tar.xs_root(Tar.xs_pop(x)) == Tar.xs_root(x) : Bool}:
  match x:
    case Tar.Xs{+on, stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      match stk:
        case Nil{}:
          {==}
        case Con{+p, +t}:
          {==}

def XR_PUSH(+x: Tar.Xs, +c: String, +fd: U32) -> {Tar.xs_root(Tar.xs_push(x, c, fd)) == Tar.xs_root(x) : Bool}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XR_POPN(p: Nat, +x: Tar.Xs) -> {Tar.xs_root(L3.popn(p, x)) == Tar.xs_root(x) : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      Equal.trans(Bool, Tar.xs_root(L3.popn(q, Tar.xs_pop(x))), Tar.xs_root(Tar.xs_pop(x)), Tar.xs_root(x), XR_POPN(q, Tar.xs_pop(x)), XR_POP(x))

def XR_PUSHA(todo: List<&2, String>, +x: Tar.Xs, +n: U32) -> {Tar.xs_root(L3.pusha(todo, x, n)) == Tar.xs_root(x) : Bool}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, t}:
      Equal.trans(Bool, Tar.xs_root(L3.pusha(t, Tar.xs_push(x, c, n), (n + 1 : U32))), Tar.xs_root(Tar.xs_push(x, c, n)), Tar.xs_root(x), XR_PUSHA(t, Tar.xs_push(x, c, n), (n + 1 : U32)), XR_PUSH(x, c, n))

# The driver's fixed points and count
# -----------------------------------

def FSK(F: Nat, +x: Tar.Xs, -mw: Tar.Mw) -> {CE8.fyr(F, CE8.FyX{Tar.FxSkip{x}, mw}) == CE8.FyX{Tar.FxSkip{x}, mw} : CE8.Fy}:
  match F:
    case 0n:
      {==}
    case 1n+p:
      {==}

def FYN_LE(F: Nat, z: CE8.Fy, +B: Nat, +h: {Nat.is_lt(F, 1n+B) == True{} : Bool}) -> {Nat.is_lt(CE8.fyn(F, z), 1n+B) == True{} : Bool}:
  match F:
    case 0n:
      {==}
    case 1n+(+p):
      match z:
        case CE8.FyX{r, mw}:
          match r:
            case Tar.FxQ{q, xo, +mc, +x}:
              FYN_LE(p, CE8.FyA{xo, mc, x, Tar.m_answer(q, mw)}, B, Nt.lt.succ(p, B, h))
            case Tar.FxSkip{+x}:
              {==}
            case Tar.FxData{+x, +fd, +m}:
              {==}
        case CE8.FyA{xo, +mc, +x, R}:
          match R:
            case Tar.Mr{ans, mw, stop}:
              match stop:
                case True{}:
                  {==}
                case False{}:
                  match B:
                    case 0n:
                      Nt.lt0.no({Nat.is_lt(CE8.fyn(1n+p, CE8.FyA{xo, mc, x, Tar.Mr{ans, mw, False{}}}), 1n) == True{} : Bool}, p, h)
                    case 1n+(+b):
                      FYN_LE(p, CE8.FyX{Tar.x_ans(mc, xo, x, ans), mw}, b, h)

# Skips before the parents
# ------------------------

def SK_EMPTY(+F: Nat, +u: Bool, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(3n, F), CE8.FyX{Tar.x_pick(True{}, u, False{}, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{x}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  {==}

def SK_UNSAFE(+F: Nat, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(3n, F), CE8.FyX{Tar.x_pick(False{}, True{}, False{}, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{Tar.xs_bad(x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  {==}

# x_pick of a safe name, not verbose, as non-root: x_udev
def PICK.r(r: Bool, +hr: {r == False{} : Bool}, +mc: Tar.Mc, +x: Tar.Xs) -> {Tar.x_own(r, mc, x) == Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52)), mc, x) : Tar.Fx}:
  match r:
    case True{}:
      Arr.C1.Bool.clash.tf({Tar.x_own(True{}, mc, x) == Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52)), mc, x) : Tar.Fx}, hr)
    case False{}:
      {==}

def PICK(+mc: Tar.Mc, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}) -> {Tar.x_pick(False{}, False{}, False{}, mc, x) == Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52)), mc, x) : Tar.Fx}:
  PICK.r(Tar.xs_root(x), hr, mc, x)

def SK_DEV(+F: Nat, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(3n, F), CE8.FyX{Tar.x_udev(True{}, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{Tar.xs_bad(x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  {==}

# The member's own request, per kind
# ----------------------------------

def K48(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)})
        == CE8.FyX{Tar.FxData{x, n, Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}}, L3.mwy((n + 1 : U32), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  {==}

# a directory: mkdirat (AKv{0, 0}), then fstatat answered by m_other on
# the run's ps; x_dir_st defers it if the answer is a directory
def dxd(b: Bool, +st: Tar.Stt, +mc: Tar.Mc, +x: Tar.Xs) -> Tar.Xs:
  match b:
    case True{}:
      Tar.xs_defer(x, Tar.Dm{Tar.mc_comps(mc), Tar.mc_m(mc), Tar.stt_dev(st), Tar.stt_ino(st)})
    case False{}:
      x

def dxs(a: Tar.Ans, +mc: Tar.Mc, +x: Tar.Xs) -> Tar.Xs:
  match a:
    case Tar.AStat{k, v, ws}:
      +st = Tar.stt_of(ws)
      dxd(Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)
    case _:
      x

# the fstatat's answer at the run's ps (x's top directory, the last name)
def sdir(+ps: M.Ps, +x: Tar.Xs, +last: String) -> Tar.Ans:
  Tar.st_ans(Tar.m_stat(String.is_empty(last) && Bool.not(U32.is_eq(Tar.xs_top(x), 4294967295)), ps, Tar.xs_top(x), last, Tar.u_nz(0)))

def DST(b: Bool, -st: Tar.Stt, -mc: Tar.Mc, -x: Tar.Xs) -> {Tar.x_dir_st(True{}, b, st, mc, x) == Tar.FxSkip{dxd(b, st, mc, x)} : Tar.Fx}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def XK_DXD(b: Bool, -st: Tar.Stt, +mc: Tar.Mc, +x: Tar.Xs) -> {xk(dxd(b, st, mc, x)) == xk(x) : Xk}:
  match b:
    case True{}:
      XK_DEFER(x, Tar.Dm{Tar.mc_comps(mc), Tar.mc_m(mc), Tar.stt_dev(st), Tar.stt_ino(st)})
    case False{}:
      {==}

def XK_DXS(R: M.Sr, +mc: Tar.Mc, +x: Tar.Xs) -> {xk(dxs(Tar.st_ans(R), mc, x)) == xk(x) : Xk}:
  match R:
    case M.SOk{+st}:
      XK_DXD(Tar.is_ok(0) && U32.is_eq(Tar.stt_t(Tar.stt_of(Tar.st_words(st))), 2), Tar.stt_of(Tar.st_words(st)), mc, x)
    case M.SErr{+e}:
      XK_DXD(Tar.is_ok(Tar.er_kind(e)) && U32.is_eq(Tar.stt_t(Tar.stt_of([])), 2), Tar.stt_of([]), mc, x)

# the fstatat answered (any answer of m_stat's): x_dir_st's skip
def DIRA(+F: Nat, +k: U32, +v: U32, ws: List<U32>, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(1n, F), CE8.FyX{Tar.x_ans(mc, Tar.XoDirSt{True{}}, x, Tar.AStat{k, v, ws}), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{dxs(Tar.AStat{k, v, ws}, mc, x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_dir_st(True{}, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(Tar.stt_of(ws)), 2), Tar.stt_of(ws), mc, x), Tar.FxSkip{dxd(Tar.is_ok(k) && U32.is_eq(Tar.stt_t(Tar.stt_of(ws)), 2), Tar.stt_of(ws), mc, x)}, DST(Tar.is_ok(k) && U32.is_eq(Tar.stt_t(Tar.stt_of(ws)), 2), Tar.stt_of(ws), mc, x)) : {CE8.fyr(Nat.add(1n, F), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{dxs(Tar.AStat{k, v, ws}, mc, x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  {==}

def DIR(R: M.Sr, +F: Nat, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(1n, F), CE8.FyX{Tar.x_ans(mc, Tar.XoDirSt{True{}}, x, Tar.st_ans(R)), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{dxs(Tar.st_ans(R), mc, x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  match R:
    case M.SOk{+st}:
      DIRA(F, 0, 0, Tar.st_words(st), mc, x, n, ps, inp, out, th, tr, ms, log)
    case M.SErr{+e}:
      DIRA(F, Tar.er_kind(e), Tar.er_no(e), [], mc, x, n, ps, inp, out, th, tr, ms, log)

def K53(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)})
        == CE8.FyX{Tar.FxSkip{dxs(sdir(ps, x, last), Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  DIR(Tar.m_stat(String.is_empty(last) && Bool.not(U32.is_eq(Tar.xs_top(x), 4294967295)), ps, Tar.xs_top(x), last, Tar.u_nz(0)), F, Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x, n, ps, inp, out, th, tr, ms, log)

# a symlink: a NUL in the target skips it (x bad), else symlinkat, lmeta
def bx(b: Bool, +x: Tar.Xs) -> Tar.Xs:
  match b:
    case True{}:
      Tar.xs_bad(x)
    case False{}:
      x

def XK_BX(b: Bool, +x: Tar.Xs) -> {xk(bx(b, x)) == xk(x) : Xk}:
  match b:
    case True{}:
      XK_BAD(x)
    case False{}:
      {==}

def SYM(b: Bool, +F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_sym(b, Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{bx(b, x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def K50(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(7n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{bx(Tar.has_nul(link), x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  SYM(Tar.has_nul(link), F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log)

# a FIFO as non-root: mknodat, lmeta
def NODU(r: Bool, +hr: {r == False{} : Bool}, +F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_nod_r(r, 54, mode, maj, min, Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{x}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  match r:
    case True{}:
      Arr.C1.Bool.clash.tf({CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_nod_r(True{}, 54, mode, maj, min, Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{x}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}, hr)
    case False{}:
      {==}

def K54(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(7n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{x}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  NODU(Tar.xs_root(x), hr, F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log)

# a hard link: the target's parents' descriptors (n, n + 1, .. pushed on
# tfds), the counter after them (lkn), x after the member (lkx)
def lfd(todo: List<&2, String>, +n: U32, +tfds: List<&2, U32>) -> List<&2, U32>:
  match todo:
    case Nil{}:
      tfds
    case Con{c, t}:
      lfd(t, (n + 1 : U32), n <> tfds)

def lkn(b2: Bool, +tc: List<&2, String>, +n: U32) -> U32:
  match b2:
    case True{}:
      n
    case False{}:
      L3.oyn(Tar.ini(tc), n)

def lkn2(b: Bool, b2: Bool, +tc: List<&2, String>, +n: U32) -> U32:
  match b:
    case True{}:
      n
    case False{}:
      lkn(b2, tc, n)

def lkx(b: Bool, b2: Bool, +x: Tar.Xs) -> Tar.Xs:
  match b:
    case True{}:
      Tar.xs_bad(x)
    case False{}:
      bx(b2, x)

def XK_LKX(b: Bool, b2: Bool, +x: Tar.Xs) -> {xk(lkx(b, b2, x)) == xk(x) : Xk}:
  match b:
    case True{}:
      XK_BAD(x)
    case False{}:
      XK_BX(b2, x)

# the target's parents opened
def OPENL(todo: List<&2, String>, +G: Nat, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(2n, Nat.add(Nat.double(List.length(&2, String, todo)), G)), CE8.FyX{Tar.x_link_go(todo, tfds, tlast, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.fyr(Nat.add(2n, G), CE8.FyX{Tar.x_link_go([], lfd(todo, n, tfds), tlast, mc, x), L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)}) : CE8.Fy}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, t}:
      OPENL(t, G, n <> tfds, tlast, mc, x, (n + 1 : U32), ps, inp, out, th, tr, ms, log)

# and closed
def CLOSEL(tfds: List<&2, U32>, +G: Nat, +err: U32, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(Nat.double(List.length(&2, U32, tfds)), G), CE8.FyX{Tar.x_tclose(tfds, True{}, err, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.fyr(G, CE8.FyX{Tar.FxSkip{x}, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) : CE8.Fy}:
  match tfds:
    case Nil{}:
      {==}
    case Con{+h, t}:
      CLOSEL(t, G, err, mc, x, n, ps, inp, out, th, tr, ms, log)

# linkat, then the closes
def LKG(+T: List<&2, U32>, +F: Nat, +tlast: String, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(2n, Nat.add(Nat.double(List.length(&2, U32, T)), Nat.add(1n, F))), CE8.FyX{Tar.x_link_go([], T, tlast, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{x}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  CLOSEL(T, Nat.add(1n, F), 0, mc, x, n, ps, inp, out, th, tr, ms, log)

# the target checked: unsafe or empty skipped, else opened, linked, closed
def LST(b2: Bool, +tc: List<&2, String>, +F: Nat, +mc: Tar.Mc, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(2n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(tc))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(tc), n, []))), Nat.add(1n, F)))), CE8.FyX{Tar.x_link_start(b2, tc, mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{bx(b2, x)}, L3.mwy(lkn(b2, tc, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  match b2:
    case True{}:
      FSK(Nat.add(Nat.double(List.length(&2, String, Tar.ini(tc))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(tc), n, []))), Nat.add(1n, F))), Tar.xs_bad(x), L3.mwy(n, ps, inp, out, th, tr, ms, log))
    case False{}:
      +T = lfd(Tar.ini(tc), n, [])
      Equal.trans(CE8.Fy, CE8.fyr(Nat.add(2n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(tc))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(tc), n, []))), Nat.add(1n, F)))), CE8.FyX{Tar.x_link_go(Tar.ini(tc), [], Tar.lst(tc), mc, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(2n, Nat.add(Nat.double(List.length(&2, U32, T)), Nat.add(1n, F))), CE8.FyX{Tar.x_link_go([], T, Tar.lst(tc), mc, x), L3.mwy(L3.oyn(Tar.ini(tc), n), ps, inp, out, th, tr, ms, log)}), CE8.FyX{Tar.FxSkip{x}, L3.mwy(L3.oyn(Tar.ini(tc), n), ps, inp, out, th, tr, ms, log)},
        OPENL(Tar.ini(tc), Nat.add(Nat.double(List.length(&2, U32, T)), Nat.add(1n, F)), [], Tar.lst(tc), mc, x, n, ps, inp, out, th, tr, ms, log),
        LKG(T, F, Tar.lst(tc), mc, x, L3.oyn(Tar.ini(tc), n), ps, inp, out, th, tr, ms, log))

# a link to itself is skipped (x bad); else the old name unlinked first
def SELF(b: Bool, +F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), n, []))), Nat.add(1n, F)))), CE8.FyX{Tar.x_self(b, Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{lkx(b, Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), x)}, L3.mwy(lkn2(b, Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), Tar.comps(link), n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  match b:
    case True{}:
      {==}
    case False{}:
      LST(Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), Tar.comps(link), F, Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x, n, ps, inp, out, th, tr, ms, log)

def K49(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), n, []))), Nat.add(1n, F)))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{lkx(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), x)}, L3.mwy(lkn2(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), Tar.comps(link), n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  SELF(M.seq(Tar.comps(link), cs), F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log)

# A member from x_pick (safe name, not verbose, non-root): parents, then its own request
# ---------------------------------------------------------------------------------------

def MEM48(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(5n, F))), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxData{L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}}, L3.mwy((L3.oyn(todo, n) + 1 : U32), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(5n, F))), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxData{L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}}, L3.mwy((L3.oyn(todo, n) + 1 : U32), ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  Equal.trans(CE8.Fy, CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(5n, F))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n)), L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)}), CE8.FyX{Tar.FxData{L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}}, L3.mwy((L3.oyn(todo, n) + 1 : U32), ps, inp, out, th, tr, ms, log)},
    L3.PAR_Y(p, todo, Nat.add(5n, F), Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, last, cs, off, False{}, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log),
    K48(F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), ps, inp, out, th, tr, ms, log))

def MEM53(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(5n, F))), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{dxs(sdir(ps, L3.pusha(todo, L3.popn(p, x), n), last), Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(5n, F))), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{dxs(sdir(ps, L3.pusha(todo, L3.popn(p, x), n), last), Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  Equal.trans(CE8.Fy, CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(5n, F))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(5n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n)), L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)}), CE8.FyX{Tar.FxSkip{dxs(sdir(ps, L3.pusha(todo, L3.popn(p, x), n), last), Tar.Mc{Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)},
    L3.PAR_Y(p, todo, Nat.add(5n, F), Hd.Mh{path, 53, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, last, cs, off, False{}, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log),
    K53(F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), ps, inp, out, th, tr, ms, log))

def MEM50(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(7n, F))), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{bx(Tar.has_nul(link), L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(7n, F))), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{bx(Tar.has_nul(link), L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  Equal.trans(CE8.Fy, CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(7n, F))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(7n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n)), L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)}), CE8.FyX{Tar.FxSkip{bx(Tar.has_nul(link), L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)},
    L3.PAR_Y(p, todo, Nat.add(7n, F), Hd.Mh{path, 50, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, last, cs, off, False{}, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log),
    K50(F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), ps, inp, out, th, tr, ms, log))

def MEM54(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(7n, F))), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{L3.pusha(todo, L3.popn(p, x), n)}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(7n, F))), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{L3.pusha(todo, L3.popn(p, x), n)}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  Equal.trans(CE8.Fy, CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(7n, F))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(7n, F), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n)), L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)}), CE8.FyX{Tar.FxSkip{L3.pusha(todo, L3.popn(p, x), n)}, L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)},
    L3.PAR_Y(p, todo, Nat.add(7n, F), Hd.Mh{path, 54, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, last, cs, off, False{}, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log),
    K54(F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, L3.pusha(todo, L3.popn(p, x), n), Equal.trans(Bool, Tar.xs_root(L3.pusha(todo, L3.popn(p, x), n)), Tar.xs_root(L3.popn(p, x)), False{}, XR_PUSHA(todo, L3.popn(p, x), n), Equal.trans(Bool, Tar.xs_root(L3.popn(p, x)), Tar.xs_root(x), False{}, XR_POPN(p, x), hr)), L3.oyn(todo, n), ps, inp, out, th, tr, ms, log))

def MEM49(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), L3.oyn(todo, n), []))), Nat.add(1n, F)))))), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{lkx(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(lkn2(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), Tar.comps(link), L3.oyn(todo, n)), ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), L3.oyn(todo, n), []))), Nat.add(1n, F)))))), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{lkx(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(lkn2(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), Tar.comps(link), L3.oyn(todo, n)), ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  Equal.trans(CE8.Fy, CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), L3.oyn(todo, n), []))), Nat.add(1n, F)))))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), L3.oyn(todo, n), []))), Nat.add(1n, F)))), CE8.FyX{Tar.x_go(Tar.Mc{Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, [], last, cs, 0n, off, False{}, raw, dev, ino}, L3.pusha(todo, L3.popn(p, x), n)), L3.mwy(L3.oyn(todo, n), ps, inp, out, th, tr, ms, log)}), CE8.FyX{Tar.FxSkip{lkx(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), L3.pusha(todo, L3.popn(p, x), n))}, L3.mwy(lkn2(M.seq(Tar.comps(link), cs), Tar.has_dd(Tar.comps(link)) || Tar.lnil(Tar.comps(link)), Tar.comps(link), L3.oyn(todo, n)), ps, inp, out, th, tr, ms, log)},
    L3.PAR_Y(p, todo, Nat.add(4n, Nat.add(Nat.double(List.length(&2, String, Tar.ini(Tar.comps(link)))), Nat.add(Nat.double(List.length(&2, U32, lfd(Tar.ini(Tar.comps(link)), L3.oyn(todo, n), []))), Nat.add(1n, F)))), Hd.Mh{path, 49, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, last, cs, off, False{}, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log),
    K49(F, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, last, cs, off, raw, dev, ino, L3.pusha(todo, L3.popn(p, x), n), L3.oyn(todo, n), ps, inp, out, th, tr, ms, log))

def MEM51(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(3n, F), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 51, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{Tar.xs_bad(x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 51, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 51, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 51, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 51, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 51, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(3n, F), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{Tar.xs_bad(x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  {==}

def MEM52(+F: Nat, +path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +last: String, +cs: List<&2, String>, +off: U32, +raw: String, +dev: U64.U64, +ino: U64.U64, +p: Nat, +todo: List<&2, String>, +x: Tar.Xs, +hr: {Tar.xs_root(x) == False{} : Bool}, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {CE8.fyr(Nat.add(3n, F), CE8.FyX{Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 52, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{Tar.xs_bad(x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}:
  %Equal.sym(Tar.Fx, Tar.x_pick(False{}, False{}, False{}, Tar.Mc{Hd.Mh{path, 52, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), Tar.x_udev(Bool.or(U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 52, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 51), U32.is_eq(Tar.mh_kind(Tar.mc_m(Tar.Mc{Hd.Mh{path, 52, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino})), 52)), Tar.Mc{Hd.Mh{path, 52, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x), PICK(Tar.Mc{Hd.Mh{path, 52, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, todo, last, cs, p, off, False{}, raw, dev, ino}, x, hr)) : {CE8.fyr(Nat.add(3n, F), CE8.FyX{_, L3.mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.FyX{Tar.FxSkip{Tar.xs_bad(x)}, L3.mwy(n, ps, inp, out, th, tr, ms, log)} : CE8.Fy}
  {==}
