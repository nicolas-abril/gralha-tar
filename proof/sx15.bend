# tar_safe on the real machine, layer 15: the fs layer's moves that make
# a member (sx4's and sx5's x_go, on sx11's invariant over the replay).
# Each lemma: from the machine's part (ho: tar x's Xs; h: its stack is
# fine over the replay xr, sx11.J), safe names (X.mok) and a fine
# continuation (hk), the move's request and next state hold sx11's fxk:
# its opens are the machine's two forms, and once the replay takes the
# request, whatever the answer, the next state's invariant holds (sx14's
# J lemmas; sx4's Bool lemmas reused).
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./sx2.bend as X
import ./sx3.bend as N
import ./sx4.bend as XM
import ./sx8.bend as S8
import ./sx9.bend as S9
import ./sx11.bend as X11
import ./sx18.bend as B
import ./sx14.bend as JJ
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr

# Glue
# ----

def B3(+a: Bool, +b: Bool, +c: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}) -> {Bool.and(a, Bool.and(b, c)) == True{} : Bool}:
  G.AND(a, Bool.and(b, c), ha, G.AND(b, c, hb, hc))

# a non-regular member's open answer: no data descriptor
def JR0(+kd: U32, +v: Tar.Av, +stk: List<&2, Tar.Pd>, +hb: {U32.is_eq(kd, 48) == False{} : Bool}) -> {X11.jr(U32.is_eq(kd, 48), v, stk) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(kd, 48), False{}, hb) : {X11.jr(_, v, stk) == True{} : Bool}
  {==}

# Xs moves
# --------

def XO_BAD(x: Tar.Xs, +ho: {X.xok(x) == True{} : Bool}) -> {X.xok(Tar.xs_bad(x)) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      ho

def XJ_BAD(x: Tar.Xs, +xr: T.Xr, h: X11.J(Tar.xs_stk(x), xr)) -> X11.J(Tar.xs_stk(Tar.xs_bad(x)), xr):
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XO_CU(x: Tar.Xs, +c: Tar.Ic, +ho: {X.xok(x) == True{} : Bool}) -> {X.xok(Tar.xs_set_cu(x, c)) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      ho

def XJ_CU(x: Tar.Xs, +c: Tar.Ic, +xr: T.Xr, h: X11.J(Tar.xs_stk(x), xr)) -> X11.J(Tar.xs_stk(Tar.xs_set_cu(x, c)), xr):
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XO_CG(x: Tar.Xs, +c: Tar.Ic, +ho: {X.xok(x) == True{} : Bool}) -> {X.xok(Tar.xs_set_cg(x, c)) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      ho

def XJ_CG(x: Tar.Xs, +c: Tar.Ic, +xr: T.Xr, h: X11.J(Tar.xs_stk(x), xr)) -> X11.J(Tar.xs_stk(Tar.xs_set_cg(x, c)), xr):
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XO_POP(x: Tar.Xs, +ho: {X.xok(x) == True{} : Bool}) -> {X.xok(Tar.xs_pop(x)) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match stk:
        case Nil{}:
          ho
        case Con{p, t}:
          ho

def XO_PUSH(x: Tar.Xs, +n: String, +fd: U32, +ho: {X.xok(x) == True{} : Bool}) -> {X.xok(Tar.xs_push(x, n, fd)) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      ho

def XJ_PUSH(x: Tar.Xs, +n: String, +fd: U32, +xr: T.Xr, h: X11.J(Tar.Pd{n, fd} <> Tar.xs_stk(x), xr)) -> X11.J(Tar.xs_stk(Tar.xs_push(x, n, fd)), xr):
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XO_DEFER(x: Tar.Xs, d: Tar.Dm, +ho: {X.xok(x) == True{} : Bool}, +hd: {X.dms_ok([d]) == True{} : Bool}) -> {X.xok(Tar.xs_defer(x, d)) == True{} : Bool}:
  match x:
    case Tar.Xs{+on, stk, +defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match d:
        case Tar.Dm{+cs, m, dev, ino}:
          G.AND(on, Bool.and(M.cs_ok(cs), X.dms_ok(defer)), F1.andl(on, X.dms_ok(defer), ho),
            G.AND(M.cs_ok(cs), X.dms_ok(defer), F1.andl(M.cs_ok(cs), True{}, hd), F1.andr(on, X.dms_ok(defer), ho)))

def XJ_DEFER(x: Tar.Xs, +d: Tar.Dm, +xr: T.Xr, h: X11.J(Tar.xs_stk(x), xr)) -> X11.J(Tar.xs_stk(Tar.xs_defer(x, d)), xr):
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

# Moves without a change
# ----------------------

# a message, the member skipped (xs_bad)
def SKIPB(+line: String, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.FxQ{Tar.QSay{line}, Tar.XoSkip{}, mc, Tar.xs_bad(x)}, k, xr):
  (Unit{}, +v => a => (B3(True{}, X.xok(Tar.xs_bad(x)), X.cxok(k), {==}, XO_BAD(x, ho), hk), XJ_BAD(x, xr, h)))

def XFAIL(+mc: Tar.Mc, +x: Tar.Xs, +what: String, +e: U32, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_fail(mc, x, what, e), k, xr):
  (Unit{}, +v => a => (B3(True{}, X.xok(Tar.xs_bad(x)), X.cxok(k), {==}, XO_BAD(x, ho), hk), XJ_BAD(x, xr, h)))

def FXSKIP(+x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.fxs(x, k, xr):
  match k:
    case Tar.CxWalk{y, src, f, o, vb, off, size, n}:
      G.AND(X.xok(x), B.jb(Tar.xs_stk(x), xr), ho, X11.J2JB(Tar.xs_stk(x), xr, h))
    case Tar.CxFin{+rest, code, line, f, o}:
      (hk, G.AND(X.xok(x), B.jb(Tar.xs_stk(x), xr), ho, X11.J2JB(Tar.xs_stk(x), xr, h)))

# A member's moves
# ----------------

def XLMETA_M(m: Hd.Mh, +mc: Tar.Mc, +x: Tar.Xs, +sm: U32, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_lmeta_m(m, mc, x, sm), k, xr):
  match m:
    case Hd.Mh{path, kind, +mode, +uid, +gid, size, +mtime, +ns, uname, gname, link, maj, min}:
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
        JJ.JX_LMETA(x, xr, Tar.mc_last(mc), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, Tar.u_nz(sm), mode, mtime, ns, XM.MSAFE(mc, hm), h)))

def XLMETA(+mc: Tar.Mc, +x: Tar.Xs, +sm: U32, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_lmeta(mc, x, sm), k, xr):
  XLMETA_M(Tar.mc_m(mc), mc, x, sm, k, xr, ho, hk, hm, h)

# a mknodat at the top (XoFinal, no data descriptor)
def MKNOD(+t: U32, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.FxQ{Tar.QMknodAt{Tar.xs_top(x), Tar.mc_last(mc), t, mode, maj, min}, Tar.XoFinal{}, mc, x}, k, xr):
  (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
    (JR0(Tar.mh_kind(Tar.mc_m(mc)), v, Tar.xs_stk(x), h48), JJ.JX_MKNOD(x, xr, Tar.mc_last(mc), Tar.m_nk(t), mode, maj, min, XM.MSAFE(mc, hm), h))))

def XNODU(fifo: Bool, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.fxk(Tar.x_nod_u(fifo, mode, maj, min, mc, x), k, xr):
  match fifo:
    case True{}:
      MKNOD(4, mode, maj, min, mc, x, k, xr, ho, hk, hm, h48, h)
    case False{}:
      SKIPB("tar: " ++ Tar.mc_raw(mc) ++ ": Cannot mknod: Operation not permitted", mc, x, k, xr, ho, hk, h)

def XNODR(root: Bool, +kk: U32, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.fxk(Tar.x_nod_r(root, kk, mode, maj, min, mc, x), k, xr):
  match root:
    case True{}:
      MKNOD(Tar.pick(U32.is_eq(kk, 54), 4, Tar.pick(U32.is_eq(kk, 51), 5, 6)), mode, maj, min, mc, x, k, xr, ho, hk, hm, h48, h)
    case False{}:
      XNODU(U32.is_eq(kk, 54), mode, maj, min, mc, x, k, xr, ho, hk, hm, h48, h)

def XNOD(m: Hd.Mh, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.fxk(Tar.x_nod(m, mc, x), k, xr):
  match m:
    case Hd.Mh{path, +kind, +mode, uid, gid, size, mtime, ns, uname, gname, link, +maj, +min}:
      XNODR(Tar.xs_root(x), kind, mode, maj, min, mc, x, k, xr, ho, hk, hm, h48, h)

def XSYM(nul: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.fxk(Tar.x_sym(nul, mc, x), k, xr):
  match nul:
    case True{}:
      SKIPB("tar: skipping " ++ Tar.mc_raw(mc) ++ ": symlink target with a NUL byte", mc, x, k, xr, ho, hk, h)
    case False{}:
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
        (JR0(Tar.mh_kind(Tar.mc_m(mc)), v, Tar.xs_stk(x), h48), JJ.JX_SYM(x, xr, Tar.mh_link(Tar.mc_m(mc)), Tar.mc_last(mc), XM.MSAFE(mc, hm), h))))

# a link target's parent opened (any directory): its descriptor is no
# stack word
def LT(+stk: List<&2, Tar.Pd>, +tfds: List<&2, U32>, +xr: T.Xr, +d: M.Dir, +c: String, +v: Tar.Av, +hn: {X11.ntf(stk, tfds) == True{} : Bool},
    a: X11.aoko(T.QOpen{d, c, M.fl_dir(), 0}, xr, v), h: X11.J(stk, xr))
    -> X11.JB(Bool.and(X11.ntf(stk, tfds), X11.jf(v, stk)), stk, T.xstep(xr, T.QOpen{d, c, M.fl_dir(), 0})):
  match h:
    case (+hx, r):
      (G.AND(X11.ntf(stk, tfds), X11.jf(v, stk), hn, JJ.JF_DIR(v, stk, xr, d, c, a, hx)), JJ.JTOPEN(stk, xr, d, c, (hx, r)))

# a hard link: its target's parents opened from the current directory,
# then linkat
def XLINK_GO(todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr,
    +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +ht: {M.all_safe(todo) == True{} : Bool}, +hl: {M.safe_c(tlast) == True{} : Bool}, +hn: {X11.ntf(Tar.xs_stk(x), tfds) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_link_go(todo, tfds, tlast, mc, x), k, xr):
  match todo:
    case Nil{}:
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
        (hn, JJ.JX_LINK(x, xr, Tar.m_dir(Tar.tfd_top(tfds)), tlast, Tar.mc_last(mc), XM.MSAFE(mc, hm), h))))
    case Con{+c, +t}:
      +q = Bool.and(M.all_safe(t), M.safe_c(tlast))
      ((True{}, ({==}, {==})), +v => a => (B3(Bool.and(X.mok(mc), q), X.xok(x), X.cxok(k),
          G.AND(X.mok(mc), q, hm, G.AND(M.all_safe(t), M.safe_c(tlast), F1.andr(M.safe_c(c), M.all_safe(t), ht), hl)), ho, hk),
        LT(Tar.xs_stk(x), tfds, xr, Tar.m_dir(Tar.tfd_top(tfds)), c, v, hn, a, h)))

def XTCLOSE(tfds: List<&2, U32>, ok: Bool, +err: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr,
    +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, +hn: {X11.ntf(Tar.xs_stk(x), tfds) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_tclose(tfds, ok, err, mc, x), k, xr):
  match tfds, ok:
    case Con{+h0, +t}, True{}:
      +stk = Tar.xs_stk(x)
      +g = T.gnot(S8.sg(stk), U32.to_nat(h0))
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
        (F1.andr(g, X11.ntf(stk, t), hn), JJ.JCLOSEN(stk, xr, U32.to_nat(h0), F1.andl(g, X11.ntf(stk, t), hn), h))))
    case Con{+h0, +t}, False{}:
      +stk = Tar.xs_stk(x)
      +g = T.gnot(S8.sg(stk), U32.to_nat(h0))
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
        (F1.andr(g, X11.ntf(stk, t), hn), JJ.JCLOSEN(stk, xr, U32.to_nat(h0), F1.andl(g, X11.ntf(stk, t), hn), h))))
    case Nil{}, True{}:
      FXSKIP(x, k, xr, ho, hk, h)
    case Nil{}, False{}:
      XFAIL(mc, x, "Cannot hard link", err, k, xr, ho, hk, h)

def XLS(bad: Bool, +tc: List<&2, String>, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hb: {(Tar.has_dd(tc) || Tar.lnil(tc)) == bad : Bool}, +hp: {N.allp(tc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.fxk(Tar.x_link_start(bad, tc, mc, x), k, xr):
  match bad:
    case True{}:
      SKIPB("tar: skipping " ++ Tar.mc_raw(mc) ++ ": unsafe hard link target", mc, x, k, xr, ho, hk, h)
    case False{}:
      +hcs = N.CSOK(tc, hp, N.OR_F2(Tar.has_dd(tc), Tar.lnil(tc), hb), N.OR_F1(Tar.has_dd(tc), Tar.lnil(tc), hb))
      XLINK_GO(Tar.ini(tc), [], Tar.lst(tc), mc, x, k, xr, ho, hk, hm,
        N.ALL_INI(tc, F1.andr(Bool.not(List.is_empty(&2, String, tc)), M.all_safe(tc), hcs)), N.LST(tc, hcs), {==}, h)

def XMAKE(dir: Bool, sym: Bool, hl: Bool, nod: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hd: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) == dir : Bool}, +hs: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 50) == sym : Bool},
    +hn: {(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 54) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52)) == nod : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_make(dir, sym, hl, nod, mc, x), k, xr):
  match dir, sym, hl, nod:
    case True{}, s, l, n:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk), (JR0(kd, v, Tar.xs_stk(x), XM.K48(kd, 53, hd, {==})),
        JJ.JX_MKDIR(x, xr, Tar.mc_last(mc), 448, XM.MSAFE(mc, hm), h))))
    case False{}, True{}, l, n:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      XSYM(Tar.has_nul(Tar.mh_link(Tar.mc_m(mc))), mc, x, k, xr, ho, hk, hm, XM.K48(kd, 50, hs, {==}), h)
    case False{}, False{}, True{}, n:
      +tc = Tar.comps(Tar.mh_link(Tar.mc_m(mc)))
      XLS(Tar.has_dd(tc) || Tar.lnil(tc), tc, mc, x, k, xr, ho, hk, hm, {==}, N.COMPS(Tar.mh_link(Tar.mc_m(mc))), h)
    case False{}, False{}, False{}, True{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      XNOD(Tar.mc_m(mc), mc, x, k, xr, ho, hk, hm, XM.NOD48(U32.is_eq(kd, 54), U32.is_eq(kd, 51), U32.is_eq(kd, 52), kd, {==}, {==}, {==}, hn), h)
    case False{}, False{}, False{}, False{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      ((False{}, ({==}, {==})), +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk),
        JJ.JCREATE(U32.is_eq(kd, 48), x, xr, Tar.mc_last(mc), v, XM.MSAFE(mc, hm), a, h)))

def XCREATE(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_create(mc, x), k, xr):
  +kd = Tar.mh_kind(Tar.mc_m(mc))
  XMAKE(U32.is_eq(kd, 53), U32.is_eq(kd, 50), U32.is_eq(kd, 49), U32.is_eq(kd, 54) || U32.is_eq(kd, 51) || U32.is_eq(kd, 52), mc, x, k, xr, ho, hk, hm, {==}, {==}, {==}, h)

# the name's unlink at the top (XoUnlink)
def UNL(+rm: U32, +b: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.FxQ{Tar.QUnlinkAt{Tar.xs_top(x), Tar.mc_last(mc), rm}, Tar.XoUnlink{b}, mc, x}, k, xr):
  (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk), JJ.JX_UNL(x, xr, Tar.mc_last(mc), Tar.u_nz(rm), XM.MSAFE(mc, hm), h)))

def XSELF(same: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_self(same, mc, x), k, xr):
  match same:
    case True{}:
      SKIPB("tar: " ++ Tar.mc_raw(mc) ++ ": Skipping hardlink pointing to itself", mc, x, k, xr, ho, hk, h)
    case False{}:
      UNL(0, False{}, mc, x, k, xr, ho, hk, hm, h)

# a member's last step: a directory's mkdir (XoFinal), the end pass's stat
# of the name (XoFinSt), or a link to itself / the old name's unlink
def XFINAL(fin: Bool, dir: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hd: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) == dir : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_final(fin, dir, mc, x), k, xr):
  match fin, dir:
    case True{}, d:
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk), h))
    case False{}, True{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      (Unit{}, +v => a => (B3(X.mok(mc), X.xok(x), X.cxok(k), hm, ho, hk), (JR0(kd, v, Tar.xs_stk(x), XM.K48(kd, 53, hd, {==})),
        JJ.JX_MKDIR(x, xr, Tar.mc_last(mc), 448, XM.MSAFE(mc, hm), h))))
    case False{}, False{}:
      +mm = Tar.mc_m(mc)
      XSELF(U32.is_eq(Tar.mh_kind(mm), 49) && M.seq(Tar.comps(Tar.mh_link(mm)), Tar.mc_comps(mc)), mc, x, k, xr, ho, hk, hm, h)

# x_go
# ----

# a parent's open asked at the top (again: after its mkdir)
def OPEN(+again: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hh: {M.safe_c(Tar.mc_head(mc)) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr)) -> X11.gx(Tar.QOpenAt{Tar.xs_top(x), Tar.mc_head(mc), 49, 0}, mc, Tar.XoOpenP{again}, x, k, xr):
  +c = Tar.mc_head(mc)
  ((True{}, ({==}, {==})), +v => a => (B3(Bool.and(X.mok(mc), M.safe_c(c)), X.xok(x), X.cxok(k), G.AND(X.mok(mc), M.safe_c(c), hm, hh), ho, hk),
    JJ.JOPEN(x, xr, c, v, hh, a, h)))

def XGO(mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, h: X11.J(Tar.xs_stk(x), xr))
    -> X11.fxk(Tar.x_go(mc, x), k, xr):
  match mc:
    case Tar.Mc{+m, todo, +last, +comps, pops, +off, +fin, +raw, +dev, +ino}:
      match todo, pops:
        case td, 1n+p:
          (Unit{}, +v => a => (B3(X.mok(Tar.Mc{m, td, last, comps, p, off, fin, raw, dev, ino}), X.xok(Tar.xs_pop(x)), X.cxok(k), hm, XO_POP(x, ho), hk),
            JJ.JPOP(x, Tar.xs_top(x), xr, {==}, h)))
        case Con{+c, +t}, 0n:
          +mc2 = {Tar.Mc{m, Con{c, t}, last, comps, 0n, off, fin, raw, dev, ino} : Tar.Mc}
          +hs = F1.andl(M.all_safe(Con{c, t}), Bool.and(M.safe_c(last), M.cs_ok(comps)), hm)
          +hh = F1.andl(M.safe_c(c), M.all_safe(t), hs)
          ((True{}, ({==}, {==})), +v => a => (B3(Bool.and(X.mok(mc2), M.safe_c(c)), X.xok(x), X.cxok(k), G.AND(X.mok(mc2), M.safe_c(c), hm, hh), ho, hk),
            JJ.JOPEN(x, xr, c, v, hh, a, h)))
        case Nil{}, 0n:
          XFINAL(fin, U32.is_eq(Tar.mh_kind(m), 53), Tar.Mc{m, [], last, comps, 0n, off, fin, raw, dev, ino}, x, k, xr, ho, hk, hm, {==}, h)
