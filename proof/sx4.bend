# tar_safe_any on the real machine, layer 4: the fs layer's moves that
# make a member (x_go's closes and opens of parents, x_final, x_create,
# x_make with its mkdirat / symlinkat / linkat chain / mknodat / O_CREAT
# open, the metadata-by-name call, the failure and skip messages). Each
# lemma: from the machine's part (xr: the open parents are the trace's,
# its Xs is tar x's), safe names (X.mok) and a fine continuation, the
# move's request keeps the trace safe and its next state holds the
# invariant (X.fxk).
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst1.bend as S1
import ./fst4.bend as G
import ./sx1.bend as S
import ./sx2.bend as X
import ./sx3.bend as N
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# the machine's part of a state: its open parents are the trace's
def xr(+x: Tar.Xs, +H: List<&2, T.Hd>) -> Bool:
  Bool.and(S.sub(H, X.hx(x)), X.xok(x))

# Glue
# ----

def AND4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool}) -> {Bool.and(Bool.and(a, b), Bool.and(c, d)) == True{} : Bool}:
  G.AND(Bool.and(a, b), Bool.and(c, d), G.AND(a, b, ha, hb), G.AND(c, d, hc, hd))

def XRS(+x: Tar.Xs, +H: List<&2, T.Hd>, +h: {xr(x, H) == True{} : Bool}) -> {S.sub(H, X.hx(x)) == True{} : Bool}:
  F1.andl(S.sub(H, X.hx(x)), X.xok(x), h)

def XRO(+x: Tar.Xs, +H: List<&2, T.Hd>, +h: {xr(x, H) == True{} : Bool}) -> {X.xok(x) == True{} : Bool}:
  F1.andr(S.sub(H, X.hx(x)), X.xok(x), h)

# an SX state whose answer opens nothing
def SBP(+x: Tar.Xs, +H: List<&2, T.Hd>, +W: Bool, +K: Bool, +h: {xr(x, H) == True{} : Bool}, +hw: {W == True{} : Bool}, +hk: {K == True{} : Bool})
    -> {Bool.and(Bool.and(S.sub(H, X.hx(x)), W), Bool.and(X.xok(x), K)) == True{} : Bool}:
  AND4(S.sub(H, X.hx(x)), W, X.xok(x), K, XRS(x, H, h), hw, XRO(x, H, h), hk)

# a request allowed: the trace goes on with X
def NXCK(b: Bool, +X2: List<&2, T.Hd>, -mc: Tar.Mc, -xo: Tar.Xo, -x: Tar.Xs, -c: Bool, -v: Tar.Av, +hb: {b == True{} : Bool},
    h: {Bool.and(X.sbx(xo, mc, v, X.hx(x), X2), Bool.and(X.xok(x), c)) == True{} : Bool}) -> X.nxs(T.ck(b, X2), mc, xo, x, c, v):
  match b:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft(X.nxs(T.ck(False{}, X2), mc, xo, x, c, v), hb)

def SUB_NIL(H: List<&2, T.Hd>) -> {S.sub(H, Nil{}) == True{} : Bool}:
  match H:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def MSAFE(+mc: Tar.Mc, +h: {X.mok(mc) == True{} : Bool}) -> {M.safe_c(Tar.mc_last(mc)) == True{} : Bool}:
  match mc:
    case Tar.Mc{m, todo, +last, +comps, pops, off, fin, raw, dev, ino}:
      F1.andl(M.safe_c(last), M.cs_ok(comps), F1.andr(M.all_safe(todo), Bool.and(M.safe_c(last), M.cs_ok(comps)), h))

# Xs moves
# --------

def XR_BAD(x: Tar.Xs, +H: List<&2, T.Hd>, +h: {xr(x, H) == True{} : Bool}) -> {xr(Tar.xs_bad(x), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XR_CU(x: Tar.Xs, +c: Tar.Ic, +H: List<&2, T.Hd>, +h: {xr(x, H) == True{} : Bool}) -> {xr(Tar.xs_set_cu(x, c), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XR_CG(x: Tar.Xs, +c: Tar.Ic, +H: List<&2, T.Hd>, +h: {xr(x, H) == True{} : Bool}) -> {xr(Tar.xs_set_cg(x, c), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XR_PUSH(x: Tar.Xs, +n: String, +fd: U32, +H: List<&2, T.Hd>, +h: {Bool.and(S.sub(H, T.Hd{U32.to_nat(fd), True{}, False{}} <> X.hx(x)), X.xok(x)) == True{} : Bool}) -> {xr(Tar.xs_push(x, n, fd), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XR_DEFER.go(d: Tar.Dm, +on: Bool, +defer: List<&2, Tar.Dm>, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +h: {Bool.and(S.sub(H, R), Bool.and(on, X.dms_ok(defer))) == True{} : Bool}, +hd: {X.dms_ok([d]) == True{} : Bool})
    -> {Bool.and(S.sub(H, R), Bool.and(on, X.dms_ok(d <> defer))) == True{} : Bool}:
  match d:
    case Tar.Dm{+cs, m, dev, ino}:
      +h2 = F1.andr(S.sub(H, R), Bool.and(on, X.dms_ok(defer)), h)
      G.AND(S.sub(H, R), Bool.and(on, Bool.and(M.cs_ok(cs), X.dms_ok(defer))), F1.andl(S.sub(H, R), Bool.and(on, X.dms_ok(defer)), h),
        G.AND(on, Bool.and(M.cs_ok(cs), X.dms_ok(defer)), F1.andl(on, X.dms_ok(defer), h2),
          G.AND(M.cs_ok(cs), X.dms_ok(defer), F1.andl(M.cs_ok(cs), True{}, hd), F1.andr(on, X.dms_ok(defer), h2))))

def XR_DEFER(x: Tar.Xs, +d: Tar.Dm, +H: List<&2, T.Hd>, +h: {xr(x, H) == True{} : Bool}, +hd: {X.dms_ok([d]) == True{} : Bool}) -> {xr(Tar.xs_defer(x, d), H) == True{} : Bool}:
  match x:
    case Tar.Xs{+on, +stk, +defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      XR_DEFER.go(d, on, defer, H, X.hpd(stk), h, hd)

# Directory arguments
# -------------------

def DPK(b: Bool, +d: U32, +H: List<&2, T.Hd>, +h: {T.hdir(H, U32.to_nat(d)) == True{} : Bool}) -> {T.dok(Bool.pick(M.Dir, b, M.DCwd{}, M.DFd{U32.to_nat(d)}), H) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

# the innermost open parent (or the current directory)
def DTOP(x: Tar.Xs, +H: List<&2, T.Hd>, +s: {S.sub(H, X.hx(x)) == True{} : Bool}) -> {T.dok(Tar.m_dir(Tar.xs_top(x)), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match stk:
        case Nil{}:
          {==}
        case Con{Tar.Pd{n, +fd}, +t}:
          DPK(U32.is_eq(fd, 4294967295), fd, H, S.SUB_DIR(H, U32.to_nat(fd), X.hpd(t), s))

# a link target's innermost open parent
def DTF(tfds: List<&2, U32>, +R: List<&2, T.Hd>, +H: List<&2, T.Hd>, +s: {S.sub(H, List.append(&2, T.Hd, X.htf(tfds), R)) == True{} : Bool}) -> {T.dok(Tar.m_dir(Tar.tfd_top(tfds)), H) == True{} : Bool}:
  match tfds:
    case Nil{}:
      {==}
    case Con{+fd, +t}:
      DPK(U32.is_eq(fd, 4294967295), fd, H, S.SUB_DIR(H, U32.to_nat(fd), List.append(&2, T.Hd, X.htf(t), R), s))

# Opens
# -----

def HO49.go(b: Bool, +k: U32, +x: U32, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +s: {S.sub(H, R) == True{} : Bool})
    -> {S.sub(T.h_open(Tar.m_fl(49), Bool.pick(M.Rs, b, M.ROk{U32.to_nat(x)}, M.RErr{Tar.kind_er(k)}), H), List.append(&2, T.Hd, X.hk0(b, x, True{}), R)) == True{} : Bool}:
  match b:
    case True{}:
      S.SUB_CONS(T.Hd{U32.to_nat(x), True{}, False{}}, H, R, s)
    case False{}:
      s

# an O_DIRECTORY|O_NOFOLLOW open's answer: its descriptor tracked if kind 0
def HO49(v: Tar.Av, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +s: {S.sub(H, R) == True{} : Bool})
    -> {S.sub(T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hk(True{}, v), R)) == True{} : Bool}:
  match v:
    case Tar.VKv{+k, +x}:
      HO49.go(U32.is_eq(k, 0), k, x, H, R, s)
    case Tar.VNum{e}:
      s
    case Tar.VWho{u}:
      s
    case Tar.VWr{e}:
      s
    case Tar.VNo{}:
      s

def HO30.go(b: Bool, +k: U32, +x: U32, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +s: {S.sub(H, R) == True{} : Bool})
    -> {S.sub(T.h_open(Tar.m_fl(30), Bool.pick(M.Rs, b, M.ROk{U32.to_nat(x)}, M.RErr{Tar.kind_er(k)}), H), List.append(&2, T.Hd, X.hk0(b, x, False{}), R)) == True{} : Bool}:
  match b:
    case True{}:
      S.SUB_CONS(T.Hd{U32.to_nat(x), False{}, True{}}, H, R, s)
    case False{}:
      s

def HO30W.go(b: Bool, +k: U32, +x: U32, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +s: {S.sub(H, R) == True{} : Bool})
    -> {S.sub(T.h_open(Tar.m_fl(30), Bool.pick(M.Rs, b, M.ROk{U32.to_nat(x)}, M.RErr{Tar.kind_er(k)}), H), R) == True{} : Bool}:
  match b:
    case True{}:
      S.SUB_WEAK(T.Hd{U32.to_nat(x), False{}, True{}}, H, R, s)
    case False{}:
      s

# an O_CREAT|O_EXCL open's answer: tracked when the member is a regular
# file (the machine writes its data there), else forgotten
def HO30(reg: Bool, v: Tar.Av, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +s: {S.sub(H, R) == True{} : Bool})
    -> {S.sub(T.h_open(Tar.m_fl(30), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hreg(reg, v), R)) == True{} : Bool}:
  match reg:
    case True{}:
      match v:
        case Tar.VKv{+k, +x}:
          HO30.go(U32.is_eq(k, 0), k, x, H, R, s)
        case Tar.VNum{e}:
          s
        case Tar.VWho{u}:
          s
        case Tar.VWr{e}:
          s
        case Tar.VNo{}:
          s
    case False{}:
      match v:
        case Tar.VKv{+k, +x}:
          HO30W.go(U32.is_eq(k, 0), k, x, H, R, s)
        case Tar.VNum{e}:
          s
        case Tar.VWho{u}:
          s
        case Tar.VWr{e}:
          s
        case Tar.VNo{}:
          s

# Kinds
# -----

def K48(+kd: U32, +c: U32, +h: {U32.is_eq(kd, c) == True{} : Bool}, +hc: {U32.is_eq(c, 48) == False{} : Bool}) -> {U32.is_eq(kd, 48) == False{} : Bool}:
  +e = Equal.sym(U32, kd, c, Nt.ueq(kd, c, h))
  {
    %e : {U32.is_eq(_, 48) == False{} : Bool}
    hc
  : {U32.is_eq(kd, 48) == False{} : Bool}}

# no regular file's descriptor once a non-regular member is made
def FIN0(+kd: U32, -v: Tar.Av, +R: List<&2, T.Hd>, +H: List<&2, T.Hd>, +hb: {U32.is_eq(kd, 48) == False{} : Bool}, +s: {S.sub(H, R) == True{} : Bool})
    -> {S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(kd, 48), v), R)) == True{} : Bool}:
  +e = Equal.sym(Bool, U32.is_eq(kd, 48), False{}, hb)
  {
    %e : {S.sub(H, List.append(&2, T.Hd, X.hreg(_, v), R)) == True{} : Bool}
    s
  : {S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(kd, 48), v), R)) == True{} : Bool}}

# A member's moves
# ----------------

def ATX(+x: Tar.Xs, +mc: Tar.Mc, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}) -> {T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H) == True{} : Bool}:
  S1.ATOK(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H, DTOP(x, H, XRS(x, H, hr)), MSAFE(mc, hm))

# a non-regular member made: no descriptor tracked
def FINAT(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +v: Tar.Av, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool})
    -> {X.sb(Tar.SX{mc, Tar.XoFinal{}, x, k}, v, H) == True{} : Bool}:
  AND4(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v), X.hx(x))), X.mok(mc), X.xok(x), X.cxok(k),
    FIN0(Tar.mh_kind(Tar.mc_m(mc)), v, X.hx(x), H, h48, XRS(x, H, hr)), hm, XRO(x, H, hr), hk)

def FINAT2(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +v: Tar.Av, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool}, +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool})
    -> {X.sb(Tar.SX{mc, Tar.XoDir2{}, x, k}, v, H) == True{} : Bool}:
  AND4(S.sub(H, List.append(&2, T.Hd, X.hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v), X.hx(x))), X.mok(mc), X.xok(x), X.cxok(k),
    FIN0(Tar.mh_kind(Tar.mc_m(mc)), v, X.hx(x), H, h48, XRS(x, H, hr)), hm, XRO(x, H, hr), hk)

def XFAIL(+mc: Tar.Mc, +x: Tar.Xs, +what: String, +e: U32, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}) -> X.fxk(Tar.x_fail(mc, x, what, e), k, H):
  +v => SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XR_BAD(x, H, hr), {==}, hk)

def FXSKIP(+x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}) -> X.fxs(x, k, H):
  match k:
    case Tar.CxWalk{y, src, f, o, vb, off, size, n}:
      hr
    case Tar.CxFin{+rest, code, line, f, o}:
      G.AND(X.rd(Tar.WEnd{}, x, H), X.dms_ok(rest), hr, hk)

def XLMETA_M(m: Hd.Mh, +mc: Tar.Mc, +x: Tar.Xs, +sm: U32, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_lmeta_m(m, mc, x, sm), k, H):
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoMeta{}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk))

def XLMETA(+mc: Tar.Mc, +x: Tar.Xs, +sm: U32, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_lmeta(mc, x, sm), k, H):
  XLMETA_M(Tar.mc_m(mc), mc, x, sm, k, H, hr, hk, hm)

def XNODU(fifo: Bool, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}) -> X.fxk(Tar.x_nod_u(fifo, mode, maj, min, mc, x), k, H):
  match fifo:
    case True{}:
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoFinal{}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), FINAT(mc, x, k, v, H, hr, hk, hm, h48))
    case False{}:
      +v => SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XR_BAD(x, H, hr), {==}, hk)

def XNODR(root: Bool, +kk: U32, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}) -> X.fxk(Tar.x_nod_r(root, kk, mode, maj, min, mc, x), k, H):
  match root:
    case True{}:
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoFinal{}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), FINAT(mc, x, k, v, H, hr, hk, hm, h48))
    case False{}:
      XNODU(U32.is_eq(kk, 54), mode, maj, min, mc, x, k, H, hr, hk, hm, h48)

def XNOD(m: Hd.Mh, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}) -> X.fxk(Tar.x_nod(m, mc, x), k, H):
  match m:
    case Hd.Mh{path, +kind, +mode, uid, gid, size, mtime, ns, uname, gname, link, +maj, +min}:
      XNODR(Tar.xs_root(x), kind, mode, maj, min, mc, x, k, H, hr, hk, hm, h48)

def XSYM(nul: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +h48: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48) == False{} : Bool}) -> X.fxk(Tar.x_sym(nul, mc, x), k, H):
  match nul:
    case True{}:
      +v => SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XR_BAD(x, H, hr), {==}, hk)
    case False{}:
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoFinal{}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), FINAT(mc, x, k, v, H, hr, hk, hm, h48))

# a hard link: its target's parents opened from the current directory,
# then linkat
def XLINK_GO(todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hT: {S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +ht: {M.all_safe(todo) == True{} : Bool}, +hl: {M.safe_c(tlast) == True{} : Bool}) -> X.fxk(Tar.x_link_go(todo, tfds, tlast, mc, x), k, H):
  match todo:
    case Nil{}:
      +R = X.hx(x)
      +hx2 = S.SUB_APP(X.htf(tfds), R, H, hT)
      +v => NXCK(Bool.and(T.at_ok(Tar.m_dir(Tar.tfd_top(tfds)), tlast, H), T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H)), H, mc, Tar.XoLink{tfds}, x, X.cxok(k), v,
        G.AND(T.at_ok(Tar.m_dir(Tar.tfd_top(tfds)), tlast, H), T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H),
          S1.ATOK(Tar.m_dir(Tar.tfd_top(tfds)), tlast, H, DTF(tfds, R, H, hT), hl),
          S1.ATOK(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H, DTOP(x, H, hx2), MSAFE(mc, hm))),
        AND4(S.sub(H, List.append(&2, T.Hd, X.htf(tfds), R)), X.mok(mc), X.xok(x), X.cxok(k), hT, hm, ho, hk))
    case Con{+c, +t}:
      +R = X.hx(x)
      +R2 = List.append(&2, T.Hd, X.htf(tfds), R)
      +v => NXCK(Bool.and(T.at_ok(Tar.m_dir(Tar.tfd_top(tfds)), c, H), T.fl_nf(Tar.m_fl(49))), T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), mc, Tar.XoLinkT{t, tfds, tlast}, x, X.cxok(k), v,
        G.AND(T.at_ok(Tar.m_dir(Tar.tfd_top(tfds)), c, H), T.fl_nf(Tar.m_fl(49)), S1.ATOK(Tar.m_dir(Tar.tfd_top(tfds)), c, H, DTF(tfds, R, H, hT), F1.andl(M.safe_c(c), M.all_safe(t), ht)), {==}),
        AND4(S.sub(T.h_open(Tar.m_fl(49), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hk(True{}, v), R2)), Bool.and(X.mok(mc), Bool.and(M.all_safe(t), M.safe_c(tlast))), X.xok(x), X.cxok(k),
          HO49(v, H, R2, hT),
          G.AND(X.mok(mc), Bool.and(M.all_safe(t), M.safe_c(tlast)), hm, G.AND(M.all_safe(t), M.safe_c(tlast), F1.andr(M.safe_c(c), M.all_safe(t), ht), hl)),
          ho, hk))

def XTCLOSE(tfds: List<&2, U32>, ok: Bool, +err: U32, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hT: {S.sub(H, List.append(&2, T.Hd, X.htf(tfds), X.hx(x))) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_tclose(tfds, ok, err, mc, x), k, H):
  match tfds, ok:
    case Con{+h, +t}, True{}:
      +v => AND4(S.sub(T.hrm(H, U32.to_nat(h)), List.append(&2, T.Hd, X.htf(t), X.hx(x))), X.mok(mc), X.xok(x), X.cxok(k),
        S.SUB_HRM(H, U32.to_nat(h), True{}, False{}, List.append(&2, T.Hd, X.htf(t), X.hx(x)), hT), hm, ho, hk)
    case Con{+h, +t}, False{}:
      +v => AND4(S.sub(T.hrm(H, U32.to_nat(h)), List.append(&2, T.Hd, X.htf(t), X.hx(x))), X.mok(mc), X.xok(x), X.cxok(k),
        S.SUB_HRM(H, U32.to_nat(h), True{}, False{}, List.append(&2, T.Hd, X.htf(t), X.hx(x)), hT), hm, ho, hk)
    case Nil{}, True{}:
      FXSKIP(x, k, H, G.AND(S.sub(H, X.hx(x)), X.xok(x), hT, ho), hk)
    case Nil{}, False{}:
      XFAIL(mc, x, "Cannot hard link", err, k, H, G.AND(S.sub(H, X.hx(x)), X.xok(x), hT, ho), hk)

def XLS(bad: Bool, +tc: List<&2, String>, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hb: {(Tar.has_dd(tc) || Tar.lnil(tc)) == bad : Bool}, +hp: {N.allp(tc) == True{} : Bool}) -> X.fxk(Tar.x_link_start(bad, tc, mc, x), k, H):
  match bad:
    case True{}:
      +v => SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XR_BAD(x, H, hr), {==}, hk)
    case False{}:
      +hcs = N.CSOK(tc, hp, N.OR_F2(Tar.has_dd(tc), Tar.lnil(tc), hb), N.OR_F1(Tar.has_dd(tc), Tar.lnil(tc), hb))
      XLINK_GO(Tar.ini(tc), [], Tar.lst(tc), mc, x, k, H, XRS(x, H, hr), XRO(x, H, hr), hk, hm,
        N.ALL_INI(tc, F1.andr(Bool.not(List.is_empty(&2, String, tc)), M.all_safe(tc), hcs)), N.LST(tc, hcs))

def NOD48(a: Bool, b: Bool, c: Bool, +kd: U32, +ha: {U32.is_eq(kd, 54) == a : Bool}, +hb: {U32.is_eq(kd, 51) == b : Bool}, +hc: {U32.is_eq(kd, 52) == c : Bool}, +h: {(a || b || c) == True{} : Bool})
    -> {U32.is_eq(kd, 48) == False{} : Bool}:
  match a, b, c:
    case True{}, y, z:
      K48(kd, 54, ha, {==})
    case False{}, True{}, z:
      K48(kd, 51, hb, {==})
    case False{}, False{}, True{}:
      K48(kd, 52, hc, {==})
    case False{}, False{}, False{}:
      Arr.C1.Bool.clash.ft({U32.is_eq(kd, 48) == False{} : Bool}, h)

def XMAKE(dir: Bool, sym: Bool, hl: Bool, nod: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hd: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) == dir : Bool}, +hs: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 50) == sym : Bool},
    +hn: {(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 54) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52)) == nod : Bool})
    -> X.fxk(Tar.x_make(dir, sym, hl, nod, mc, x), k, H):
  match dir, sym, hl, nod:
    case True{}, s, h, n:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoDir2{}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), FINAT2(mc, x, k, v, H, hr, hk, hm, K48(kd, 53, hd, {==})))
    case False{}, True{}, h, n:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      XSYM(Tar.has_nul(Tar.mh_link(Tar.mc_m(mc))), mc, x, k, H, hr, hk, hm, K48(kd, 50, hs, {==}))
    case False{}, False{}, True{}, n:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      +tc = Tar.comps(Tar.mh_link(Tar.mc_m(mc)))
      XLS(Tar.has_dd(tc) || Tar.lnil(tc), tc, mc, x, k, H, hr, hk, hm, {==}, N.COMPS(Tar.mh_link(Tar.mc_m(mc))))
    case False{}, False{}, False{}, True{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      XNOD(Tar.mc_m(mc), mc, x, k, H, hr, hk, hm, NOD48(U32.is_eq(kd, 54), U32.is_eq(kd, 51), U32.is_eq(kd, 52), kd, {==}, {==}, {==}, hn))
    case False{}, False{}, False{}, False{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      +v => NXCK(Bool.and(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), T.fl_nf(Tar.m_fl(30))), T.h_open(Tar.m_fl(30), Tar.av_kv(v), H), mc, Tar.XoFinal{}, x, X.cxok(k), v,
        G.AND(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), T.fl_nf(Tar.m_fl(30)), ATX(x, mc, H, hr, hm), {==}),
        AND4(S.sub(T.h_open(Tar.m_fl(30), Tar.av_kv(v), H), List.append(&2, T.Hd, X.hreg(U32.is_eq(kd, 48), v), X.hx(x))), X.mok(mc), X.xok(x), X.cxok(k),
          HO30(U32.is_eq(kd, 48), v, H, X.hx(x), XRS(x, H, hr)), hm, XRO(x, H, hr), hk))

def XCREATE(+mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_create(mc, x), k, H):
  +kd = Tar.mh_kind(Tar.mc_m(mc))
  XMAKE(U32.is_eq(kd, 53), U32.is_eq(kd, 50), U32.is_eq(kd, 49), U32.is_eq(kd, 54) || U32.is_eq(kd, 51) || U32.is_eq(kd, 52), mc, x, k, H, hr, hk, hm, {==}, {==}, {==})

# a hard link to its own name: skipped with a message (x_self)
def XSELF(same: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool})
    -> X.fxk(Tar.x_self(same, mc, x), k, H):
  match same:
    case True{}:
      +v => SBP(Tar.xs_bad(x), H, True{}, X.cxok(k), XR_BAD(x, H, hr), {==}, hk)
    case False{}:
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoUnlink{False{}}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk))

# a member's last step: a directory's mkdir (XoFinal), the end pass's stat
# of the name (XoFinSt), or a link to itself / the old name's unlink
def XFINAL(fin: Bool, dir: Bool, +mc: Tar.Mc, +x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>, +hr: {xr(x, H) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, +hm: {X.mok(mc) == True{} : Bool},
    +hd: {U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) == dir : Bool})
    -> X.fxk(Tar.x_final(fin, dir, mc, x), k, H):
  match fin, dir:
    case True{}, d:
      +v => SBP(x, H, X.mok(mc), X.cxok(k), hr, hm, hk)
    case False{}, True{}:
      +kd = Tar.mh_kind(Tar.mc_m(mc))
      +v => NXCK(T.at_ok(Tar.m_dir(Tar.xs_top(x)), Tar.mc_last(mc), H), H, mc, Tar.XoFinal{}, x, X.cxok(k), v, ATX(x, mc, H, hr, hm), FINAT(mc, x, k, v, H, hr, hk, hm, K48(kd, 53, hd, {==})))
    case False{}, False{}:
      +mm = Tar.mc_m(mc)
      XSELF(U32.is_eq(Tar.mh_kind(mm), 49) && M.seq(Tar.comps(Tar.mh_link(mm)), Tar.mc_comps(mc)), mc, x, k, H, hr, hk, hm)
