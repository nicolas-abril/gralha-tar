# tar_safe on the real machine, layer 11: the invariant of a state of tar x
# run against the model (OqM), over the replay of its trace.
#
# The replay xr = fst.bend's xrun(tr, w0) of the trace so far. A state
# waiting for its answer v holds: its open parents (Xs.stk) are fine in
# xr (J: the replay's log is all inside, the stack's ghosts walk, its words
# are not AT_FDCWD, the replay's ghost of each word is the stack's path);
# the descriptors it holds besides (a member's data descriptor: Want's
# WData, SXMeta's fd; a hard-link target's parents: tfds; an open's answer
# that will become one) are no stack word; the names it will use are safe
# (sx2's mok, dms_ok, xok, cxok, unchanged). An open of a parent answered
# VKv{0, fd} (XoOpenP) is the new top: J of Pd{name, fd} <> stk.
#
# gok(g, xr): a step's Go{q, st}: q is one of the machine's own requests
# (qsh: its opens are O_DIRECTORY|O_NOFOLLOW (49, mode 0) or
# O_CREAT|O_EXCL|O_WRONLY|O_NOFOLLOW (30, mode 384); no QPut/QAppend), and
# for every answer view v the run can give (aok: an open answered with
# kind 0 gives a descriptor fd = from_nat(n) that the model's open in the
# replay gave too, ROk{n}, and the word holds, fd_fits n), st holds its
# invariant with v after the replay takes q (nq: xstep; a data write for
# whatever bytes; a request that is no fs call leaves xr).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../hdr.bend as Hd
import ./fst6.bend as X6
import ./sx2.bend as X
import ./sx8.bend as S8
import ./sx9.bend as S9
import ../../bend2-libs/u64/u64.bend as U64

# The stack
# ---------

def J(+stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  Sigma<&1, &1, {S9.xs_ok(stk, xr) == True{} : Bool}, _ => Sigma<&1, &1, {S9.swa(stk) == True{} : Bool}, _ => S8.gin(stk, X6.xgs(xr))>>

# a fact b, and the stack fine
def JB(b: Bool, +stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  Sigma<&1, &1, {b == True{} : Bool}, _ => J(stk, xr)>

# no tfd is a stack word
def ntf(+stk: List<&2, Tar.Pd>, fs: List<&2, U32>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{fd, t}:
      Bool.and(T.gnot(S8.sg(stk), U32.to_nat(fd)), ntf(stk, t))

# an open's answer: kind 0 gives a descriptor that is no stack word
def jf0(b: Bool, +fd: U32, +stk: List<&2, Tar.Pd>) -> Bool:
  match b:
    case True{}:
      T.gnot(S8.sg(stk), U32.to_nat(fd))
    case False{}:
      True{}

def jf(v: Tar.Av, +stk: List<&2, Tar.Pd>) -> Bool:
  match v:
    case Tar.VKv{+k, +fd}:
      jf0(U32.is_eq(k, 0), fd, stk)
    case Tar.VNum{e}:
      True{}
    case Tar.VWho{u}:
      True{}
    case Tar.VWr{e}:
      True{}
    case Tar.VNo{}:
      True{}

# a regular file's create (its descriptor is the member's data's)
def jr(reg: Bool, v: Tar.Av, +stk: List<&2, Tar.Pd>) -> Bool:
  match reg:
    case True{}:
      jf(v, stk)
    case False{}:
      True{}

# a parent's open answered: kind 0 pushes it
def jo0(b: Bool, +h: String, +fd: U32, +stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  match b:
    case True{}:
      J(Tar.Pd{h, fd} <> stk, xr)
    case False{}:
      J(stk, xr)

def jo(v: Tar.Av, +h: String, +stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  match v:
    case Tar.VKv{+k, +fd}:
      jo0(U32.is_eq(k, 0), h, fd, stk, xr)
    case Tar.VNum{e}:
      J(stk, xr)
    case Tar.VWho{u}:
      J(stk, xr)
    case Tar.VWr{e}:
      J(stk, xr)
    case Tar.VNo{}:
      J(stk, xr)

# An fs-layer move's state
# ------------------------

# its names (sx2.sbx's name part)
def nb(xo: Tar.Xo, +mc: Tar.Mc) -> Bool:
  match xo:
    case Tar.XoSay{}:
      X.mok(mc)
    case Tar.XoClose{}:
      X.mok(mc)
    case Tar.XoOpenP{again}:
      Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc)))
    case Tar.XoMkdirP{}:
      Bool.and(X.mok(mc), M.safe_c(Tar.mc_head(mc)))
    case Tar.XoFinal{}:
      X.mok(mc)
    case Tar.XoDirSt{made}:
      X.mok(mc)
    case Tar.XoDir2{}:
      X.mok(mc)
    case Tar.XoFinSt{}:
      X.mok(mc)
    case Tar.XoUnlink{rmdir}:
      X.mok(mc)
    case Tar.XoMeta{}:
      X.mok(mc)
    case Tar.XoErr{line}:
      True{}
    case Tar.XoSkip{}:
      True{}
    case Tar.XoLinkT{todo, tfds, tlast}:
      Bool.and(X.mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast)))
    case Tar.XoLink{tfds}:
      X.mok(mc)
    case Tar.XoTClose{tfds, ok, err}:
      X.mok(mc)
    case Tar.XoUid{}:
      X.mok(mc)
    case Tar.XoGid{}:
      X.mok(mc)

# its descriptors once the answer v is in
def tx(xo: Tar.Xo, +mc: Tar.Mc, v: Tar.Av, +stk: List<&2, Tar.Pd>, +xr: T.Xr) -> Type:
  match xo:
    case Tar.XoSay{}:
      J(stk, xr)
    case Tar.XoClose{}:
      J(stk, xr)
    case Tar.XoOpenP{again}:
      jo(v, Tar.mc_head(mc), stk, xr)
    case Tar.XoMkdirP{}:
      J(stk, xr)
    case Tar.XoFinal{}:
      JB(jr(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v, stk), stk, xr)
    case Tar.XoDirSt{made}:
      J(stk, xr)
    case Tar.XoDir2{}:
      JB(jr(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v, stk), stk, xr)
    case Tar.XoFinSt{}:
      J(stk, xr)
    case Tar.XoUnlink{rmdir}:
      J(stk, xr)
    case Tar.XoMeta{}:
      J(stk, xr)
    case Tar.XoErr{line}:
      J(stk, xr)
    case Tar.XoSkip{}:
      J(stk, xr)
    case Tar.XoLinkT{todo, tfds, tlast}:
      JB(Bool.and(ntf(stk, tfds), jf(v, stk)), stk, xr)
    case Tar.XoLink{tfds}:
      JB(ntf(stk, tfds), stk, xr)
    case Tar.XoTClose{tfds, ok, err}:
      JB(ntf(stk, tfds), stk, xr)
    case Tar.XoUid{}:
      J(stk, xr)
    case Tar.XoGid{}:
      J(stk, xr)

# SX{mc, xo, x, k}'s invariant (k only through c = X.cxok(k))
def nxs(+xr: T.Xr, +mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, +c: Bool, v: Tar.Av) -> Type:
  Sigma<&1, &1, {Bool.and(nb(xo, mc), Bool.and(X.xok(x), c)) == True{} : Bool}, _ => tx(xo, mc, v, Tar.xs_stk(x), xr)>

# The state invariant
# -------------------

# a reading state's Want: its data descriptor is no stack word
def wd(w: Tar.Want, +stk: List<&2, Tar.Pd>) -> Bool:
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

def rd(w: Tar.Want, +x: Tar.Xs, +xr: T.Xr) -> Type:
  Sigma<&1, &1, {Bool.and(wd(w, Tar.xs_stk(x)), X.xok(x)) == True{} : Bool}, _ => J(Tar.xs_stk(x), xr)>

# SXMeta: the data descriptor whose metadata is set too
def rdm(+fd: U32, w: Tar.Want, +x: Tar.Xs, +xr: T.Xr) -> Type:
  Sigma<&1, &1, {Bool.and(T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd)), Bool.and(wd(w, Tar.xs_stk(x)), X.xok(x))) == True{} : Bool}, _ => J(Tar.xs_stk(x), xr)>

def ai(+xr: T.Xr) -> Type:
  {T.all_inside(X6.xms(xr)) == True{} : Bool}

def sb(st: Tar.St, v: Tar.Av, +xr: T.Xr) -> Type:
  match st:
    case Tar.SX{+mc, xo, +x, k}:
      nxs(xr, mc, xo, x, X.cxok(k), v)
    case Tar.SOArr{w, src, f, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SOIn2{w, base, keep, want, path, f, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SOFeed{w, s, start, k, path, f, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SOFeedIn{w, s, off, start, k, path, f, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SOYield{w, s, path, f, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SOWin{w, y, src, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SORd{w, q, path, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SXMeta{+fd, w, y, src, f, o, +x, vb}:
      rdm(fd, w, x, xr)
    case Tar.SXClose{w, y, src, f, o, +x, vb}:
      rd(w, x, xr)
    case Tar.SXStop{+x, line, f, o}:
      rd(Tar.WEnd{}, x, xr)
    case Tar.SXIn{gz, +x, vb}:
      rd(Tar.WEnd{}, x, xr)
    case Tar.SXSize{gz, +x, vb, path}:
      rd(Tar.WEnd{}, x, xr)
    case Tar.SXFirst{gz, +x, vb, path, size, k}:
      rd(Tar.WEnd{}, x, xr)
    case Tar.SXWho{gz, vb, file}:
      ai(xr)
    case Tar.SEnd{}:
      ai(xr)
    case Tar.SDie{}:
      ai(xr)
    case _:
      Empty

# The answer
# ----------

# an open answered with kind 0: the replay's open gave the same descriptor
def ak(b: Bool, +fd: U32, +r: T.Rq, +xr: T.Xr) -> Type:
  match b:
    case True{}:
      Sigma<&1, &1, Nat, n => Sigma<&1, &1, {fd == U32.from_nat(n) : U32}, _ =>
        Sigma<&1, &1, {T.a_rs(T.ma_a(T.mans(X6.xps(xr), r))) == M.ROk{n} : M.Rs}, _ => {Tar.fd_fits(n) == True{} : Bool}>>>
    case False{}:
      Unit

def aoko(+r: T.Rq, +xr: T.Xr, v: Tar.Av) -> Type:
  match v:
    case Tar.VKv{+k, +fd}:
      ak(U32.is_eq(k, 0), fd, r, xr)
    case Tar.VNum{e}:
      Unit
    case Tar.VWho{u}:
      Unit
    case Tar.VWr{e}:
      Unit
    case Tar.VNo{}:
      Unit

def aok(q: Tar.Req, +xr: T.Xr, v: Tar.Av) -> Type:
  match q:
    case Tar.QOpenAt{+d, +name, +fl, +md}:
      aoko(T.QOpen{Tar.m_dir(d), name, Tar.m_fl(fl), md}, xr, v)
    case _:
      Unit

# the machine's requests: its opens' two forms; nothing put to a file
def qsh(q: Tar.Req) -> Type:
  match q:
    case Tar.QOpenAt{d, name, +fl, +md}:
      Sigma<&1, &1, Bool, b => Sigma<&1, &1, {fl == Bool.pick(U32, b, 49, 30) : U32}, _ => {md == Bool.pick(U32, b, 0, 384) : U32}>>
    case Tar.QPut{name, a, start, n}:
      Empty
    case Tar.QAppend{name, a, start, n}:
      Empty
    case _:
      Unit

# The next state, after the replay takes the request
# ---------------------------------------------------

def nqsf(f: Tar.Fq, +xr: T.Xr, +mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, +c: Bool, v: Tar.Av) -> Type:
  match f:
    case Tar.FqRq{+r}:
      nxs(T.xstep(xr, r), mc, xo, x, c, v)
    case Tar.FqWrite{+r, y}:
      nxs(T.xstep(xr, r), mc, xo, x, c, v)
    case Tar.FqNo{q}:
      nxs(xr, mc, xo, x, c, v)

def nqs(q: Tar.Req, +xr: T.Xr, +mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, +c: Bool, v: Tar.Av) -> Type:
  match q:
    case Tar.QWrite{+fd, a, start, n}:
      @+bs: List<&2, U32> -> nxs(T.xstep(xr, T.QWrite{U32.to_nat(fd), bs}), mc, xo, x, c, v)
    case q2:
      nqsf(Tar.fs_rq(q2), xr, mc, xo, x, c, v)

def gx(q: Tar.Req, +mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, k: Tar.Cx, +xr: T.Xr) -> Type:
  Sigma<&1, &1, qsh(q), _ => @+v: Tar.Av -> aok(q, xr, v) -> nqs(q, xr, mc, xo, x, X.cxok(k), v)>

def fxw(r: Tar.Fx, k: Tar.Cx, +xr: T.Xr) -> Type:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      gx(q, mc, xo, x, k, xr)
    case Tar.FxSkip{x}:
      ai(xr)
    case Tar.FxData{x, fd, m}:
      ai(xr)

def sa(st: Tar.St, v: Tar.Av, +xr: T.Xr) -> Type:
  match st:
    case Tar.SXEntW{r, k}:
      fxw(r, k, xr)
    case s:
      sb(s, v, xr)

def nxg(+xr: T.Xr, st: Tar.St, v: Tar.Av) -> Type:
  match st:
    case Tar.SX{+mc, xo, +x, k}:
      nxs(xr, mc, xo, x, X.cxok(k), v)
    case s:
      sa(s, v, xr)

def nqaf(f: Tar.Fq, +xr: T.Xr, st: Tar.St, v: Tar.Av) -> Type:
  match f:
    case Tar.FqRq{+r}:
      sa(st, v, T.xstep(xr, r))
    case Tar.FqWrite{+r, y}:
      sa(st, v, T.xstep(xr, r))
    case Tar.FqNo{q}:
      sa(st, v, xr)

def nqa(q: Tar.Req, +xr: T.Xr, st: Tar.St, v: Tar.Av) -> Type:
  match q:
    case Tar.QWrite{+fd, a, start, n}:
      @+bs: List<&2, U32> -> sa(st, v, T.xstep(xr, T.QWrite{U32.to_nat(fd), bs}))
    case q2:
      nqaf(Tar.fs_rq(q2), xr, st, v)

def nq(q: Tar.Req, +xr: T.Xr, st: Tar.St, v: Tar.Av) -> Type:
  match st:
    case Tar.SX{+mc, xo, +x, k}:
      nqs(q, xr, mc, xo, x, X.cxok(k), v)
    case s:
      nqa(q, xr, s, v)

def gok(g: Tar.Go, +xr: T.Xr) -> Type:
  match g:
    case Tar.Go{q, st}:
      Sigma<&1, &1, qsh(q), _ => @+v: Tar.Av -> aok(q, xr, v) -> nq(q, xr, st, v)>

def GQ(g0: Tar.Go, +xr: T.Xr) -> Type:
  Sigma<&1, &1, Tar.Go, g => Sigma<&1, &1, {g0 == g : Tar.Go}, _ => gok(g, xr)>>

def fxs(+x: Tar.Xs, k: Tar.Cx, +xr: T.Xr) -> Type:
  match k:
    case Tar.CxWalk{y, src, f, o, v, off, size, n}:
      rd(Tar.WEnd{}, x, xr)
    case Tar.CxFin{rest, code, line, f, o}:
      Sigma<&1, &1, {X.dms_ok(rest) == True{} : Bool}, _ => rd(Tar.WEnd{}, x, xr)>

def fxd(+x: Tar.Xs, +fd: U32, +m: Hd.Mh, k: Tar.Cx, +xr: T.Xr) -> Type:
  match k:
    case Tar.CxWalk{y, src, f, o, v, off, size, n}:
      rd(Tar.WData{fd, m, U64.zero(), 0, 0}, x, xr)
    case Tar.CxFin{rest, code, line, f, o}:
      Unit

def fxk(r: Tar.Fx, k: Tar.Cx, +xr: T.Xr) -> Type:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      gx(q, mc, xo, x, k, xr)
    case Tar.FxSkip{x}:
      fxs(x, k, xr)
    case Tar.FxData{x, fd, m}:
      fxd(x, fd, m, k, xr)

def XQ(r: Tar.Fx, k: Tar.Cx, +xr: T.Xr, h: fxw(r, k, xr)) -> GQ(Tar.x_q(r, k), xr):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      (Tar.Go{q, Tar.SX{mc, xo, x, k}}, ({==}, h))
    case Tar.FxSkip{x}:
      (Tar.x_q(Tar.FxSkip{x}, k), ({==}, (Unit{}, +v => a => h)))
    case Tar.FxData{x, fd, m}:
      (Tar.x_q(Tar.FxData{x, fd, m}, k), ({==}, (Unit{}, +v => a => h)))
