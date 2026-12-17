# tar_safe_any on the real machine, layer 2: the invariant.
#
# A state of tar x (core.bend's St) waiting for its answer a tracks the
# handles it will hold once a is in (hs): its open parents (Xs.stk,
# O_DIRECTORY|O_NOFOLLOW descriptors), a hard-link target's parents (tfds),
# the descriptor its member's data goes to (Want's WData, from an
# O_CREAT|O_EXCL open), and the descriptor an open it asked gives (an AKv
# answer of kind 0). The run's trace has those as a subsequence (S.sub)
# of its handle list (T.tstate); the names it will use are safe single
# components (mok: the member's comps, parents to open and last; a link
# target's; the deferred directories', dms_ok) and its Xs is the one tar
# x made (on).
#
# gok(g, H): a step's Go{q, st} with the trace's handles H: whatever the
# answer a0 the filesystem gives (or, for a request that is no fs call,
# the answer the run gives), the trace stays safe (nh: T.step of the
# request as fs_rq maps it, with the answer as ft_of reads it) and st
# with the answer the machine reads (ma) holds its invariant again (sa).
# A member's start (SXEntW, waiting for QEntry's answer) carries its next
# request and state: their gx.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./sx1.bend as S
import ../../bend2-libs/u64/u64.bend as U64

# Handles
# -------

def hpd(stk: List<&2, Tar.Pd>) -> List<&2, T.Hd>:
  match stk:
    case Nil{}:
      []
    case Con{Tar.Pd{n, fd}, t}:
      T.Hd{U32.to_nat(fd), True{}, False{}} <> hpd(t)

def htf(fs: List<&2, U32>) -> List<&2, T.Hd>:
  match fs:
    case Nil{}:
      []
    case Con{fd, t}:
      T.Hd{U32.to_nat(fd), True{}, False{}} <> htf(t)

def hx(x: Tar.Xs) -> List<&2, T.Hd>:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      hpd(stk)

def hw(w: Tar.Want) -> List<&2, T.Hd>:
  match w:
    case Tar.WHead{t}:
      []
    case Tar.WData{fd, m, left, t, pad}:
      [T.Hd{U32.to_nat(fd), False{}, True{}}]
    case Tar.WSkip{left, t, pad}:
      []
    case Tar.WEnd{}:
      []
    case Tar.WMeta{m, t}:
      []

# an open's answer: kind 0 gives descriptor v (a directory's, or a
# created file's)
def hk0(ok: Bool, +v: U32, +dir: Bool) -> List<&2, T.Hd>:
  match ok:
    case True{}:
      [T.Hd{U32.to_nat(v), dir, Bool.not(dir)}]
    case False{}:
      []

def hk(+dir: Bool, v: Tar.Av) -> List<&2, T.Hd>:
  match v:
    case Tar.VKv{k, x}:
      hk0(U32.is_eq(k, 0), x, dir)
    case Tar.VNum{e}:
      []
    case Tar.VWho{u}:
      []
    case Tar.VWr{e}:
      []
    case Tar.VNo{}:
      []

# a regular file's create (O_CREAT|O_EXCL) answered
def hreg(reg: Bool, v: Tar.Av) -> List<&2, T.Hd>:
  match reg:
    case True{}:
      hk(False{}, v)
    case False{}:
      []

# Names
# -----

def dms_ok(ds: List<&2, Tar.Dm>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Tar.Dm{cs, m, dev, ino}, t}:
      Bool.and(M.cs_ok(cs), dms_ok(t))

def xok(x: Tar.Xs) -> Bool:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      Bool.and(on, dms_ok(defer))

def mok(mc: Tar.Mc) -> Bool:
  match mc:
    case Tar.Mc{m, todo, last, comps, pops, off, fin, raw, dev, ino}:
      Bool.and(M.all_safe(todo), Bool.and(M.safe_c(last), M.cs_ok(comps)))

def cxok(k: Tar.Cx) -> Bool:
  match k:
    case Tar.CxWalk{a, src, f, o, v, off, size, n}:
      True{}
    case Tar.CxFin{rest, code, line, f, o}:
      dms_ok(rest)

# an fs-layer move's state: the handles its answer leaves open above
# Xs.stk's (R) are the trace's (H), and its names are safe (a parent's
# open or mkdir: the parent it is for, mc_head, too)
def sbx(xo: Tar.Xo, +mc: Tar.Mc, v: Tar.Av, +R: List<&2, T.Hd>, +H: List<&2, T.Hd>) -> Bool:
  match xo:
    case Tar.XoSay{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoClose{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoOpenP{again}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, hk(True{}, v), R)), Bool.and(mok(mc), M.safe_c(Tar.mc_head(mc))))
    case Tar.XoMkdirP{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), Bool.and(mok(mc), M.safe_c(Tar.mc_head(mc))))
    case Tar.XoFinal{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v), R)), mok(mc))
    case Tar.XoDirSt{made}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoDir2{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, hreg(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v), R)), mok(mc))
    case Tar.XoFinSt{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoUnlink{rmdir}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoMeta{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoErr{line}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), True{})
    case Tar.XoSkip{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), True{})
    case Tar.XoLinkT{todo, +tfds, tlast}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, hk(True{}, v), List.append(&2, T.Hd, htf(tfds), R))), Bool.and(mok(mc), Bool.and(M.all_safe(todo), M.safe_c(tlast))))
    case Tar.XoLink{tfds}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, htf(tfds), R)), mok(mc))
    case Tar.XoTClose{tfds, ok, err}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, htf(tfds), R)), mok(mc))
    case Tar.XoUid{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))
    case Tar.XoGid{}:
      Bool.and(S.sub(H, List.append(&2, T.Hd, [], R)), mok(mc))

# The state invariant
# -------------------

# a reading state: its Want's descriptor and the open parents tracked
def rd(w: Tar.Want, +x: Tar.Xs, +H: List<&2, T.Hd>) -> Bool:
  Bool.and(S.sub(H, List.append(&2, T.Hd, hw(w), hx(x))), xok(x))

def sb(st: Tar.St, v: Tar.Av, +H: List<&2, T.Hd>) -> Bool:
  match st:
    case Tar.SX{+mc, xo, +x, k}:
      Bool.and(sbx(xo, mc, v, hx(x), H), Bool.and(xok(x), cxok(k)))
    case Tar.SOArr{w, src, f, o, +x, vb}:
      rd(w, x, H)
    case Tar.SOIn2{w, base, keep, want, path, f, o, +x, vb}:
      rd(w, x, H)
    case Tar.SOFeed{w, s, start, k, path, f, o, +x, vb}:
      rd(w, x, H)
    case Tar.SOFeedIn{w, s, off, start, k, path, f, o, +x, vb}:
      rd(w, x, H)
    case Tar.SOYield{w, s, path, f, o, +x, vb}:
      rd(w, x, H)
    case Tar.SOWin{w, y, src, o, +x, vb}:
      rd(w, x, H)
    case Tar.SORd{w, q, path, o, +x, vb}:
      rd(w, x, H)
    case Tar.SXMeta{fd, w, y, src, f, o, +x, vb}:
      Bool.and(S.sub(H, T.Hd{U32.to_nat(fd), False{}, True{}} <> List.append(&2, T.Hd, hw(w), hx(x))), xok(x))
    case Tar.SXClose{w, y, src, f, o, +x, vb}:
      rd(w, x, H)
    case Tar.SXStop{+x, line, f, o}:
      rd(Tar.WEnd{}, x, H)
    case Tar.SXIn{gz, +x, vb}:
      rd(Tar.WEnd{}, x, H)
    case Tar.SXOpen{gz, +x, vb}:
      rd(Tar.WEnd{}, x, H)
    case Tar.SXSize{gz, +x, vb, path}:
      rd(Tar.WEnd{}, x, H)
    case Tar.SXFirst{gz, +x, vb, path, size, k}:
      rd(Tar.WEnd{}, x, H)
    case Tar.SXWho{gz, vb, file}:
      True{}
    case Tar.SEnd{}:
      True{}
    case Tar.SDie{}:
      True{}
    case _:
      False{}

# an answer as the trace reads it (core.bend's ans_split)
def psnd(p: Tar.Ans & Tar.Av) -> Tar.Av:
  match p:
    case (b, v):
      v

def view(a: Tar.Ans) -> Tar.Av:
  psnd(Tar.ans_split(a))

# the trace's handles after a request and its answer (None: unsafe)
def nhf(f: Tar.Fq, +v: Tar.Av, +H: List<&2, T.Hd>) -> Maybe<&2, List<&2, T.Hd>>:
  match f:
    case Tar.FqRq{+r}:
      T.step(r, Tar.ft_of(r, v), H)
    case Tar.FqWrite{+r, y}:
      T.step(r, Tar.ft_of(r, v), H)
    case Tar.FqNo{q}:
      Some{H}

# (a data write is allowed on a tracked write descriptor whatever its
# bytes: stated without fs_rq's rb_go, which would need the array)
def nh(q: Tar.Req, +v: Tar.Av, +H: List<&2, T.Hd>) -> Maybe<&2, List<&2, T.Hd>>:
  match q:
    case Tar.QWrite{+fd, a, start, n}:
      T.ck(T.hwr(H, U32.to_nat(fd)), H)
    case q2:
      nhf(Tar.fs_rq(q2), v, H)

# the next state SX{mc, xo, x, k}'s invariant, from the trace's handles
# after its request (k only through c = cxok(k): a continuation's arrays
# do not matter)
def nxs(m: Maybe<&2, List<&2, T.Hd>>, mc: Tar.Mc, xo: Tar.Xo, x: Tar.Xs, c: Bool, v: Tar.Av) -> Type:
  match m:
    case None{}:
      Empty
    case Some{H2}:
      {Bool.and(sbx(xo, mc, v, hx(x), H2), Bool.and(xok(x), c)) == True{} : Bool}

# an fs-layer request q, then SX{mc, xo, x, k}
def gx(q: Tar.Req, mc: Tar.Mc, xo: Tar.Xo, x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  @+v: Tar.Av -> nxs(nh(q, v, H), mc, xo, x, cxok(k), v)

# a member's start: its next move
def fxw(r: Tar.Fx, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      gx(q, mc, xo, x, k, H)
    case Tar.FxSkip{x}:
      Unit
    case Tar.FxData{x, fd, m}:
      Unit

def sa(st: Tar.St, v: Tar.Av, +H: List<&2, T.Hd>) -> Type:
  match st:
    case Tar.SXEntW{r, k}:
      fxw(r, k, H)
    case s:
      {sb(s, v, H) == True{} : Bool}

def nxa(m: Maybe<&2, List<&2, T.Hd>>, st: Tar.St, v: Tar.Av) -> Type:
  match m:
    case None{}:
      Empty
    case Some{H2}:
      sa(st, v, H2)

# a state's invariant after a request (SX's in gx's form)
def nxg(m: Maybe<&2, List<&2, T.Hd>>, st: Tar.St, v: Tar.Av) -> Type:
  match st:
    case Tar.SX{mc, xo, x, k}:
      nxs(m, mc, xo, x, cxok(k), v)
    case s:
      nxa(m, s, v)

def gok(g: Tar.Go, +H: List<&2, T.Hd>) -> Type:
  match g:
    case Tar.Go{q, st}:
      @+v: Tar.Av -> nxg(nh(q, v, H), st, v)

# a Go with its invariant, handed on as a value with its equation (Go is
# a Type: a lemma that looks into it cannot also give it back)
def GQ(g0: Tar.Go, +H: List<&2, T.Hd>) -> Type:
  Sigma<&1, &1, Tar.Go, g => Sigma<&1, &1, {g0 == g : Tar.Go}, _ => gok(g, H)>>

# an fs-layer move (x_ans and its helpers) with its continuation k: a
# request, the member done (skipped: x_out walks on, or the deferred pass
# goes on), or a regular file's data to write
def fxs(+x: Tar.Xs, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  match k:
    case Tar.CxWalk{y, src, f, o, v, off, size, n}:
      {rd(Tar.WEnd{}, x, H) == True{} : Bool}
    case Tar.CxFin{rest, code, line, f, o}:
      {Bool.and(rd(Tar.WEnd{}, x, H), dms_ok(rest)) == True{} : Bool}

def fxd(+x: Tar.Xs, +fd: U32, +m: Hd.Mh, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  match k:
    case Tar.CxWalk{y, src, f, o, v, off, size, n}:
      {rd(Tar.WData{fd, m, U64.zero(), 0, 0}, x, H) == True{} : Bool}
    case Tar.CxFin{rest, code, line, f, o}:
      Unit

def fxk(r: Tar.Fx, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      gx(q, mc, xo, x, k, H)
    case Tar.FxSkip{x}:
      fxs(x, k, H)
    case Tar.FxData{x, fd, m}:
      fxd(x, fd, m, k, H)

# Small facts
# -----------

# a member's start answered: its next move
def XQ(r: Tar.Fx, k: Tar.Cx, +H: List<&2, T.Hd>, h: fxw(r, k, H)) -> gok(Tar.x_q(r, k), H):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      +v => h(v)
    case Tar.FxSkip{x}:
      +v => {==}
    case Tar.FxData{x, fd, m}:
      +v => {==}
