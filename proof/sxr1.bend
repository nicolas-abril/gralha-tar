# tar_safe_any on the real machine, the reader layer (session 2b), part 1:
# the per-Act obligation and the glue. The walk (pl_go and the functions
# it calls) looks at the window, reads the archive (QFill, QFillIn), asks
# yields (QThreads) and the member's start (QEntry): none of these is an
# fs call (fs_rq gives FqNo: the trace's handles stay H). Its only fs
# requests are the member data's QWrite and QFMeta on the data descriptor
# (tracked in Want's WData), and what the fs layer asks (x_fin's deferred
# pass, x_pick's member): those come from the fs layer's lemmas (sibling
# 2a), taken here as arguments of the interface types XFT and XPT.
#
# AK(act, x, H): a request (AcGo) keeps the trace safe and its next
# state holds the invariant (X.gok); a look at the window or at the gzip
# reader (AcWin, AcRd) has its want's descriptor and x's open parents
# tracked by the trace (X.rd).
import Base
import ../fst.bend as T
import ../core.bend as Tar
import ../hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./sx1.bend as S
import ./sx2.bend as X
import ./sx4.bend as R
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/gzip-frame/reader.bend as Rr

# what the walk does next, with its invariant: a request, its Go's proof
# only (KGo: the request is not needed to go on), or a look at the window
# or at the gzip reader, its parts at hand (the walk goes on with them)
# with the want's descriptor and x's open parents tracked
type Kd is Data:
  KGo{}
  KWin{}
  KRd{}

def go_of(act: Tar.Act) -> Tar.Go:
  match act:
    case Tar.AcGo{g}:
      g
    case Tar.AcWin{w, a, src}:
      Tar.die("")
    case Tar.AcRd{w, q, path}:
      Tar.die("")

def pk(k: Kd, act0: Tar.Act, +x: Tar.Xs, +H: List<&2, T.Hd>) -> Type:
  match k:
    case KGo{}:
      Sigma<&1, &1, {act0 == Tar.AcGo{go_of(act0)} : Tar.Act}, _ => X.gok(go_of(act0), H)>
    case KWin{}:
      Sigma<&1, &1, Tar.Want, w => Sigma<&1, &1, Array<U32>, a => Sigma<&1, &1, Tar.Src, src => Sigma<&1, &1, {act0 == Tar.AcWin{w, a, src} : Tar.Act}, _ => {X.rd(w, x, H) == True{} : Bool}>>>>
    case KRd{}:
      Sigma<&1, &1, Tar.Want, w => Sigma<&1, &1, Rr.Gq, q => Sigma<&1, &1, String, path => Sigma<&1, &1, {act0 == Tar.AcRd{w, q, path} : Tar.Act}, _ => {X.rd(w, x, H) == True{} : Bool}>>>>

def AK(act0: Tar.Act, +x: Tar.Xs, +H: List<&2, T.Hd>) -> Type:
  Sigma<&1, &1, Kd, k => pk(k, act0, x, H)>

# The fs layer's lemmas the reader needs (sibling 2a's, as arguments)
# -------------------------------------------------------------------

# the deferred pass, from any reading state
def XFT() -> Type:
  @+x: Tar.Xs -> @+line: String -> @+H: List<&2, T.Hd> -> @+h: {R.xr(x, H) == True{} : Bool} -> X.gok(Tar.x_fin(x, line), H)

# a member's start, as x_begin plans it
def XPT() -> Type:
  @+name: String -> @+m: Hd.Mh -> @+off: U32 -> @+v: Bool -> @+x: Tar.Xs -> @k: Tar.Cx -> @+H: List<&2, T.Hd> -> @+hr: {R.xr(x, H) == True{} : Bool} -> @+hk: {X.cxok(k) == True{} : Bool}
    -> X.fxk(Tar.x_pick(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x)), x), k, H)

# Glue
# ----

# a state whose invariant is False: any answer contradicts it
def ABS(m: Maybe<&2, List<&2, T.Hd>>, -st: Tar.St, -v: Tar.Av, -P: Type, h: X.nxa(m, st, v), k: @H2: List<&2, T.Hd> -> @h2: X.sa(st, v, H2) -> P) -> P:
  match m:
    case None{}:
      Empty.absurd(P, h)
    case Some{H2}:
      k(H2, h)

# Xs moves of the walk keep the machine's part
def XR_AT(x: Tar.Xs, +t: U32, +H: List<&2, T.Hd>, +h: {R.xr(x, H) == True{} : Bool}) -> {R.xr(Tar.xs_set_at(x, t), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XR_KV(x: Tar.Xs, +k: List<&2, Tar.Kv>, +H: List<&2, T.Hd>, +h: {R.xr(x, H) == True{} : Bool}) -> {R.xr(Tar.xs_set_kv(x, k), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

def XR_GL(x: Tar.Xs, +gs: String, +d: U32, +H: List<&2, T.Hd>, +h: {R.xr(x, H) == True{} : Bool}) -> {R.xr(Tar.xs_globals(gs, d, x), H) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      h

# a member's start answered takes its first fs move (x_q): its fxk gives
# what the start state needs
def FXW(r: Tar.Fx, -k: Tar.Cx, +H: List<&2, T.Hd>, h: X.fxk(r, k, H)) -> X.fxw(r, k, H):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      h
    case Tar.FxSkip{x}:
      Unit{}
    case Tar.FxData{x, fd, m}:
      Unit{}

def WRAP(g: Tar.Go, src: Tar.Src, f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, h: X.gok(g, H)) -> X.gok(Tar.wrap(g, src, f, o), H):
  match g:
    case Tar.Go{q, st}:
      match st:
        case Tar.SArgs{}:
          h
        case Tar.SEnv{}:
          h
        case Tar.SThreads{z1, z2, z3, z4, z5}:
          h
        case Tar.SMan{z1, z2, z3, z4}:
          h
        case Tar.SManSay{z1, z2, z3}:
          h
        case Tar.SCreated{z1, z2}:
          h
        case Tar.SHead{z1, z2}:
          h
        case Tar.SFillW{z1, z2, z3, z4, z5, z6, z7, z8, z9}:
          h
        case Tar.SPlainW{z1, z2, z3}:
          h
        case Tar.SParts{z1, z2, z3}:
          h
        case Tar.SXIn{z1, z2, z3}:
          h
        case Tar.SWalk{z1, z2, z3, z4, z5, z6, z7}:
          ABS(X.nh(q, Tar.VNo{}, H), Tar.SWalk{z1, z2, z3, z4, z5, z6, z7}, Tar.VNo{}, X.gok(Tar.wrap(Tar.Go{q, Tar.SWalk{z1, z2, z3, z4, z5, z6, z7}}, src, f, o), H), h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(X.gok(Tar.wrap(Tar.Go{q, Tar.SWalk{z1, z2, z3, z4, z5, z6, z7}}, src, f, o), H), e))
        case Tar.SXSay{z1, z2, z3, z4, z5, z6, z7, z8}:
          ABS(X.nh(q, Tar.VNo{}, H), Tar.SXSay{z1, z2, z3, z4, z5, z6, z7, z8}, Tar.VNo{}, X.gok(Tar.wrap(Tar.Go{q, Tar.SXSay{z1, z2, z3, z4, z5, z6, z7, z8}}, src, f, o), H), h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(X.gok(Tar.wrap(Tar.Go{q, Tar.SXSay{z1, z2, z3, z4, z5, z6, z7, z8}}, src, f, o), H), e))
        case Tar.SXPut{z1, z2, z3, z4, z5, z6}:
          +v => {==}
        case Tar.SLSize{z1}:
          h
        case Tar.SLFirst{z1, z2, z3}:
          h
        case Tar.SLNext{z1, z2, z3, z4}:
          h
        case Tar.SLHdr{z1, z2, z3, z4, z5}:
          h
        case Tar.SXSize{z1, z2, z3, z4}:
          h
        case Tar.SXFirst{z1, z2, z3, z4, z5, z6}:
          h
        case Tar.SOIn{z1, z2, z3, z4}:
          h
        case Tar.SLv{z1, z2, z3, z4}:
          ABS(X.nh(q, Tar.VNo{}, H), Tar.SLv{z1, z2, z3, z4}, Tar.VNo{}, X.gok(Tar.wrap(Tar.Go{q, Tar.SLv{z1, z2, z3, z4}}, src, f, o), H), h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(X.gok(Tar.wrap(Tar.Go{q, Tar.SLv{z1, z2, z3, z4}}, src, f, o), H), e))
        case Tar.SOArr{z1, z2, z3, z4, z5, z6}:
          h
        case Tar.SXa{z1, z2, z3, z4, z5, z6, z7, z8}:
          ABS(X.nh(q, Tar.VNo{}, H), Tar.SXa{z1, z2, z3, z4, z5, z6, z7, z8}, Tar.VNo{}, X.gok(Tar.wrap(Tar.Go{q, Tar.SXa{z1, z2, z3, z4, z5, z6, z7, z8}}, src, f, o), H), h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(X.gok(Tar.wrap(Tar.Go{q, Tar.SXa{z1, z2, z3, z4, z5, z6, z7, z8}}, src, f, o), H), e))
        case Tar.SXEnt{z1, z2, z3, z4, z5, z6}:
          ABS(X.nh(q, Tar.VNo{}, H), Tar.SXEnt{z1, z2, z3, z4, z5, z6}, Tar.VNo{}, X.gok(Tar.wrap(Tar.Go{q, Tar.SXEnt{z1, z2, z3, z4, z5, z6}}, src, f, o), H), h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(X.gok(Tar.wrap(Tar.Go{q, Tar.SXEnt{z1, z2, z3, z4, z5, z6}}, src, f, o), H), e))
        case Tar.SXEntW{z1, z2}:
          h
        case Tar.SX{z1, z2, z3, z4}:
          h
        case Tar.SXMeta{z1, z2, z3, z4, z5, z6, z7, z8}:
          h
        case Tar.SXClose{z1, z2, z3, z4, z5, z6, z7}:
          h
        case Tar.SXStop{z1, z2}:
          h
        case Tar.SXChk{z1, z2, z3}:
          h
        case Tar.SXChk2{z1, z2, z3}:
          h
        case Tar.SXWho{z1, z2, z3}:
          h
        case Tar.SOIn2{z1, z2, z3, z4, z5, z6, z7, z8, z9}:
          h
        case Tar.SOFeed{z1, z2, z3, z4, z5, z6, z7, z8, z9}:
          h
        case Tar.SOFeedIn{z1, z2, z3, z4, z5, z6, z7, z8, z9, z10}:
          h
        case Tar.SOYield{z1, z2, z3, z4, z5, z6, z7}:
          h
        case Tar.SOWin{z1, z2, z3, z4, z5, z6}:
          h
        case Tar.SORd{z1, z2, z3, z4, z5, z6}:
          h
        case Tar.SCrOut{z1, z2}:
          h
        case Tar.SCrId{z1, z2}:
          h
        case Tar.SCrHead{z1, z2}:
          h
        case Tar.SScan{z1, z2, z3, z4, z5}:
          h
        case Tar.SCRead{z1, z2, z3, z4, z5, z6, z7, z8, z9}:
          h
        case Tar.SCRd{z1, z2, z3, z4, z5, z6, z7, z8}:
          h
        case Tar.SCPlain{z1, z2, z3, z4}:
          h
        case Tar.SCParts{z1, z2, z3, z4}:
          h
        case Tar.SCTrail{z1}:
          h
        case Tar.SEnd{}:
          h
        case Tar.SDie{}:
          h

# The member a header gives (walk_next)
# -------------------------------------

def XBEGIN(r: Array<U32> & String, +g: U32, +x: Tar.Xs, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +v: Bool, src: Tar.Src, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xp: XPT()) -> X.gok(Tar.wrap(Tar.x_begin(r, g, x, name, size, kind, off, n, v), src, f, o), H):
  match r:
    case (a, +gs):
      +x2 = Tar.xs_globals(gs, (off - g : U32), x)
      +m = Tar.x_meta(gs, (off - g : U32), x2, name, size, kind)
      +u => FXW(Tar.x_pick(Tar.lnil(Tar.comps(name)), Tar.has_dd(Tar.comps(name)), v, Tar.mc_plan(m, Tar.comps(name), Tar.ini(Tar.comps(name)), Tar.lst(Tar.comps(name)), off, False{}, name, Tar.xs_stk(x2)), x2),
        Tar.CxWalk{a, src, f, o, v, off, size, n}, H,
        xp(name, m, off, v, x2, Tar.CxWalk{a, src, f, o, v, off, size, n}, H, XR_GL(x, gs, (off - g : U32), H, hr), {==}))

def WEMIT(x: Tar.Xs, +kind: U32, +v: Bool, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xp: XPT()) -> X.gok(Tar.wrap(Tar.walk_emit(Tar.xs_on(x), x, kind, v, p, a, name, size, off, n), src, f, o), H):
  match x:
    case Tar.Xs{on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      match on:
        case True{}:
          +g = Tar.pick(U32.is_le(at, off), at, off)
          XBEGIN(Ustar.bytes_str(a, g, (off + 512 - g : U32)), g, Tar.Xs{True{}, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}, name, size, kind, off, n, v, src, f, o, H, hr, xp)
        case False{}:
          Arr.C1.Bool.clash.ft(X.gok(Tar.wrap(Tar.walk_emit(False{}, Tar.Xs{False{}, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}, kind, v, p, a, name, size, off, n), src, f, o), H),
            R.XRO(Tar.Xs{False{}, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}, H, hr))

def WSUM(bad: Bool, +x: Tar.Xs, +kind: U32, +v: Bool, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> X.gok(Tar.wrap(Tar.walk_sum(bad, x, kind, v, p, a, name, size, off, n), src, f, o), H):
  match bad:
    case True{}:
      WRAP(Tar.x_fin(x, "tar: header checksum error"), src, f, o, H, xf(x, "tar: header checksum error", H, hr))
    case False{}:
      WEMIT(x, kind, v, p, a, name, size, off, n, src, f, o, H, hr, xp)

def WLIVE(end: Bool, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +x: Tar.Xs, +v: Bool, src: Tar.Src, +f: Nat, +o: U64.U64, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> X.gok(Tar.wrap(Tar.walk_live(end, p, a, name, size, kind, off, n, x, v), src, f, o), H):
  match end:
    case True{}:
      WRAP(Tar.x_fin(x, ""), src, f, o, H, xf(x, "", H, hr))
    case False{}:
      WSUM(U32.is_eq(kind, Ustar.bad_kind()), x, kind, v, p, a, name, size, off, n, src, f, o, H, hr, xf, xp)

# The refill
# ----------

# the window's first s bytes dropped: the want keeps its descriptor (the
# shifted want handed on with its equation)
def SHIFT(w: Tar.Want, +s: U32, +x: Tar.Xs, +H: List<&2, T.Hd>, +h: {X.rd(w, x, H) == True{} : Bool})
    -> Sigma<&1, &1, Tar.Want, y => Sigma<&1, &1, {Tar.w_shift(w, s) == y : Tar.Want}, _ => {X.rd(y, x, H) == True{} : Bool}>>:
  match w:
    case Tar.WHead{t}:
      (Tar.WHead{(t - s : U32)}, ({==}, h))
    case Tar.WData{fd, m, left, t, pad}:
      (Tar.WData{fd, m, left, (t - s : U32), pad}, ({==}, h))
    case Tar.WSkip{left, t, pad}:
      (Tar.WSkip{left, (t - s : U32), pad}, ({==}, h))
    case Tar.WEnd{}:
      (Tar.WEnd{}, ({==}, h))
    case Tar.WMeta{m, t}:
      (Tar.WMeta{m, (t - s : U32)}, ({==}, h))

def RDSH(w: Tar.Want, +s: U32, +x: Tar.Xs, +H: List<&2, T.Hd>, +h: {X.rd(w, x, H) == True{} : Bool}) -> {X.rd(Tar.w_shift(w, s), x, H) == True{} : Bool}:
  match w:
    case Tar.WHead{t}:
      h
    case Tar.WData{fd, m, left, t, pad}:
      h
    case Tar.WSkip{left, t, pad}:
      h
    case Tar.WEnd{}:
      h
    case Tar.WMeta{m, t}:
      h

def RFGZ(-w0: Tar.Want, q: Rr.Gq, path: String, +x: Tar.Xs, +H: List<&2, T.Hd>, c: Sigma<&1, &1, Tar.Want, y => Sigma<&1, &1, {w0 == y : Tar.Want}, _ => {X.rd(y, x, H) == True{} : Bool}>>)
    -> AK(Tar.AcRd{w0, q, path}, x, H):
  match c:
    case (y, p):
      match p:
        case (e, h):
          %Equal.sym(Tar.Want, w0, y, e) : AK(Tar.AcRd{_, q, path}, x, H)
          (KRd{}, (y, (q, (path, ({==}, h)))))

def REFILL(+f: Nat, +o: U64.U64, w: Tar.Want, +s: U32, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +h: {X.rd(w, x, H) == True{} : Bool}) -> AK(Tar.refill(f, o, w, s, a, src, x, v), x, H):
  match src:
    case Tar.CFile{n, +base, +size, path}:
      (KGo{}, ({==}, +u => RDSH(w, U64.clamp(U64.sub(size, base), s), x, H, h)))
    case Tar.CIn{+n, base, eof, path}:
      (KGo{}, ({==}, +u => RDSH(w, (Tar.umin(s, n) .&. 4294967292 : U32), x, H, h)))
    case Tar.CGz{gs, +n, eof, path}:
      RFGZ(Tar.w_shift(w, Rr.drop_for(n, s)), Tar.gz_next(a, gs, Rr.drop_for(n, s)), path, x, H, SHIFT(w, Rr.drop_for(n, s), x, H, h))

# Headers in the window (hd_*)
# ----------------------------

def HNAME(long: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, -x0: Tar.Xs, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_name(long, a, name, size, kind, off, n, src, f, o, x, v), x0, H):
  match long:
    case True{}:
      (KGo{}, ({==}, xf(x, "tar: a name longer than 65536 bytes", H, hr)))
    case False{}:
      (KGo{}, ({==}, WLIVE(False{}, 0n, a, name, size, kind, off, n, x, v, src, f, o, H, hr, xf, xp)))

def HKIND(meta: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +x0: Tar.Xs, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, +h0: {R.xr(x0, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_kind(meta, a, name, size, kind, off, n, src, f, o, x, v), x0, H):
  match meta:
    case True{}:
      (KWin{}, (Tar.WMeta{Tar.mx_new(), off}, (a, (src, ({==}, h0)))))
    case False{}:
      HNAME(U32.is_lt(65536, Ustar.slen(name, 0)), a, name, size, kind, off, n, src, f, o, x, v, x0, H, hr, xf, xp)

# (x0: the walk's Xs, x: walk_next's, the same but for at)
def HLIVE(h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +x0: Tar.Xs, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, +h0: {R.xr(x0, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_live(h, n, src, f, o, x, v), x0, H):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (KWin{}, (Tar.WEnd{}, (a, (src, ({==}, h0)))))
        case False{}:
          HKIND(Tar.meta_kind(kind), a, name, size, kind, off, n, src, f, o, x, v, x0, H, hr, h0, xf, xp)

def HIN(fits: Bool, far: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_in(fits, far, a, name, size, kind, off, end, t, n, src, f, o, x, v), x, H):
  match fits:
    case True{}:
      HLIVE(Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, Tar.xs_set_at(x, t), v, x, H, XR_AT(x, t, H, hr), hr, xf, xp)
    case False{}:
      match far:
        case True{}:
          REFILL(f, o, Tar.WHead{t}, t, a, src, x, v, H, hr)
        case False{}:
          (KGo{}, ({==}, xf(x, "tar: a header larger than the window", H, hr)))

def HFIT(h: Ustar.Hdr, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_fit(h, t, n, src, f, o, x, v), x, H):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, +end}:
      HIN(end || (U32.is_lt(off, 4294966784) && U32.is_le((off + 512 : U32), n)), U32.is_le(32768, t), a, name, size, kind, off, end, t, n, src, f, o, x, v, H, hr, xf, xp)

# a header near the window's end with damage held back (src_held: the
# source is the same either way, only the flag is looked at)
def HHELD(r: Tar.Src & Bool, a: Array<U32>, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_held(r, a, t, n, f, o, x, v), x, H):
  match r:
    case (src, h):
      match h:
        case True{}:
          HLIVE(Ustar.header_at_x(a, t, n), n, src, f, o, Tar.xs_set_at(x, t), v, x, H, XR_AT(x, t, H, hr), hr, xf, xp)
        case False{}:
          REFILL(f, o, Tar.WHead{t}, t, a, src, x, v, H, hr)

def HGO(eof: Bool, room: Bool, a: Array<U32>, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.hd_go(eof, room, a, t, n, src, f, o, x, v), x, H):
  match eof:
    case True{}:
      HLIVE(Ustar.header_at_x(a, t, n), n, src, f, o, Tar.xs_set_at(x, t), v, x, H, XR_AT(x, t, H, hr), hr, xf, xp)
    case False{}:
      match room:
        case True{}:
          HFIT(Ustar.header_at_x(a, t, n), t, n, src, f, o, x, v, H, hr, xf, xp)
        case False{}:
          HHELD(Tar.src_held(src), a, t, n, f, o, x, v, H, hr, xf, xp)

# Pax and GNU headers read as a stream (mt_*)
# -------------------------------------------

def MTMEM(m: Tar.Mx, h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.mt_member(m, h, n, src, f, o, x, v), x, H):
  match m:
    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err, +kv}:
      match h:
        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
          (KGo{}, ({==}, WLIVE(False{}, 0n, a, Ustar.pick_s(hp, Ustar.srev(path, ""), name), Bool.pick(U64.U64, hs, msize, size), kind, off, n, Tar.xs_set_kv(x, kv), v, src, f, o, H, XR_KV(x, kv, H, hr), xf, xp)))

def MTKIND(xh: Bool, sk: Bool, lh: Bool, kh: Bool, m: Tar.Mx, h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT())
    -> AK(Tar.mt_kind(xh, sk, lh, kh, m, h, n, src, f, o, x, v), x, H):
  match xh:
    case True{}:
      match m:
        case Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}:
          match h:
            case Ustar.Hdr{a, name, +size, kind, off, end}:
              (KWin{}, (Tar.WMeta{Tar.Mx{Tar.MLen{}, size, Ustar.padding(size), U64.zero(), 0, "", path, pl, hp, msize, hs, err, kv}, (off + 512 : U32)}, (a, (src, ({==}, hr)))))
    case False{}:
      match sk:
        case True{}:
          match m:
            case Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}:
              match h:
                case Ustar.Hdr{a, name, +size, kind, off, end}:
                  (KWin{}, (Tar.WMeta{Tar.Mx{Tar.MSkip{}, size, Ustar.padding(size), rl, dg, key, path, pl, hp, msize, hs, err, kv}, (off + 512 : U32)}, (a, (src, ({==}, hr)))))
        case False{}:
          match lh:
            case True{}:
              match m:
                case Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}:
                  match h:
                    case Ustar.Hdr{a, name, +size, kind, off, end}:
                      (KWin{}, (Tar.WMeta{Tar.Mx{Tar.MName{}, size, Ustar.padding(size), rl, dg, key, "", 0, True{}, msize, hs, Ustar.pick(U64.lt(U64.from_u32(65537), size), 1, 0), kv}, (off + 512 : U32)}, (a, (src, ({==}, hr)))))
            case False{}:
              match kh:
                case True{}:
                  match m:
                    case Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}:
                      match h:
                        case Ustar.Hdr{a, name, +size, kind, off, end}:
                          (KWin{}, (Tar.WMeta{Tar.Mx{Tar.MLink{}, size, Ustar.padding(size), rl, dg, key, path, pl, hp, msize, hs, Ustar.pick(U64.lt(U64.from_u32(65537), size), 1, 0), Tar.Kv{1, ""} <> kv}, (off + 512 : U32)}, (a, (src, ({==}, hr)))))
                case False{}:
                  MTMEM(m, h, n, src, f, o, x, v, H, hr, xf, xp)

def MTHDR(+m: Tar.Mx, h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.mt_hdr(m, h, n, src, f, o, x, v), x, H):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (KWin{}, (Tar.WEnd{}, (a, (src, ({==}, hr)))))
        case False{}:
          MTKIND(U32.is_eq(kind, 120), U32.is_eq(kind, 103), U32.is_eq(kind, 76), U32.is_eq(kind, 75), m, Ustar.Hdr{a, name, size, kind, off, False{}}, n, src, f, o, x, v, H, hr, xf, xp)

def MTHELD(r: Tar.Src & Bool, fits: Bool, +m: Tar.Mx, a: Array<U32>, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.mt_held(r, fits, m, a, t, n, f, o, x, v), x, H):
  match r:
    case (src, h):
      match h:
        case True{}:
          match fits:
            case True{}:
              MTHDR(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, H, hr, xf, xp)
            case False{}:
              REFILL(f, o, Tar.WMeta{m, t}, t, a, src, x, v, H, hr)
        case False{}:
          REFILL(f, o, Tar.WMeta{m, t}, t, a, src, x, v, H, hr)

def MTHEAD(far: Bool, eof: Bool, fits: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.mt_head(far, eof, fits, m, a, src, t, n, f, o, x, v), x, H):
  match far:
    case True{}:
      MTHDR(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, H, hr, xf, xp)
    case False{}:
      match eof:
        case True{}:
          match fits:
            case True{}:
              MTHDR(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, H, hr, xf, xp)
            case False{}:
              (KGo{}, ({==}, xf(x, "tar: unexpected end of archive", H, hr)))
        case False{}:
          MTHELD(Tar.src_held(src), fits, m, a, t, n, f, o, x, v, H, hr, xf, xp)

def MTSCAN(r: Tar.Ms & U32, src: Tar.Src, +x: Tar.Xs, +H: List<&2, T.Hd>, +hr: {R.xr(x, H) == True{} : Bool}) -> AK(Tar.mx_scanned(r, src), x, H):
  match r:
    case (s, t):
      match s:
        case Tar.Ms{m, a, go}:
          (KWin{}, (Tar.WMeta{m, t}, (a, (src, ({==}, hr)))))

def MTTAKE(md: Tar.Md, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +x: Tar.Xs, +H: List<&2, T.Hd>, +hr: {R.xr(x, H) == True{} : Bool})
    -> AK(Tar.mt_take(md, m, a, src, t, room), x, H):
  match md:
    case Tar.MHead{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MSkip{}:
      (KWin{}, (Tar.WMeta{Tar.mx_md(m, Tar.MSkip{}, U64.sub_u32(Tar.mx_left(m), U64.clamp(Tar.mx_left(m), room))), (t + U64.clamp(Tar.mx_left(m), room) : U32)}, (a, (src, ({==}, hr)))))
    case Tar.MLen{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MKey{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MPath{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MSize{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MVal{}:
      (KWin{}, (Tar.WMeta{Tar.mt_vadv(U64.is_zero(U64.sub_u32(Tar.mx_rl(m), U64.clamp(Tar.mx_rl(m), room))), m, U64.sub_u32(Tar.mx_left(m), U64.clamp(Tar.mx_rl(m), room)), U64.sub_u32(Tar.mx_rl(m), U64.clamp(Tar.mx_rl(m), room))), (t + U64.clamp(Tar.mx_rl(m), room) : U32)}, (a, (src, ({==}, hr)))))
    case Tar.MName{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MKeep{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)
    case Tar.MLink{}:
      MTSCAN(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, x, H, hr)

def MTDATA(done: Bool, none: Bool, eof: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT()) -> AK(Tar.mt_data(done, none, eof, m, a, src, t, room, f, o, x, v), x, H):
  match done:
    case True{}:
      match m:
        case Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}:
          (KWin{}, (Tar.WMeta{Tar.Mx{Tar.MHead{}, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, (t + pad : U32)}, (a, (src, ({==}, hr)))))
    case False{}:
      match none:
        case False{}:
          MTTAKE(Tar.mx_md_of(m), m, a, src, t, room, x, H, hr)
        case True{}:
          match eof:
            case True{}:
              (KGo{}, ({==}, xf(x, "tar: unexpected end of archive", H, hr)))
            case False{}:
              REFILL(f, o, Tar.WMeta{m, t}, t, a, src, x, v, H, hr)

def MTERR(e1: Bool, e2: Bool, md: Tar.Md, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +room: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.mt_err(e1, e2, md, m, a, src, t, n, room, eof, f, o, x, v), x, H):
  match e1:
    case True{}:
      (KGo{}, ({==}, xf(x, "tar: a name longer than 65536 bytes", H, hr)))
    case False{}:
      match e2:
        case True{}:
          (KGo{}, ({==}, xf(x, "tar: bad pax size record", H, hr)))
        case False{}:
          match md:
            case Tar.MHead{}:
              MTHEAD(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), eof, U32.is_lt(t, n) && U32.is_le(512, room), m, a, src, t, n, f, o, x, v, H, hr, xf, xp)
            case Tar.MSkip{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MLen{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MKey{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MPath{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MSize{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MVal{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MName{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MKeep{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)
            case Tar.MLink{}:
              MTDATA(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, H, hr, xf)

def MTGO(+m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +H: List<&2, T.Hd>,
    +hr: {R.xr(x, H) == True{} : Bool}, xf: XFT(), xp: XPT()) -> AK(Tar.mt_go(m, a, src, t, n, eof, f, o, x, v), x, H):
  MTERR(U32.is_eq(Tar.mx_err(m), 1), U32.is_eq(Tar.mx_err(m), 2), Tar.mx_md_of(m), m, a, src, t, n, Tar.room_at(t, n), eof, f, o, x, v, H, hr, xf, xp)
