# tar_safe on the real machine, the reader layer 2 (sxr2 ported to the
# replay and sx18's Bool invariant): a member's data (dt_go: QWrite on
# the data descriptor, no stack word: JWRITE; its metadata with QFMeta:
# JFMETA; closed before the deferred pass when the archive is cut:
# XSTOPQ), skips, the archive's end, the gzip reader's asks, a look at
# the window, parking, the walk itself (PLG, any fuel; SUP gives the
# fs-layer pair from sx17's XFINQ and XPICK), x_wrote and x_out's walk
# cases.
import Base
import ../fst.bend as T
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./fsm1.bend as F1
import ./fst4.bend as G
import ./sx2.bend as X
import ./sx19.bend as R1
import ./sx11.bend as X11
import ./sx18.bend as B
import ./sx17.bend as X17
import ./sx14.bend as JJ
import ./sx8.bend as S8
import ./fst6.bend as X6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/gzip-frame/reader.bend as Rr

# The data descriptor
# -------------------

# x's part kept over a replayed step that keeps J
def XJ(+x: Tar.Xs, +xr: T.Xr, +xr2: T.Xr, +h: {B.xrb(x, xr) == True{} : Bool}, k: @j: X11.J(Tar.xs_stk(x), xr) -> X11.J(Tar.xs_stk(x), xr2)) -> {B.xrb(x, xr2) == True{} : Bool}:
  G.AND(X.xok(x), B.jb(Tar.xs_stk(x), xr2), F1.andl(X.xok(x), B.jb(Tar.xs_stk(x), xr), h),
    X11.J2JB(Tar.xs_stk(x), xr2, k(X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))))

# a write on the data descriptor (no stack word): x's part kept
def RDW(+fd: U32, +mh: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +left2: U64.U64, +t2: U32, +x: Tar.Xs, +xr: T.Xr, +bs: List<&2, U32>,
    +h: {B.rdb(Tar.WData{fd, mh, left, t, pad}, x, xr) == True{} : Bool}) -> {B.rdb(Tar.WData{fd, mh, left2, t2, pad}, x, T.xstep(xr, T.QWrite{U32.to_nat(fd), bs})) == True{} : Bool}:
  +g = T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd))
  G.AND(g, B.xrb(x, T.xstep(xr, T.QWrite{U32.to_nat(fd), bs})), F1.andl(g, B.xrb(x, xr), h),
    XJ(x, xr, T.xstep(xr, T.QWrite{U32.to_nat(fd), bs}), F1.andr(g, B.xrb(x, xr), h), j => JJ.JWRITE(Tar.xs_stk(x), xr, U32.to_nat(fd), bs, F1.andl(g, B.xrb(x, xr), h), j)))

# its metadata (QFMeta: no handle moves)
def FMETA(+fd: U32, mh: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +t2: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +h: {B.rdb(Tar.WData{fd, mh, left, t, pad}, x, xr) == True{} : Bool}) -> X11.GQ(Tar.x_fmeta(fd, mh, Tar.WHead{t2}, a, src, f, o, x, v), xr):
  match mh:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +g = T.gnot(S8.sg(Tar.xs_stk(x)), U32.to_nat(fd))
      +r = {T.QFMeta{U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns} : T.Rq}
      (Tar.Go{Tar.QFMeta{fd, Ustar.b2u(Tar.xs_root(x)), uid, gid, mode, mtime, ns}, Tar.SXMeta{fd, Tar.WHead{t2}, a, src, f, o, x, v}}, ({==}, (Unit{}, +u => ga =>
        G.AND(g, B.rdb(Tar.WHead{t2}, x, T.xstep(xr, r)), F1.andl(g, B.xrb(x, xr), h), (
          XJ(x, xr, T.xstep(xr, r), F1.andr(g, B.xrb(x, xr), h), j => JJ.JFMETA(Tar.xs_stk(x), xr, U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, j)))))))

# Data, skips, the end
# --------------------

def DTG(done: Bool, none: Bool, eof: Bool, +fd: U32, +mh: Hd.Mh, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +h: {B.rdb(Tar.WData{fd, mh, left, t, pad}, x, xr) == True{} : Bool}) -> R1.AK(Tar.dt_go(done, none, eof, fd, mh, left, take, t, pad, a, src, f, o, x, v), x, xr):
  match done:
    case True{}:
      R1.KQ(Tar.x_fmeta(fd, mh, Tar.WHead{(t + pad : U32)}, a, src, f, o, x, v), x, xr, FMETA(fd, mh, left, t, pad, (t + pad : U32), a, src, f, o, x, v, xr, h))
    case False{}:
      match none:
        case False{}:
          (R1.KGo{}, (Tar.Go{Tar.QWrite{fd, a, t, take}, Tar.SOArr{Tar.WData{fd, mh, U64.sub_u32(left, take), (t + take : U32), pad}, src, f, o, x, v}}, ({==},
            (Unit{}, +u => ga => +bs => RDW(fd, mh, left, t, pad, U64.sub_u32(left, take), (t + take : U32), x, xr, bs, h)))))
        case True{}:
          match eof:
            case True{}:
              R1.KQ(Tar.x_stop(Tar.WData{fd, mh, left, t, pad}, x, "tar: unexpected end of archive", f, o), x, xr, X17.XSTOPQ(Tar.WData{fd, mh, left, t, pad}, x, "tar: unexpected end of archive", f, o, xr, h))
            case False{}:
              R1.REFILL(f, o, Tar.WData{fd, mh, left, t, pad}, t, a, src, x, v, xr, h)

def SKG(done: Bool, none: Bool, eof: Bool, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +hr: {B.xrb(x, xr) == True{} : Bool}, xf: R1.XFT()) -> R1.AK(Tar.sk_go(done, none, eof, left, take, t, pad, a, src, f, o, x, v), x, xr):
  match done:
    case True{}:
      (R1.KWin{}, (Tar.WHead{(t + pad : U32)}, (a, (src, ({==}, hr)))))
    case False{}:
      match none:
        case False{}:
          (R1.KWin{}, (Tar.WSkip{U64.sub_u32(left, take), (t + take : U32), pad}, (a, (src, ({==}, hr)))))
        case True{}:
          match eof:
            case True{}:
              (R1.KGo{}, (Tar.x_fin(x, "tar: unexpected end of archive", f, o), ({==}, xf(x, "tar: unexpected end of archive", f, o, xr, hr))))
            case False{}:
              R1.REFILL(f, o, Tar.WSkip{left, t, pad}, t, a, src, x, v, xr, hr)

def ENDS(a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr, +hr: {B.xrb(x, xr) == True{} : Bool}, xf: R1.XFT())
    -> R1.AK(Tar.end_src(a, src, f, o, x, v), x, xr):
  match src:
    case Tar.CGz{s, +n, eof, path}:
      R1.REFILL(f, o, Tar.WEnd{}, n, a, Tar.CGz{s, n, eof, path}, x, v, xr, hr)
    case Tar.CFile{n, base, size, path}:
      (R1.KGo{}, (Tar.x_fin(x, "", f, o), ({==}, xf(x, "", f, o, xr, hr))))
    case Tar.CIn{n, base, eof, path}:
      (R1.KGo{}, (Tar.x_fin(x, "", f, o), ({==}, xf(x, "", f, o, xr, hr))))

def ENDG(eof: Bool, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr, +hr: {B.xrb(x, xr) == True{} : Bool}, xf: R1.XFT())
    -> R1.AK(Tar.end_go(eof, a, src, f, o, x, v), x, xr):
  match eof:
    case True{}:
      (R1.KGo{}, (Tar.x_fin(x, "", f, o), ({==}, xf(x, "", f, o, xr, hr))))
    case False{}:
      ENDS(a, src, f, o, x, v, xr, hr, xf)

# The gzip reader's asks
# ----------------------

def GZF(seq: Bool, w: Tar.Want, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +path: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +h: {B.rdb(w, x, xr) == True{} : Bool}) -> R1.AK(Tar.gz_fill(seq, w, a, off, start, k, s, path, f, o, x, v), x, xr):
  match seq:
    case True{}:
      (R1.KGo{}, (Tar.Go{Tar.QFillIn{"/dev/stdin", off, a, start, k}, Tar.SOFeedIn{w, s, off, start, k, "/dev/stdin", f, o, x, v}}, ({==}, (Unit{}, +u => ga => h))))
    case False{}:
      (R1.KGo{}, (Tar.Go{Tar.QPreadIn{path, off, a, start, k}, Tar.SOFeed{w, s, start, k, path, f, o, x, v}}, ({==}, (Unit{}, +u => ga => h))))

def RDS(+f: Nat, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, +xr: T.Xr, +h: {B.rdb(w, x, xr) == True{} : Bool})
    -> R1.AK(Tar.rd_step(f, o, w, q, path, x, v), x, xr):
  match q:
    case Rr.GWin{a, n, eof, s}:
      (R1.KWin{}, (w, (a, (Tar.CGz{s, n, eof, path}, ({==}, h)))))
    case Rr.GFill{a, +off, +start, +k, s}:
      GZF(U32.is_eq(path, Tar.in_fd()), w, a, off, start, k, s, path, f, o, x, v, xr, h)
    case Rr.GYield{s}:
      (R1.KGo{}, (Tar.Go{Tar.QThreads{}, Tar.SOYield{w, s, path, f, o, x, v}}, ({==}, (Unit{}, +u => ga => h))))
    case Rr.GBad{st}:
      R1.KQ(Tar.x_stop(w, x, Tar.gz_msg(st), f, o), x, xr, X17.XSTOPQ(w, x, Tar.gz_msg(st), f, o, xr, h))

# A look at the window
# --------------------

def WINW(w: Tar.Want, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +h: {B.rdb(w, x, xr) == True{} : Bool}, xf: R1.XFT(), xp: R1.XPT()) -> R1.AK(Tar.win_want(w, a, src, n, eof, f, o, x, v), x, xr):
  match w:
    case Tar.WHead{+t}:
      R1.HGO(eof, U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), a, t, n, src, f, o, x, v, xr, h, xf, xp)
    case Tar.WData{+fd, +mh, +left, +t, +pad}:
      DTG(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0), eof, fd, mh, left, U64.clamp(left, Tar.room_at(t, n)), t, pad, a, src, f, o, x, v, xr, h)
    case Tar.WSkip{+left, +t, +pad}:
      SKG(U64.is_zero(left), U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0), eof, left, U64.clamp(left, Tar.room_at(t, n)), t, pad, a, src, f, o, x, v, xr, h, xf)
    case Tar.WEnd{}:
      ENDG(eof, a, src, f, o, x, v, xr, h, xf)
    case Tar.WMeta{+m, +t}:
      R1.MTGO(m, a, src, t, n, eof, f, o, x, v, xr, h, xf, xp)

def WING(src: Tar.Src, w: Tar.Want, a: Array<U32>, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +h: {B.rdb(w, x, xr) == True{} : Bool}, xf: R1.XFT(), xp: R1.XPT()) -> R1.AK(Tar.win_go(Tar.src_win(src), w, a, f, o, x, v), x, xr):
  match src:
    case Tar.CFile{+n, +b, +sz, p}:
      WINW(w, a, Tar.CFile{n, b, sz, p}, n, U64.le(U64.sub(sz, b), U64.from_u32(n)), f, o, x, v, xr, h, xf, xp)
    case Tar.CIn{+n, b, +eof, p}:
      WINW(w, a, Tar.CIn{n, b, eof, p}, n, eof, f, o, x, v, xr, h, xf, xp)
    case Tar.CGz{s, +n, +eof, p}:
      WINW(w, a, Tar.CGz{s, n, eof, p}, n, eof, f, o, x, v, xr, h, xf, xp)

# The walk
# --------

def PKW(z: Bool, +o: U64.U64, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, +xr: T.Xr, +h: {B.rdb(w, x, xr) == True{} : Bool})
    -> X11.GQ(Tar.park_win(z, o, w, a, src, x, v), xr):
  match z:
    case True{}:
      X17.DIEQ("tar: step limit", xr, B.RDB_AI(w, x, xr, h))
    case False{}:
      (Tar.Go{Tar.QThreads{}, Tar.SOWin{w, a, src, U64.sub_u32(o, 1), x, v}}, ({==}, (Unit{}, +u => ga => h)))

def PKR(z: Bool, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, +xr: T.Xr, +h: {B.rdb(w, x, xr) == True{} : Bool})
    -> X11.GQ(Tar.park_rd(z, o, w, q, path, x, v), xr):
  match z:
    case True{}:
      X17.DIEQ("tar: step limit", xr, B.RDB_AI(w, x, xr, h))
    case False{}:
      (Tar.Go{Tar.QThreads{}, Tar.SORd{w, q, path, U64.sub_u32(o, 1), x, v}}, ({==}, (Unit{}, +u => ga => h)))

# the fs-layer lemmas, one pair per step of the walk
def XFS(f: Nat) -> Type:
  match f:
    case 0n:
      Unit
    case 1n+(+p):
      R1.XFT() & R1.XPT() & XFS(p)

def PLG(f: Nat, +o: U64.U64, -act0: Tar.Act, +x: Tar.Xs, +v: Bool, +xr: T.Xr, r: R1.AK(act0, x, xr), sup: XFS(f)) -> X11.GQ(Tar.pl_go(f, o, act0, x, v), xr):
  match f:
    case 0n:
      match r:
        case (k, pp):
          match k:
            case R1.KGo{}:
              match pp:
                case (g, p1):
                  match p1:
                    case (e, h):
                      %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : X11.GQ(Tar.pl_go(0n, o, _, x, v), xr)
                      (g, ({==}, h))
            case R1.KWin{}:
              match pp:
                case (w, p2):
                  match p2:
                    case (a, p3):
                      match p3:
                        case (src, p4):
                          match p4:
                            case (e, h):
                              %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : X11.GQ(Tar.pl_go(0n, o, _, x, v), xr)
                              PKW(U64.is_zero(o), o, w, a, src, x, v, xr, h)
            case R1.KRd{}:
              match pp:
                case (w, p2):
                  match p2:
                    case (q, p3):
                      match p3:
                        case (path, p4):
                          match p4:
                            case (e, h):
                              %Equal.sym(Tar.Act, act0, Tar.AcRd{w, q, path}, e) : X11.GQ(Tar.pl_go(0n, o, _, x, v), xr)
                              PKR(U64.is_zero(o), o, w, q, path, x, v, xr, h)
    case 1n+(+p):
      match r:
        case (k, pp):
          match k:
            case R1.KGo{}:
              match pp:
                case (g, p1):
                  match p1:
                    case (e, h):
                      %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : X11.GQ(Tar.pl_go(1n+p, o, _, x, v), xr)
                      (g, ({==}, h))
            case R1.KWin{}:
              match pp:
                case (w, p2):
                  match p2:
                    case (a, p3):
                      match p3:
                        case (src, p4):
                          match p4:
                            case (e, h):
                              match sup:
                                case (xf, s2):
                                  match s2:
                                    case (xp, s3):
                                      %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : X11.GQ(Tar.pl_go(1n+p, o, _, x, v), xr)
                                      PLG(p, o, Tar.win_go(Tar.src_win(src), w, a, p, o, x, v), x, v, xr, WING(src, w, a, p, o, x, v, xr, h, xf, xp), s3)
            case R1.KRd{}:
              match pp:
                case (w, p2):
                  match p2:
                    case (q, p3):
                      match p3:
                        case (path, p4):
                          match p4:
                            case (e, h):
                              match sup:
                                case (xf, s2):
                                  match s2:
                                    case (xp, s3):
                                      %Equal.sym(Tar.Act, act0, Tar.AcRd{w, q, path}, e) : X11.GQ(Tar.pl_go(1n+p, o, _, x, v), xr)
                                      PLG(p, o, Tar.rd_step(p, o, w, q, path, x, v), x, v, xr, RDS(p, o, w, q, path, x, v, xr, h), s3)

# the supply, from sx6's lemmas (top-level defs: any number of uses)
def SUP(f: Nat) -> XFS(f):
  match f:
    case 0n:
      Unit{}
    case 1n+p:
      (+x => +line => +f => +o => +xr => +h => X17.GQ2G(Tar.x_fin(x, line, f, o), xr, X17.XFINQ(x, line, f, o, xr, R1.XRO(x, xr, h), X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), h)))),
        (+name => +m => +off => +v => +x => k => +xr => +hr => +hk => X17.XPICK(name, m, off, v, x, k, xr, R1.XRO(x, xr, hr), hk, X11.JB2J(Tar.xs_stk(x), xr, F1.andr(X.xok(x), B.jb(Tar.xs_stk(x), xr), hr))), SUP(p)))

# After a step's answer
# ---------------------

# a write answered: on with the walk, or stopped (the descriptor closed)
def XWROTE(ok: Bool, +err: U32, w: Tar.Want, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +xr: T.Xr,
    +h: {B.rdb(w, x, xr) == True{} : Bool}, sup: XFS(f)) -> X11.GQ(Tar.x_wrote(ok, err, w, a, src, f, o, x, v), xr):
  match ok:
    case True{}:
      PLG(f, o, Tar.AcWin{w, a, src}, x, v, xr, (R1.KWin{}, (w, (a, (src, ({==}, h))))), sup)
    case False{}:
      X17.XSTOPQ(w, x, "tar: write error (errno " ++ Ustar.dec(err, "") ++ ")", f, o, xr, h)

# x_out of a member done in the walk: its data skipped
def XOUTS(+x: Tar.Xs, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +v: Bool, +off: U32, +size: U64.U64, +n: U32, +xr: T.Xr,
    +h: {B.xrb(x, xr) == True{} : Bool}, sup: XFS(f)) -> X11.GQ(Tar.x_out(Tar.FxSkip{x}, Tar.CxWalk{a, src, f, o, v, off, size, n}), xr):
  PLG(f, o, Tar.AcWin{Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, a, src}, x, v, xr, (R1.KWin{}, (Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, (a, (src, ({==}, h))))), sup)

# x_out of a regular file opened in the walk: its data's first write
def XOUTD(+x: Tar.Xs, +fd: U32, +m: Hd.Mh, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +v: Bool, +off: U32, +size: U64.U64, +n: U32, +xr: T.Xr,
    +h: {B.rdb(Tar.WData{fd, m, U64.zero(), 0, 0}, x, xr) == True{} : Bool}) -> X11.GQ(Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxWalk{a, src, f, o, v, off, size, n}), xr):
  (Tar.Go{Tar.QWrite{fd, a, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n))},
     Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(size, U64.clamp(size, Tar.room_at((off + 512 : U32), n))), ((off + 512 : U32) + U64.clamp(size, Tar.room_at((off + 512 : U32), n)) : U32), Ustar.padding(size)}, src, f, o, x, v}},
   ({==}, (Unit{}, +u => ga => +bs => RDW(fd, m, U64.zero(), 0, 0, U64.sub_u32(size, U64.clamp(size, Tar.room_at((off + 512 : U32), n))), ((off + 512 : U32) + U64.clamp(size, Tar.room_at((off + 512 : U32), n)) : U32), x, xr, bs, h))))
