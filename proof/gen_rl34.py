#!/usr/bin/env python3
# python3 proof/gen_rl34.py > proof/rl34.bend
# Expands $NAME macros ("$def NAME = text" lines, scoped to the def they
# are in): Type-valued terms (Mt, Mw, Go, Want) cannot be locals.
import re, sys
T = r'''# bridge-real, layer 34: RD_X's data phase inside one window, at run
# level (OqM). The walk looks at its window (pl_go at 1 + p: one unit of
# its fuel) wanting WData{fd, m, left, t, pad}; with src_win(src) ==
# (src, n, eof) and take = clamp(left, room_at(t, n)):
#   DT_DONE:   left == 0: QFMeta (chown flag u_nz(b2u(root)), the header's
#              ids, mode, mtime, ns), then QClose, both answered by the
#              model: 2 steps to the walk at WHead{t + pad} (fuel p) on
#              rl6's fmc(ps, fd, ..) (rl25 REG_P's form).
#   DT_WRITE:  left != 0, take != 0: the write (rl33 DW1), 1 step to the
#              walk at WData{fd, m, left - take, t + take, pad} (fuel p).
#   DT_REFILL: left != 0, take == 0, not eof: the walk refills (refill's
#              Act at fuel p), no step.
#   PARK:      fuel 0: a yield (QThreads, answered, nothing changes), 1
#              step to the walk at fuel xinner(o - 1), yields o - 1.
#   XIF:       xinner(o) == 1 + q for some q (so the walk looks again after
#              a park; the closed 2^20 is never expanded: PW by induction).
#   CLAMP_LE / CLAMP_GT: take's arithmetic (all of left fits / the room
#              is filled).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl6.bend as RL6
import ./rl33.bend as RL33
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# The model's answers to QFMeta and QClose (non-open: m_fits is True)
# ---------------------------------------------------------------------

def fe(p: M.Pr) -> U32:
  match p:
    case M.Pr{ps, r}:
      Tar.rs_err(r)

def ftr(p: M.Pr, +R: Ft.Rq, +tr: List<&2, Ft.Ev>) -> List<&2, Ft.Ev>:
  match p:
    case M.Pr{ps, r}:
      Ft.Ev{R, Ft.ARs{r}} <> tr

def fms(p: M.Pr, +R: Ft.Rq, +ps: M.Ps, +ms: List<&2, Fs.Mut>) -> List<&2, Fs.Mut>:
  match p:
    case M.Pr{ps2, r}:
      List.append(&2, Fs.Mut, Tar.mut_of(Tar.fa_ok(Ft.ARs{r}), R, ps), ms)

def MOM_FM(p: M.Pr, +fd: Nat, +ch: Bool, +u: U32, +g: U32, +md: U32, +t: U64.U64, +x: U32, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_om(Ft.ma_pr(p), Ft.QFMeta{fd, ch, u, g, md, t, x}, ps, inp, out, th, tr, ms, log)
        == Tar.Mr{Tar.ANum{fe(p)}, Tar.Mw{Tar.OqM{}, M.pr_ps(p), inp, out, th, ftr(p, Ft.QFMeta{fd, ch, u, g, md, t, x}, tr), fms(p, Ft.QFMeta{fd, ch, u, g, md, t, x}, ps, ms), Tar.log_write(log, Ft.QFMeta{fd, ch, u, g, md, t, x})}, False{}} : Tar.Mr}:
  match p:
    case M.Pr{+ps2, +r}:
      {==}

def MOM_CL(p: M.Pr, +fd: Nat, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_om(Ft.ma_pr(p), Ft.QClose{fd}, ps, inp, out, th, tr, ms, log)
        == Tar.Mr{Tar.ANum{fe(p)}, Tar.Mw{Tar.OqM{}, M.pr_ps(p), inp, out, th, ftr(p, Ft.QClose{fd}, tr), fms(p, Ft.QClose{fd}, ps, ms), Tar.log_write(log, Ft.QClose{fd})}, False{}} : Tar.Mr}:
  match p:
    case M.Pr{+ps2, +r}:
      {==}

# The walk's look with nothing to do but a request
# ------------------------------------------------

def PLG(f: Nat, +o: U64.U64, -g: Tar.Go, +x: Tar.Xs, +v: Bool) -> {Tar.pl_go(f, o, Tar.AcGo{g}, x, v) == g : Tar.Go}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

# The data done: metadata, close, the next header
# -----------------------------------------------

def mh(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32) -> Hd.Mh:
  Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}

# the trace, mutation log and entry log after the two answers
def dtr(+ps: M.Ps, +FD: Nat, +CH: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32, +tr: List<&2, Ft.Ev>) -> List<&2, Ft.Ev>:
  ftr(M.close(M.pr_ps(M.fmeta(ps, FD, CH, uid, gid, mode, mtime, ns)), FD), Ft.QClose{FD}, ftr(M.fmeta(ps, FD, CH, uid, gid, mode, mtime, ns), Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns}, tr))

def dms(+ps: M.Ps, +FD: Nat, +CH: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32, +ms: List<&2, Fs.Mut>) -> List<&2, Fs.Mut>:
  fms(M.close(M.pr_ps(M.fmeta(ps, FD, CH, uid, gid, mode, mtime, ns)), FD), Ft.QClose{FD}, M.pr_ps(M.fmeta(ps, FD, CH, uid, gid, mode, mtime, ns)), fms(M.fmeta(ps, FD, CH, uid, gid, mode, mtime, ns), Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns}, ps, ms))

def dlog(+FD: Nat, +CH: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32, +log: List<&2, Fs.Xe>) -> List<&2, Fs.Xe>:
  Tar.log_write(Tar.log_write(log, Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns}), Ft.QClose{FD})

def DT_DONE(+p: Nat, +o: U64.U64, +fd: U32,
    +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), left, t, pad}, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v),
             Tar.Mw{Tar.OqM{}, RL6.fmc(ps, U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns), inp, out, th,
               dtr(ps, U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, tr),
               dms(ps, U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, ms),
               dlog(U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, log)}) : Tar.Mt}:
  +FD = U32.to_nat(fd)
  +CH = Tar.u_nz(Ustar.b2u(Tar.xs_root(x)))
  +M0 = mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)
  +P1 = M.fmeta(ps, FD, CH, uid, gid, mode, mtime, ns)
  +ps1 = M.pr_ps(P1)
  +tr1 = ftr(P1, Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns}, tr)
  +ms1 = fms(P1, Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns}, ps, ms)
  +log1 = Tar.log_write(log, Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns})
  +P2 = M.close(ps1, FD)
$def W2 = Tar.Mw{Tar.OqM{}, RL6.fmc(ps, FD, CH, uid, gid, mode, mtime, ns), inp, out, th, dtr(ps, FD, CH, uid, gid, mode, mtime, ns, tr), dms(ps, FD, CH, uid, gid, mode, mtime, ns, ms), dlog(FD, CH, uid, gid, mode, mtime, ns, log)}
$def RHS = Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), $W2)
$def MW = Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}
$def WD = Tar.WData{fd, M0, left, t, pad}
$def G = Tar.x_fmeta(fd, M0, Tar.WHead{(t + pad : U32)}, a, src, p, o, x, v)
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(p, o, Tar.win_go(_, $WD, a, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Bool, U64.is_zero(left), True{}, hz) : {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(_, U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0), eof, fd, M0, left, U64.clamp(left, Tar.room_at(t, n)), t, pad, a, src, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Tar.Go, Tar.pl_go(p, o, Tar.AcGo{$G}, x, v), $G, PLG(p, o, $G, x, v)) : {Tar.m_steps(2n, Tar.m_turn(_, $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Tar.Mr, Tar.m_om(Ft.ma_pr(P1), Ft.QFMeta{FD, CH, uid, gid, mode, mtime, ns}, ps, inp, out, th, tr, ms, log), Tar.Mr{Tar.ANum{fe(P1)}, Tar.Mw{Tar.OqM{}, ps1, inp, out, th, tr1, ms1, log1}, False{}}, MOM_FM(P1, FD, CH, uid, gid, mode, mtime, ns, ps, inp, out, th, tr, ms, log)) : {Tar.m_steps(2n, Tar.Mt{Tar.SXMeta{fd, Tar.WHead{(t + pad : U32)}, a, src, p, o, x, v}, _}) == $RHS : Tar.Mt}
  %Equal.sym(Tar.Mr, Tar.m_om(Ft.ma_pr(P2), Ft.QClose{FD}, ps1, inp, out, th, tr1, ms1, log1), Tar.Mr{Tar.ANum{fe(P2)}, Tar.Mw{Tar.OqM{}, M.pr_ps(P2), inp, out, th, ftr(P2, Ft.QClose{FD}, tr1), fms(P2, Ft.QClose{FD}, ps1, ms1), Tar.log_write(log1, Ft.QClose{FD})}, False{}}, MOM_CL(P2, FD, ps1, inp, out, th, tr1, ms1, log1)) : {Tar.m_steps(1n, Tar.Mt{Tar.SXClose{Tar.WHead{(t + pad : U32)}, a, src, p, o, x, v}, _}) == $RHS : Tar.Mt}
  {==}
# A write: some of the data in the window, written
# ------------------------------------------------

def DT_WRITE(+T: Arr.D.BT, +p: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +off: Nat,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hk: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == False{} : Bool},
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, off} : M.Fd},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(U64.clamp(left, Tar.room_at(t, n)))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), src}, x, v), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), (t + U64.clamp(left, Tar.room_at(t, n)) : U32), pad}, Arr.AR.toArr(T), src}, x, v),
             RL33.mw2(w, fds, U32.to_nat(fd), RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))), inp, out, th, tr, ms, log)) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +K = U64.clamp(left, Tar.room_at(t, n))
$def RHS = Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, A, src}, x, v), RL33.mw2(w, fds, U32.to_nat(fd), RL33.wb(T, t, K), inp, out, th, tr, ms, log))
$def MW = Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}
$def WD = Tar.WData{fd, m, left, t, pad}
$def G = Tar.Go{Tar.QWrite{fd, A, t, K}, Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v}}
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.win_go(_, $WD, A, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Bool, U64.is_zero(left), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(_, U32.is_eq(K, 0), eof, fd, m, left, K, t, pad, A, src, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Bool, U32.is_eq(K, 0), False{}, hk) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(False{}, _, eof, fd, m, left, K, t, pad, A, src, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Tar.Go, Tar.pl_go(p, o, Tar.AcGo{$G}, x, v), $G, PLG(p, o, $G, x, v)) : {Tar.m_steps(1n, Tar.m_turn(_, $MW)) == $RHS : Tar.Mt}
  RL33.DW1(T, fd, t, K, Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v, w, fds, i, off, inp, out, th, tr, ms, log, hf, hb)

# No room left: the window refilled
# --------------------------------

def DT_REFILL(+p: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hk: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == True{} : Bool},
    +he: {eof == False{} : Bool})
    -> {Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, a, src}, x, v)
        == Tar.pl_go(p, o, Tar.refill(p, o, Tar.WData{fd, m, left, t, pad}, t, a, src, x, v), x, v) : Tar.Go}:
  +K = U64.clamp(left, Tar.room_at(t, n))
$def RHS = Tar.pl_go(p, o, Tar.refill(p, o, Tar.WData{fd, m, left, t, pad}, t, a, src, x, v), x, v)
$def WD = Tar.WData{fd, m, left, t, pad}
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.pl_go(p, o, Tar.win_go(_, $WD, a, p, o, x, v), x, v) == $RHS : Tar.Go}
  %Equal.sym(Bool, U64.is_zero(left), False{}, hz) : {Tar.pl_go(p, o, Tar.dt_go(_, U32.is_eq(K, 0), eof, fd, m, left, K, t, pad, a, src, p, o, x, v), x, v) == $RHS : Tar.Go}
  %Equal.sym(Bool, U32.is_eq(K, 0), True{}, hk) : {Tar.pl_go(p, o, Tar.dt_go(False{}, _, eof, fd, m, left, K, t, pad, a, src, p, o, x, v), x, v) == $RHS : Tar.Go}
  %Equal.sym(Bool, eof, False{}, he) : {Tar.pl_go(p, o, Tar.dt_go(False{}, True{}, _, fd, m, left, K, t, pad, a, src, p, o, x, v), x, v) == $RHS : Tar.Go}
  {==}

# The walk's fuel spent: a yield
# ------------------------------

def PARK(+o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {U64.is_zero(o) == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
$def RHS = Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
  %Equal.sym(Bool, U64.is_zero(o), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.park_win(_, o, W, a, src, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})) == $RHS : Tar.Mt}
  {==}

# after a park the walk looks again: xinner(o) is not 0 (its value, a
# closed 2^20, is never expanded)
def XNZ(o: U64.U64) -> {Nat.is_eq(Tar.xinner(o), 0n) == False{} : Bool}:
  match o:
    case U64.U64{+hi, +lo}:
      {==}

def pf(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+p:
      p

def FS(f: Nat, +h: {Nat.is_eq(f, 0n) == False{} : Bool}) -> {f == 1n+pf(f) : Nat}:
  match f:
    case 0n:
      Arr.C1.Bool.clash.tf({0n == 1n+pf(0n) : Nat}, h)
    case 1n+p:
      {==}
'''
def expand(t):
    out = []
    env = {}
    for l in t.split('\n'):
        if l.startswith('def '):
            env = {}
        s = l.strip()
        if s.startswith('$def '):
            name, val = s[5:].split(' = ', 1)
            env[name] = sub(val, env)
            continue
        out.append(sub(l, env))
    return '\n'.join(out)
def sub(s, env):
    for _ in range(10):
        s2 = re.sub(r'\$([A-Za-z0-9_]+)', lambda m: env[m.group(1)], s)
        if s2 == s:
            break
        s = s2
    return s
sys.stdout.write("# GENERATED by proof/gen_rl34.py (python3 proof/gen_rl34.py > proof/rl34.bend)\n" + expand(T))
