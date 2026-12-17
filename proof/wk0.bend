# walk kit, part 0: the oracle side of a member's data (the sink).
# The walk's data phase is proved once (wk1 windows, wk2 refills, wk3 the
# loop) over a sink s: Sk, a closed sum of the oracles that answer it, each
# constructor carrying the facts its answers need (a hypothesis of function
# type is linear in this checker, so the interface is Data, not a kit of
# functions):
#   SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}: the model (OqM),
#     the member's descriptor fd0 open for writing at the end of the
#     regular file i of data `data` (rl3 W1/WR2's hf/hn). The data D written
#     so far is the model state pr_ps(write(Ps{w, fds}, fd, D)).
#   SkY{k, ps, tr, ms, E, L}: tar t's oracle (OqY{k}), the data D written
#     so far is the entry log's head xe_data(E, D) (ls6 mwl's form); the
#     trace and mutation logs stay tr, ms.
# smw(s, fd, D, ..): the Mw while D is written (a Mw constructor whose
# fields are accessors, so m_other's refills and parks reduce at any s);
# send(s, fd, D, ch, uid, gid, mode, mtime, ns, ..): the Mw after the
# member's QFMeta + QClose. wtr/wlog: the trace and entry log after a write;
# dtr/dms/dlog: after the QFMeta + QClose.
#   SDW1:  one write, answered AWr{a, 0}: D grows by the chunk (OqM: rl33
#          DW1 over rl3 W1 / rl36 WSTEP; OqY: ce3 DW1_Y + WSTEPY).
#   SDTW:  rl34 DT_WRITE over s (the look's write).
#   SDONE: rl34 DT_DONE / ce3 DT_DONE_Y over s (left 0: QFMeta + QClose).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl3.bend as RL3
import ./rl6.bend as RL6
import ./rl33.bend as RL33
import ./rl34.bend as RL34
import ./rl36.bend as RL36
import ./ce3.bend as CE3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

type Sk is Data:
  SkM{fd0: U32, w: Fs.World, fds: List<&2, M.Fd>, i: Nat, md: U32, t0: U64.U64, x0: U32, u0: U32, g0: U32, data: List<&2, U32>,
      hf: {M.fget(fds, U32.to_nat(fd0)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
      hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}}
  SkY{k: U32, ps: M.Ps, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, E: Fs.Xe, L: List<&2, Fs.Xe>}

# the descriptor the sink writes (SkY: any)
def sfd(+s: Sk, +fd: U32) -> U32:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      fd0
    case SkY{k, ps, tr, ms, E, L}:
      fd

def sos(+s: Sk) -> Tar.Oq:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      Tar.OqM{}
    case SkY{k, ps, tr, ms, E, L}:
      Tar.OqY{k}

def sps(+s: Sk, +fd: U32, +D: List<&2, U32>) -> M.Ps:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D))
    case SkY{k, ps, tr, ms, E, L}:
      ps

def str(+s: Sk, +tr: List<&2, Ft.Ev>) -> List<&2, Ft.Ev>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      tr
    case SkY{k, ps, tr0, ms, E, L}:
      tr0

def sms(+s: Sk, +ms: List<&2, Fs.Mut>) -> List<&2, Fs.Mut>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      ms
    case SkY{k, ps, tr, ms0, E, L}:
      ms0

def slog(+s: Sk, +D: List<&2, U32>, +log: List<&2, Fs.Xe>) -> List<&2, Fs.Xe>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      log
    case SkY{k, ps, tr, ms, E, L}:
      Con{Tar.xe_data(E, D), L}

def smw(+s: Sk, +fd: U32, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{sos(s), sps(s, fd, D), inp, out, th, str(s, tr), sms(s, ms), slog(s, D, log)}

# after a write of c on fd
def wtr(+s: Sk, +fd: U32, +c: List<&2, U32>, +tr: List<&2, Ft.Ev>) -> List<&2, Ft.Ev>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      Ft.Ev{Ft.QWrite{U32.to_nat(fd), c}, Ft.ARs{M.ROk{List.length(&2, U32, c)}}} <> tr
    case SkY{k, ps, tr0, ms, E, L}:
      tr

def wlog(+s: Sk, +fd: U32, +c: List<&2, U32>, +log: List<&2, Fs.Xe>) -> List<&2, Fs.Xe>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      Tar.log_write(log, Ft.QWrite{U32.to_nat(fd), c})
    case SkY{k, ps, tr, ms, E, L}:
      log

# after the member's QFMeta + QClose
def seps(+s: Sk, +fd: U32, +D: List<&2, U32>, +ch: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32) -> M.Ps:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      RL6.fmc(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D)), U32.to_nat(fd), ch, uid, gid, mode, mtime, ns)
    case SkY{k, ps, tr, ms, E, L}:
      ps

def send(+s: Sk, +fd: U32, +D: List<&2, U32>, +ch: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{sos(s), seps(s, fd, D, ch, uid, gid, mode, mtime, ns), inp, out, th, str(s, tr), sms(s, ms), slog(s, D, log)}

def dtr(+s: Sk, +fd: U32, +D: List<&2, U32>, +ch: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32, +tr: List<&2, Ft.Ev>) -> List<&2, Ft.Ev>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      RL34.dtr(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D)), U32.to_nat(fd), ch, uid, gid, mode, mtime, ns, tr)
    case SkY{k, ps, tr0, ms, E, L}:
      tr

def dms(+s: Sk, +fd: U32, +D: List<&2, U32>, +ch: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32, +ms: List<&2, Fs.Mut>) -> List<&2, Fs.Mut>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      RL34.dms(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D)), U32.to_nat(fd), ch, uid, gid, mode, mtime, ns, ms)
    case SkY{k, ps, tr, ms0, E, L}:
      ms

def dlog(+s: Sk, +fd: U32, +ch: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32, +log: List<&2, Fs.Xe>) -> List<&2, Fs.Xe>:
  match s:
    case SkM{fd0, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}:
      RL34.dlog(U32.to_nat(fd), ch, uid, gid, mode, mtime, ns, log)
    case SkY{k, ps, tr, ms, E, L}:
      log

# the log head's data grows by a write (OqY)
def WSTEPY(+E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +fd: Nat, +c: List<&2, U32>)
    -> {Tar.log_write(Con{Tar.xe_data(E, D), L}, Ft.QWrite{fd, c}) == Con{Tar.xe_data(E, List.append(&2, U32, D, c)), L} : List<&2, Fs.Xe>}:
  Equal.trans(List<&2, Fs.Xe>, Tar.log_write(Con{Tar.xe_data(E, D), L}, Ft.QWrite{fd, c}), Con{Tar.xe_data(Tar.xe_data(E, D), c), L}, Con{Tar.xe_data(E, List.append(&2, U32, D, c)), L},
    CE3.LW(Tar.xe_data(E, D), L, fd, c),
    Equal.cong(Fs.Xe, List<&2, Fs.Xe>, z => Con{z, L}, Tar.xe_data(Tar.xe_data(E, D), c), Tar.xe_data(E, List.append(&2, U32, D, c)), CE3.XDA(E, D, c)))

# one write of the data phase: the model (SDWM: rl3 W1 to the file's end
# form, rl33 DW1, rl36 WSTEP back) and OqY (SDWY: ce3 DW1_Y, WSTEPY)
def SDWM(+T: Arr.D.BT, +fd: U32, +t: U32, +take: U32, -W: Tar.Want, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +data: List<&2, U32>,
    +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hf2: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, Arr.AR.toArr(T), t, take}, Tar.SOArr{W, src, f, o, x, v}}, Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D)), inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, Arr.AR.toArr(T), src}, x, v), Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), List.append(&2, U32, D, RL33.wb(T, t, take)))), inp, out, th, Ft.Ev{Ft.QWrite{U32.to_nat(fd), RL33.wb(T, t, take)}, Ft.ARs{M.ROk{List.length(&2, U32, RL33.wb(T, t, take))}}} <> tr, ms, Tar.log_write(log, Ft.QWrite{U32.to_nat(fd), RL33.wb(T, t, take)})}) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +FD = U32.to_nat(fd)
  +c = RL33.wb(T, t, take)
  +DD = List.append(&2, U32, data, D)
  +W1N = M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u0, g0}, DD}))
  +F1N = M.fset(fds, FD, M.FdOpen{i, True{}, List.length(&2, U32, DD)})
  +HF1 = RL3.FGE(fds, FD, M.FdOpen{i, True{}, List.length(&2, U32, DD)}, RL3.FO(fds, FD, i, True{}, List.length(&2, U32, data), hf2))
  +E1 = Equal.cong(M.Ps, Tar.Mt, z => Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, A, t, take}, Tar.SOArr{W, src, f, o, x, v}}, Tar.Mw{Tar.OqM{}, z, inp, out, th, tr, ms, log})),
    M.pr_ps(M.write(M.Ps{w, fds}, FD, D)), RL3.wend(w, fds, FD, i, md, u0, g0, DD), RL3.W1(w, fds, FD, i, md, t0, x0, u0, g0, data, D, hf2, hn))
  +E2 = RL33.DW1(T, fd, t, take, W, src, f, o, x, v, W1N, F1N, i, List.length(&2, U32, DD), inp, out, th, tr, ms, log, HF1, hb)
  +E3 = Equal.cong(M.Ps, Tar.Mt, z => Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), Tar.Mw{Tar.OqM{}, z, inp, out, th, Ft.Ev{Ft.QWrite{FD, c}, Ft.ARs{M.ROk{List.length(&2, U32, c)}}} <> tr, ms, Tar.log_write(log, Ft.QWrite{FD, c})}),
    M.pr_ps(M.write(M.Ps{W1N, F1N}, FD, c)), M.pr_ps(M.write(M.Ps{w, fds}, FD, List.append(&2, U32, D, c))), RL36.WSTEP(w, fds, FD, i, md, t0, x0, u0, g0, data, D, c, hf2, hn))
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, A, t, take}, Tar.SOArr{W, src, f, o, x, v}}, Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, FD, D)), inp, out, th, tr, ms, log})),
    Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, A, t, take}, Tar.SOArr{W, src, f, o, x, v}}, Tar.Mw{Tar.OqM{}, M.Ps{W1N, F1N}, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, FD, List.append(&2, U32, D, c))), inp, out, th, Ft.Ev{Ft.QWrite{FD, c}, Ft.ARs{M.ROk{List.length(&2, U32, c)}}} <> tr, ms, Tar.log_write(log, Ft.QWrite{FD, c})}),
    E1, Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, A, t, take}, Tar.SOArr{W, src, f, o, x, v}}, Tar.Mw{Tar.OqM{}, M.Ps{W1N, F1N}, inp, out, th, tr, ms, log})),
      Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), RL33.mw2(W1N, F1N, FD, c, inp, out, th, tr, ms, log)),
      Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, FD, List.append(&2, U32, D, c))), inp, out, th, Ft.Ev{Ft.QWrite{FD, c}, Ft.ARs{M.ROk{List.length(&2, U32, c)}}} <> tr, ms, Tar.log_write(log, Ft.QWrite{FD, c})}),
      E2, E3))

def SDWY(+T: Arr.D.BT, +fd: U32, +t: U32, +take: U32, -W: Tar.Want, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool,
    +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>,
    +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>,
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, Arr.AR.toArr(T), t, take}, Tar.SOArr{W, src, f, o, x, v}}, CE3.mwy(k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, D), L})))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, Arr.AR.toArr(T), src}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, List.append(&2, U32, D, RL33.wb(T, t, take))), L})) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +FD = U32.to_nat(fd)
  +c = RL33.wb(T, t, take)
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, A, t, take}, Tar.SOArr{W, src, f, o, x, v}}, CE3.mwy(k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, D), L}))),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(Con{Tar.xe_data(E, D), L}, Ft.QWrite{FD, c}))),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, List.append(&2, U32, D, c)), L})),
    CE3.DW1_Y(T, fd, t, take, W, src, f, o, x, v, k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, D), L}, hb),
    Equal.cong(List<&2, Fs.Xe>, Tar.Mt, z => Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, z)),
      Tar.log_write(Con{Tar.xe_data(E, D), L}, Ft.QWrite{FD, c}), Con{Tar.xe_data(E, List.append(&2, U32, D, c)), L}, WSTEPY(E, L, D, FD, c)))

# at any sink
def SDW1(+s: Sk, +T: Arr.D.BT, +fd: U32, +t: U32, +take: U32, -W: Tar.Want, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool,
    +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hd: {sfd(s, fd) == fd : U32},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, Arr.AR.toArr(T), t, take}, Tar.SOArr{W, src, f, o, x, v}}, smw(s, fd, D, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, Arr.AR.toArr(T), src}, x, v),
             smw(s, fd, List.append(&2, U32, D, RL33.wb(T, t, take)), inp, out, th, wtr(s, fd, RL33.wb(T, t, take), tr), ms, wlog(s, fd, RL33.wb(T, t, take), log))) : Tar.Mt}:
  match s:
    case SkM{+fd0, +w, +fds, +i, +md, +t0, +x0, +u0, +g0, +data, +hf, +hn}:
      +hf2 = Equal.trans(M.Fd, M.fget(fds, U32.to_nat(fd)), M.fget(fds, U32.to_nat(fd0)), M.FdOpen{i, True{}, List.length(&2, U32, data)},
        Equal.cong(U32, M.Fd, z => M.fget(fds, U32.to_nat(z)), fd, fd0, Equal.sym(U32, fd0, fd, hd)), hf)
      SDWM(T, fd, t, take, W, src, f, o, x, v, w, fds, i, md, t0, x0, u0, g0, data, D, inp, out, th, tr, ms, log, hf2, hn, hb)
    case SkY{+k, +ps, +tr0, +ms0, +E, +L}:
      SDWY(T, fd, t, take, W, src, f, o, x, v, k, ps, E, L, D, inp, out, th, tr0, ms0, hb)

# the look's write (rl34 DT_WRITE at any sink)
def SDTW(+s: Sk, +T: Arr.D.BT, +p: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hd: {sfd(s, fd) == fd : U32},
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hk: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(U64.clamp(left, Tar.room_at(t, n)))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), src}, x, v), smw(s, fd, D, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), (t + U64.clamp(left, Tar.room_at(t, n)) : U32), pad}, Arr.AR.toArr(T), src}, x, v),
             smw(s, fd, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, wtr(s, fd, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))), tr), ms, wlog(s, fd, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))), log))) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +K = U64.clamp(left, Tar.room_at(t, n))
  +c = RL33.wb(T, t, K)
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.win_go(_, Tar.WData{fd, m, left, t, pad}, A, p, o, x, v), x, v), smw(s, fd, D, inp, out, th, tr, ms, log))) == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, A, src}, x, v), smw(s, fd, List.append(&2, U32, D, c), inp, out, th, wtr(s, fd, c, tr), ms, wlog(s, fd, c, log))) : Tar.Mt}
  %Equal.sym(Bool, U64.is_zero(left), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(_, U32.is_eq(K, 0), eof, fd, m, left, K, t, pad, A, src, p, o, x, v), x, v), smw(s, fd, D, inp, out, th, tr, ms, log))) == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, A, src}, x, v), smw(s, fd, List.append(&2, U32, D, c), inp, out, th, wtr(s, fd, c, tr), ms, wlog(s, fd, c, log))) : Tar.Mt}
  %Equal.sym(Bool, U32.is_eq(K, 0), False{}, hk) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(False{}, _, eof, fd, m, left, K, t, pad, A, src, p, o, x, v), x, v), smw(s, fd, D, inp, out, th, tr, ms, log))) == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, A, src}, x, v), smw(s, fd, List.append(&2, U32, D, c), inp, out, th, wtr(s, fd, c, tr), ms, wlog(s, fd, c, log))) : Tar.Mt}
  %Equal.sym(Tar.Go, Tar.pl_go(p, o, Tar.AcGo{Tar.Go{Tar.QWrite{fd, A, t, K}, Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v}}}, x, v), Tar.Go{Tar.QWrite{fd, A, t, K}, Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v}}, RL34.PLG(p, o, Tar.Go{Tar.QWrite{fd, A, t, K}, Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v}}, x, v)) : {Tar.m_steps(1n, Tar.m_turn(_, smw(s, fd, D, inp, out, th, tr, ms, log))) == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, A, src}, x, v), smw(s, fd, List.append(&2, U32, D, c), inp, out, th, wtr(s, fd, c, tr), ms, wlog(s, fd, c, log))) : Tar.Mt}
  SDW1(s, T, fd, t, K, Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v, D, inp, out, th, tr, ms, log, hd, hb)

# left 0: QFMeta + QClose (rl34 DT_DONE / ce3 DT_DONE_Y at any sink)
def SDONE(+s: Sk, +p: Nat, +o: U64.U64, +fd: U32,
    +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), left, t, pad}, a, src}, x, v), smw(s, fd, D, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v),
             send(s, fd, D, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, inp, out, th,
               dtr(s, fd, D, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, tr),
               dms(s, fd, D, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, ms),
               dlog(s, fd, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns, log))) : Tar.Mt}:
  match s:
    case SkM{+fd0, +w, +fds, +i, +md, +t0, +x0, +u0, +g0, +data, +hf, +hn}:
      RL34.DT_DONE(p, o, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, left, t, pad, a, src, n, eof, x, v,
        M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D)), inp, out, th, tr, ms, log, hw, hz)
    case SkY{+k, +ps, +tr0, +ms0, +E, +L}:
      CE3.DT_DONE_Y(p, o, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, left, t, pad, a, src, n, eof, x, v,
        k, ps, inp, out, th, tr0, ms0, Con{Tar.xe_data(E, D), L}, hw, hz)
