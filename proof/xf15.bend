# bridge-xfile, layer 15: tar x of a file, the start for any gz flag
# (xf5 FIRST_FILE is the plain case). x_first hands x_gz the flag
# gz || magic (magic: is_gzip of the first window, bsdtar's detection).
#   FIRST_G: the three steps (QOpenIn, QStatIn, the first QPreadIn) from
#            x_start(gz, ..) reach m_turn(x_gz(gz || mg, toArr(t1(B, K)), x,
#            v, afd(), sz, clamp(sz, wcap)), Mw) with inp = I == B, given
#            is_gzip(toArr t1) == (toArr t1, mg).
#   FIRST_Z: gzip'd (gz || mg == True): the walk's first look reads through
#            the gzip reader: pl_go(xinner(sz), max, AcRd{WHead{0},
#            gz_start(toArr t1, clamp(sz, wcap), sz, 1048576), afd()}, x, v),
#            max = u64_max() (the gz walk's outer fuel is stdin's, 2^64 - 1).
#   FIRST_P: plain (gz || mg == False): the AcWin look over CFile (FIRST_FILE
#            for any gz).
# (sz = fsize(B), K = to_nat(clamp(sz, wcap)); e: the archive open's answer,
# I its inp, e.g. from gzr10 OPXN.)
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl36.bend as RL36
import ./ak.bend as AK
import ./xf5.bend as XF5
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def FIRST_G(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +I: List<&2, U32>, +e: {Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}} : Tar.Mr},
    +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool})
    -> {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  +e3 = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))), gz, x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}),
    XF5.FILL1(gz, x, v, Tar.fsize(B), W, fds, I, out, th, tr, ms, log, B, eI, XF5.FR0(B, hS)),
    Equal.cong(Array<U32> & Bool, Tar.Mt, r => Tar.m_turn(Tar.x_first(r, gz, x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))), (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg), hm))
  RL36.COMP(1n, 2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), RL29.MS_ADD(1n, 2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})),
    XF5.OPEN1(gz, x, v, path, W, fds, inp, out, th, tr, ms, log, I, e),
    RL36.STN(Nat.add(1n, 1n), 2n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), {==}, RL36.COMP(1n, 1n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_size(gz, x, v, Tar.afd(), Tar.fsize(B)), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), RL29.MS_ADD(1n, 1n, Tar.m_turn(Tar.x_opened(True{}, gz, x, v, Tar.afd()), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log})),
      XF5.SIZE1(gz, x, v, W, fds, I, out, th, tr, ms, log, B, eI, hz), e3)))

def FIRST_Z(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +I: List<&2, U32>, +e: {Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}} : Tar.Mr},
    +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool}, +hg: {Bool.or(gz, mg) == True{} : Bool})
    -> {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), Tar.afd()}, x, v), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.x_gz(True{}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), Tar.afd()}, x, v), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}),
    Equal.trans(Tar.Mt, Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(True{}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), FIRST_G(gz, mg, x, v, path, W, fds, inp, out, th, tr, ms, log, B, I, e, eI, hz, hS, hm),
    Equal.cong(Bool, Tar.Mt, z => Tar.m_turn(Tar.x_gz(z, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Bool.or(gz, mg), True{}, hg)),
    Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.x_gz(True{}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), Tar.afd()}, x, v), AK.XGK(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap()))))

def FIRST_P(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +I: List<&2, U32>, +e: {Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AKv{0, Tar.afd()}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}, False{}} : Tar.Mr},
    +eI: {I == B : List<&2, U32>}, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool}, +hg: {Bool.or(gz, mg) == False{} : Bool})
    -> {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), Tar.CFile{U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), Tar.afd()}}, x, v), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(False{}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), FIRST_G(gz, mg, x, v, path, W, fds, inp, out, th, tr, ms, log, B, I, e, eI, hz, hS, hm),
    Equal.cong(Bool, Tar.Mt, z => Tar.m_turn(Tar.x_gz(z, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, Tar.afd(), Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log}), Bool.or(gz, mg), False{}, hg))
