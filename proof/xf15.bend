# bridge-xfile, layer 15: tar x of a file, the start for any gz flag
# (xf5 FIRST_FILE is the plain case). x_first hands x_gz the flag
# gz || magic (magic: is_gzip of the first window, bsdtar's detection).
#   FIRST_G: the two steps (QSize, the first QFill) from x_start(gz, ..)
#            reach m_turn(x_gz(gz || mg, toArr(t1(B, K)), x, v, path, sz,
#            clamp(sz, wcap)), Mw) given is_gzip(toArr t1) == (toArr t1, mg).
#   FIRST_Z: gzip'd (gz || mg == True): the walk's first look reads through
#            the gzip reader: pl_go(xinner(sz), max, AcRd{WHead{0},
#            gz_start(toArr t1, clamp(sz, wcap), sz, 1048576), path}, x, v),
#            max = u64_max() (the gz walk's outer fuel is stdin's, 2^64 - 1).
#   FIRST_P: plain (gz || mg == False): the AcWin look over CFile (FIRST_FILE
#            for any gz).
# (sz = fsize(B), K = to_nat(clamp(sz, wcap)); hF: wfile(ps_w ps, utf8 path)
# == Some B, e.g. from xf8 WFX.)
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl36.bend as RL36
import ./xf5.bend as XF5
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def FIRST_G(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), x, v, path, Tar.fsize(B), U64.clamp(Tar.fsize(B), Tar.wcap())),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +sz = Tar.fsize(B)
  +e2 = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.x_size(gz, x, v, path, sz), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.x_first(Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.x_first((Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), mg), gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    XF5.FILL1(gz, x, v, path, sz, os, ps, inp, out, th, tr, ms, log, B, hF),
    Equal.cong(Array<U32> & Bool, Tar.Mt, r => Tar.m_turn(Tar.x_first(r, gz, x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap()))))), (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), mg), hm))
  RL36.COMP(1n, 1n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.x_size(gz, x, v, path, sz), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    RL29.MS_ADD(1n, 1n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), XF5.SIZE1(gz, x, v, path, os, ps, inp, out, th, tr, ms, log, B, hF), e2)

def FIRST_Z(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool},
    +hz: {Bool.or(gz, mg) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), path}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +sz = Tar.fsize(B)
  Equal.trans(Tar.Mt, Tar.m_steps(2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.x_gz(True{}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    FIRST_G(gz, mg, x, v, path, os, ps, inp, out, th, tr, ms, log, B, hF, hm),
    Equal.cong(Bool, Tar.Mt, z => Tar.m_turn(Tar.x_gz(z, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Bool.or(gz, mg), True{}, hz))

def FIRST_P(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool},
    +hz: {Bool.or(gz, mg) == False{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), Tar.CFile{U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), path}}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +sz = Tar.fsize(B)
  Equal.trans(Tar.Mt, Tar.m_steps(2n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.x_gz(Bool.or(gz, mg), Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.x_gz(False{}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    FIRST_G(gz, mg, x, v, path, os, ps, inp, out, th, tr, ms, log, B, hF, hm),
    Equal.cong(Bool, Tar.Mt, z => Tar.m_turn(Tar.x_gz(z, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(sz, Tar.wcap())))), x, v, path, sz, U64.clamp(sz, Tar.wcap())), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Bool.or(gz, mg), False{}, hz))
