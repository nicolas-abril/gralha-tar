# bridge-xfile, layer 23: tar x of a gzip'd archive FILE, the start
# (EXT(XFile, gz)'s first piece; xf11 XSTART is the plain twin).
#   ZQ0:       the reader's first request over the file B (core x_gz's
#              gz_start over B's first window, told the file's size).
#   ZLOOK0:    the walk's first look: pl_go(xinner(sz), u64_max(), AcRd{
#              WHead{0}, ZQ0(B), afd()}, x, v) (the outer fuel is 2^64 - 1,
#              as the standard input's: core b8d47c0).
#   XSTART_Z:  x_start(gz, ..) reaches ZLOOK0 in three steps when gz || mg
#              (mg: gzip's magic in the first window), the file F holding B
#              when tar x opens it (inp = some I == B: gzr10 OPXN), and the
#              shared walk invariant xg3 GQ<True, B, P, ZQ0(B), 0, 0> holds
#              there for B a gzip of P.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./xf5.bend as XF5
import ./gzr10.bend as G10
import ./xf15.bend as XF15
import ./xf22.bend as XF22
import ./xg3.bend as XG3
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/SPEC.bend as GS
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def ZQ0(+B: List<&2, U32>) -> Rr.Gq:
  Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576)

def ZLOOK0(+x: Tar.Xs, +v: Bool, +path: U32, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Tar.Mt:
  Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, ZQ0(B), path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})

def XSTART_Z.k(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool},
    +hg: {Bool.or(gz, mg) == True{} : Bool},
    +P: List<&2, U32>, +gzv: GS.Gzip<B, P>, +hSn: {U64.to_nat(Tar.fsize(B)) == Pk.lenn(B) : Nat},
    +hP: {Nat.is_lt(Pk.lenn(P), U64.up(64n, 1n)) == True{} : Bool},
    o: G10.OPX(B, W, fds, Tar.OqM{}, out, th, tr, ms, log, Tar.m_other(Tar.QOpenIn{Hs.utf8(path)}, Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log)))
    -> Sigma<&1, &1, List<&2, U32>, I => Sigma<&1, &1, {I == B : List<&2, U32>}, eI =>
       Sigma<&1, &1, {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == ZLOOK0(x, v, Tar.afd(), Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log, B) : Tar.Mt}, e =>
       XG3.GQ<True{}, B, P, ZQ0(B), U64.zero(), 0n>>>>:
  match o:
    case (+I, p):
      match p:
        case (+eI, +e):
          (I, (eI, (XF15.FIRST_Z(gz, mg, x, v, path, W, fds, inp, out, th, tr, ms, log, B, I, e, eI, hz, hS, hm, hg), XF22.GQZ0(B, P, gzv, hSn, hP))))

def XSTART_Z(+gz: Bool, +mg: Bool, +x: Tar.Xs, +v: Bool, +path: String, +W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), mg) : Array<U32> & Bool},
    +hg: {Bool.or(gz, mg) == True{} : Bool},
    +P: List<&2, U32>, +gzv: GS.Gzip<B, P>, +hSn: {U64.to_nat(Tar.fsize(B)) == Pk.lenn(B) : Nat},
    +hP: {Nat.is_lt(Pk.lenn(P), U64.up(64n, 1n)) == True{} : Bool}, +hF: {Tar.file_is(Tar.wfile(W, Hs.utf8(path)), B) == True{} : Bool})
    -> Sigma<&1, &1, List<&2, U32>, I => Sigma<&1, &1, {I == B : List<&2, U32>}, eI =>
       Sigma<&1, &1, {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(gz, x, v, path), Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log})) == ZLOOK0(x, v, Tar.afd(), Tar.OqM{}, M.Ps{W, fds}, I, out, th, tr, ms, log, B) : Tar.Mt}, e =>
       XG3.GQ<True{}, B, P, ZQ0(B), U64.zero(), 0n>>>>:
  XSTART_Z.k(gz, mg, x, v, path, W, fds, inp, out, th, tr, ms, log, B, hz, hS, hm, hg, P, gzv, hSn, hP, G10.OPXN(B, W, fds, Hs.utf8(path), hF, Tar.OqM{}, inp, out, th, tr, ms, log))
