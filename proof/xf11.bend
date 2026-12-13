# bridge-xfile, layer 11: tar x of a file, the start packaged for EXT
# (plain input). XSTART: the two steps of xf5 FIRST_FILE (QSize, the
# first QFill) reach the walk's first look at WHead{0} over the window
# toArr(t1(B, K)), CFile{K, 0, sz, path} (sz = fsize(B), K = clamp(sz,
# wcap())), AND that window carries xf7's WJF for the whole file: WJF(t1,
# 0, K, 0, sz, B, B) (WJF0). XSTART_FX: the same with F's bytes from xf8's
# frame FX (cname_ok F, F = Hs.utf8 path) instead of the wfile fact.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./xf1.bend as XF1
import ./xf5.bend as XF5
import ./xf7.bend as XF7
import ./xf8.bend as XF8
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def SUBZ(S: Nat) -> {Nat.sub(S, U64.to_nat(U64.zero())) == S : Nat}:
  match S:
    case 0n:
      {==}
    case 1n+q:
      {==}

# the first window's invariant: the stream from 0 is the whole file
def WJF0(+B: List<&2, U32>, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>})
    -> XF7.WJF(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0, U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), B, B):
  +Z = U64.to_nat(U64.zero())
  +hfw = XF5.FW0(B, hS, h8)
  +eJ = XF1.FW_RW(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())), U32.to_nat(0), Z, B, hfw, Nt.lt0(U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))
  +hJ = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0, U64.clamp(Tar.fsize(B), Tar.wcap())), RL43.bin(B, U64.zero(), U64.clamp(Tar.fsize(B), Tar.wcap()))), List.drop(&2, U32, B, Nat.add(Z, U32.to_nat(0))), B, eJ, XF1.D0(B))
  XF7.MKWJF(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0, U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), B, B,
    RL42.MS_PERF(List.take(&2, U32, List.drop(&2, U32, B, Z), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 18n, Pk.Zt(18n), 0n, Pk.Zt.perf(18n)),
    hJ, Nt.lt0(U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), XF5.K0LE(Tar.fsize(B)), hfw,
    Equal.trans(Bool, Nat.is_lt(Nat.sub(U64.to_nat(Tar.fsize(B)), U64.to_nat(U64.zero())), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), Nat.is_lt(U64.to_nat(Tar.fsize(B)), U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), Nat.sub(U64.to_nat(Tar.fsize(B)), U64.to_nat(U64.zero())), U64.to_nat(Tar.fsize(B)), SUBZ(U64.to_nat(Tar.fsize(B)))), Nt.le.flip(U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())), U64.to_nat(Tar.fsize(B)), XF5.K0LS(Tar.fsize(B)))),
    Nt.lt0(U64.to_nat(Tar.fsize(B))))

def LOOK0(+x: Tar.Xs, +v: Bool, +path: String, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Tar.Mt:
  Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), Tar.u64_max(), Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), Tar.CFile{U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), path}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})

# XSTART: x_start of a plain file, two steps to the first look, with WJF0
def XSTART(+x: Tar.Xs, +v: Bool, +path: String, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), False{}) : Array<U32> & Bool},
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>})
    -> Sigma<&1, &1, {Tar.m_steps(2n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == LOOK0(x, v, path, os, ps, inp, out, th, tr, ms, log, B) : Tar.Mt}, e =>
       XF7.WJF(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0, U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), B, B)>:
  (XF5.FIRST_FILE(x, v, path, os, ps, inp, out, th, tr, ms, log, B, hF, hm), WJF0(B, hS, h8))

# the same from xf8's frame of the file
def XSTART_FX(+x: Tar.Xs, +v: Bool, +path: String, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +iF: Nat, +hc: {M.cname_ok(Hs.utf8(path)) == True{} : Bool}, fx: XF8.FX(ps, Hs.utf8(path), iF, B),
    +hm: {Gz.is_gzip(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), False{}) : Array<U32> & Bool},
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>})
    -> Sigma<&1, &1, {Tar.m_steps(2n, Tar.m_turn(Tar.x_start(False{}, x, v, path), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == LOOK0(x, v, path, os, ps, inp, out, th, tr, ms, log, B) : Tar.Mt}, e =>
       XF7.WJF(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0, U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), Tar.fsize(B), B, B)>:
  XSTART(x, v, path, os, ps, inp, out, th, tr, ms, log, B, XF8.WFX(ps, Hs.utf8(path), iF, B, hc, fx), hm, hS, h8)
