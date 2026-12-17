# bridge-xfile, layer 4: the file source's names. look: the look after a
# refill of tar's CFile window (xf2's model window ntf); eof: the window's
# flag size - base <= n. The data loop's window + refill at run level over
# a file is wk4's (walk kit, any oracle).
import Base
import ../core.bend as Tar
import ./xf2.bend as XF2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# the look after the refill (CFile, the cap wcap())
def look(f: Nat, +o: U64.U64, W: Tar.Want, +s: U32, +T: Arr.D.BT, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +B: List<&2, U32>) -> Tar.Go:
  Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(W, XF2.ssf(sz, base, s)), Arr.AR.toArr(XF2.ntf(18n, Tar.wcap(), T, B, sz, base, s)),
    Tar.CFile{XF2.kf(Tar.wcap(), sz, base, s), XF2.b2f(sz, base, s), sz, path}}, x, v)

# the file's eof flag at a window
def eof(+sz: U64.U64, +base: U64.U64, +n: U32) -> Bool:
  U64.le(U64.sub(sz, base), U64.from_u32(n))
