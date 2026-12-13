# bridge-xfile, layer 27: rl66 XRFP with the end over the file proved
# (xf26 ESFP_F as xf25 ESFS()): XRFP_MK1(hy: HYPSF()) : RL66.XRFP(). The
# member steps over the file (xf25 HYPSF: xf24 HYPF + their fuel) are the
# one typed parameter left.
import Base
import ./rl66.bend as RL66
import ./xf25.bend as XF25
import ./xf26.bend as XF26

def ESFS_P() -> XF25.ESFS():
  e2z => U => eU => v => ip => B => iF => inp => out => th => hc => hS => h8 => XF26.ESFP_F(e2z, U, eU, v, ip, B, iF, inp, out, th, hc, hS, h8)

def XRFP_MK1(hy: XF25.HYPSF()) -> RL66.XRFP():
  XF25.XRFP_MK(hy, ESFS_P())
