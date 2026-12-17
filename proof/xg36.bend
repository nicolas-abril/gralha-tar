# bridge-xgz 11, layer 36: L26.XGW (tar t of a gzip'd standard input lists
# what tar t lists of the plain archive), the thin wiring: xg24 XGW_MK with
# xg35 LGHYPSP. Parameters: px (the per-member streamed heads, xg35 PXZA:
# bridge-pax's open case) and pls (CL27.PLS, ls28 LS_PLAIN).
import Base
import ./cl27.bend as CL27
import ./ls26.bend as L26
import ./xg24.bend as XG24
import ./xg35.bend as XG35

# Exported
def XGW(+xt: U32, px: XG35.PXZA(xt), pls: CL27.PLS(xt)) -> L26.XGW(xt):
  XG24.XGW_MK(xt, XG35.LGHYPSP(xt, px), pls)
