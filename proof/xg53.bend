# bridge-xgx 3, layer 53: the regular member's step closed -- bridge-xgx 2's
# XG49.GMS48Z, one copy per member (KPM), so the only parameter of xg19
# GHYPS left is the per-member streamed heads px.
#   K48V(v) : XG51.K48Z(v);  KPM(ms, v) : XG51.KPZ(ms, v);  KPA0() : XG52.KPA()
#   GHYPS_PX(xt, px: XG52.PXA(xt)) : XG19.GHYPS(xt)  (= XG52.GHYPS_MK(xt, px, KPA0()))
import Base
import ./ce1.bend as CE1
import ./xg49.bend as XG49
import ./xg51.bend as XG51
import ./xg19.bend as XG19
import ./xg52.bend as XG52

def K48V(+v: Bool) -> XG51.K48Z(v):
  path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hd => tl => zz => U => eU => eU2 => F0 =>
  inp => z => D => out => th => N0 => eN => ok => mok => hm => hl0 => kb => gzv => hz => hI => A => eA => hcc => hcn => hu0 => hg0 => px =>
    XG49.GMS48Z(v, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hd, tl, zz, U, eU, eU2, F0,
      inp, z, D, out, th, N0, eN, ok, mok, hm, hl0, kb, gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0, px)

def KPM(ms: List<&2, CE1.Mm>, +v: Bool) -> XG51.KPZ(ms, v):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, t}:
      (K48V(v), KPM(t, v))

def KPA0() -> XG52.KPA():
  v => ms => KPM(ms, v)

# Exported: xg19 GHYPS with the per-member streamed heads as the only parameter
def GHYPS_PX(+xt: U32, px: XG52.PXA(xt)) -> XG19.GHYPS(xt):
  XG52.GHYPS_MK(xt, px, KPA0())
