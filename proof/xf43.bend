# bridge-xfile, layer 43: every per-member provider of the plain archive
# FILE's walk, closed -- no parameters left.
#   K48F_CL() : XF41.K48F() (= XF36.K48F): xf35 K48F_MK with bridge-real 32's
#     RL114.FKDW48 (the regular member's fs layer over the file, any v).
#   PV_MK() : XF41.PV() (= XF36.PV): xf40's FKF49..54_MK, K48F_CL, P48_MK.
#   KPF_MK(ms) : XF41.KPF(ms);  KPFA_MK() : XF41.KPFA() (= XF37.KPFA).
# So XF37.HYPSF_MKF(XF43.KPFA_MK()) : XF42.HYPSF() (= XF25.HYPSF()), and
# RL66.XRFP() = XF27.XRFP_MK1(XF37.HYPSF_MKF(XF43.KPFA_MK())) at the wiring site.
import Base
import ./rl114.bend as RL114
import ./ce1.bend as CE1
import ./xf35.bend as XF35
import ./xf40.bend as XF40
import ./xf41.bend as XF41

def K48F_CL() -> XF41.K48F():
  XF35.K48F_MK(path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => U => eU => hcc => hcn => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL114.FKDW48(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, U, eU, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF))

def PV_MK() -> XF41.PV():
  (XF40.FKF49_MK(), (XF40.FKF50_MK(), (XF40.FKF51_MK(), (XF40.FKF52_MK(), (XF40.FKF53_MK(), (XF40.FKF54_MK(), (K48F_CL(), XF40.P48_MK())))))))

def KPF_MK(ms: List<&2, CE1.Mm>) -> XF41.KPF(ms):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, t}:
      (PV_MK(), KPF_MK(t))

def KPFA_MK() -> XF41.KPFA():
  ms => KPF_MK(ms)
