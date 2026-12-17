# bridge-real, layer 156 (bridge-real 31): RL65.XRV(xt) (tar x -[v]f - at EVERY v) with only the
# regular member's step at v as a typed parameter.
#   K48L(ms, v): one RL152.K48(v) per member (a Pi value is used once).
#   KPV(ms, v, l) : RL152.KP(ms, v): K48 from l, P48 = RL110.PRS48, K49 = RL155.K49V(v).
#   XRVK(xt, k48: @+v -> @+ms -> K48L(ms, v)) : RL65.XRV(xt)   (RL153.XRV_MK)
import Base
import ./rl65.bend as RL65
import ./rl110.bend as RL110
import ./rl152.bend as RL152
import ./rl153.bend as RL153
import ./rl155.bend as RL155
import ./ce1.bend as CE1

def K48L(ms: List<&2, CE1.Mm>, +v: Bool) -> Type:
  match ms:
    case Nil{}:
      Unit
    case Con{m, t}:
      Sigma<&1, &1, RL152.K48(v), a => K48L(t, v)>

def KPV(ms: List<&2, CE1.Mm>, +v: Bool, l: K48L(ms, v)) -> RL152.KP(ms, v):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, t}:
      match l:
        case (k, lt):
          (k,
           (path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hcc => hcn => RL110.PRS48(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hcc, hcn),
            (RL155.K49V(v), KPV(t, v, lt))))

def XRVK(+xt: U32, k48: @+v: Bool -> @+ms: List<&2, CE1.Mm> -> K48L(ms, v)) -> RL65.XRV(xt):
  RL153.XRV_MK(xt, v => ms => KPV(ms, v, k48(v, ms)))
