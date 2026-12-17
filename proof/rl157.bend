# bridge-real, layer 157 (bridge-real 33): RL65.XRV(xt) -- tar x -[v]f - at EVERY
# verbose flag v -- with NO parameters.
#   K48V(v) : RL152.K48(v)  (the regular member's step at v: RL119.MSF48)
#   K48LV(ms, v) : RL156.K48L(ms, v)  (one K48V(v) per member)
#   XRV : RL65.XRV(xt) = RL156.XRVK(xt, v => ms => K48LV(ms, v)).
import Base
import ./rl65.bend as RL65
import ./rl119.bend as RL119
import ./rl152.bend as RL152
import ./rl156.bend as RL156
import ./ce1.bend as CE1

def K48V(+v: Bool) -> RL152.K48(v):
  path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hd => tl => z => U => eU => eU2 => inp => out => th =>
  N0 => eN => ok => mok => hm => hl0 => kb => hI => h8 => hcc => hcn => F0 => hu0 => hg0 =>
    RL119.MSF48(v, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hd, tl, z, U, eU, eU2, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hI, h8, hcc, hcn, F0, hu0, hg0)

def K48LV(ms: List<&2, CE1.Mm>, +v: Bool) -> RL156.K48L(ms, v):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, t}:
      (K48V(v), K48LV(t, v))

def XRV(+xt: U32) -> RL65.XRV(xt):
  RL156.XRVK(xt, v => ms => K48LV(ms, v))
