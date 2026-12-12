# bridge-real, layer 159 (bridge-real 31): rl98's XRVF with the regular
# member's facts closed by bridge-real 28's RL110.MSF48 / PRS48 (f31d347).
#   KPM(ms) : RL96.KP(ms): one (MSF48, PRS48) copy per member.
#   KPA0 : RL98.KPA().
#   XRVF0(w, roots, ok, sm) : RL65.XRUNV(w, roots, False) -- tar x -f - at
#     v = False, no parameters left.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rl65.bend as RL65
import ./rl96.bend as RL96
import ./rl98.bend as RL98
import ./rl110.bend as RL110
import ./ce1.bend as CE1
import ../../bend2-libs/u64/u64.bend as U64

def KPM(ms: List<&2, CE1.Mm>) -> RL96.KP(ms):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, t}:
      (path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hd => tl => z => U => eU => eU2 => inp => out => th => N0 => eN => ok => mok => hm => hl0 => kb => hI => h8 => hcc => hcn => F0 => hu0 => hg0 => RL110.MSF48(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hd, tl, z, U, eU, eU2, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hI, h8, hcc, hcn, F0, hu0, hg0),
       (path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hcc => hcn => RL110.PRS48(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hcc, hcn),
        KPM(t)))

def KPA0() -> RL98.KPA():
  ms => KPM(ms)

def XRVF0(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}) -> RL65.XRUNV(w, roots, False{}):
  RL98.XRVF(w, roots, ok, sm, KPA0())
