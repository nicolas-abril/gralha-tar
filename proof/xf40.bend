# bridge-xfile, layer 40: the per-kind providers of xf36's dispatch, closed:
#   FKF<k>_MK() : XF41.FKF<k>() (= XF36.FKF<k>()) for every size-0 kind from
#   bridge-real 29's v-generic RL139.FKW49, RL133.FKW50, RL134.FKW51/FKW52,
#   RL135.FKW53, RL132.FKW54; P48_MK() : XF41.P48L() (= RL96.P48's body) from
#   bridge-real 28's RL110.PRS48.
#   Still open for XF36.PV: K48F (xf35 K48F_MK's fkd: XF35.FKD48F(), the
#   regular member's FKDW, bridge-real 32 in rl111-119).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ./rl13.bend as RL13
import ./rl70.bend as RL70
import ./rl79.bend as RL79
import ./rl90.bend as RL90
import ./rl132.bend as RL132
import ./rl133.bend as RL133
import ./rl134.bend as RL134
import ./rl135.bend as RL135
import ./rl139.bend as RL139
import ./rl110.bend as RL110
import ./ce1.bend as CE1
import ./xf33.bend as XF33
import ./xf41.bend as XF41
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

# the providers
def FKF50_MK() -> XF41.FKF50():
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => U => eU => hnul => hcc => hcn => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL133.FKW50(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hnul, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF)

def FKF51_MK() -> XF41.FKF51():
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => U => eU => hcc => hcn => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL134.FKW51(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF)

def FKF52_MK() -> XF41.FKF52():
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => U => eU => hcc => hcn => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL134.FKW52(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF)

def FKF53_MK() -> XF41.FKF53():
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => U => eU => hcc => hcn => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL135.FKW53(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF)

def FKF54_MK() -> XF41.FKF54():
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => U => eU => hcc => hcn => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL132.FKW54(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF)

def FKF49_MK() -> XF41.FKF49():
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => U => eU => hcc => hcn => htc => F0 => hu0 => hg0 => X => tm => hw => v => iF =>
    RL139.FKW49(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU, hcc, hcn, htc, F0, hu0, hg0, X, tm, hw, v, iF)

# the regular member's frame fact (bridge-real 28's RL110.PRS48) at XF41.P48L (= RL96.P48's body)
def P48_MK() -> XF41.P48L():
  path => mode => uid => gid => size => mtime => ns => uname => gname => link => maj => min => d => hcc => hcn =>
    RL110.PRS48(path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, d, hcc, hcn)
