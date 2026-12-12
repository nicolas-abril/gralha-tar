# bridge-xfile, layer 41: the per-member provider TYPES of xf36's dispatch
# (moved out of xf36 so light files can state their results in them: two
# verbatim copies of a type holding U64.up(32n, 1n) do not convert -- the
# checker expands the literal and overflows; an alias does).
#   FKF49..FKF54 (bridge-real 29's v-generic FK' shapes), K48F (xf35), P48L
#   (RL96.P48's body), PV, KPF, KPFA. XF36.FKF<k> / K48F / PV / KPF and
#   XF37.KPFA are aliases of these.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ./rx0.bend as RX0
import ./rl13.bend as RL13
import ./rl40.bend as RL40
import ./rl70.bend as RL70
import ./rl75.bend as RL75
import ./rl79.bend as RL79
import ./rl90.bend as RL90
import ./rl100.bend as RL100
import ./rp7.bend as RP7
import ./ce1.bend as CE1
import ./xf24.bend as XF24
import ./xf33.bend as XF33
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# The per-kind FK' providers (bridge-real 29's, v-generic): RL<k>.FK<k>'s parameters + v, iF
def FKF49() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
  @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> @+htc: {M.cname_ok(M.slast(Tar.comps(link))) == True{} : Bool} -> 
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF33.FKW(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, X, U, v, RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path))), iF)

def FKF50() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
  @+hnul: {Tar.has_nul(link) == False{} : Bool} -> @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> 
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 50, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF33.FKW(Hd.Mh{path, 50, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, X, U, v, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat))))), RL70.fcq(U, Tar.ini(Tar.comps(path))), iF)

def FKF51() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
  @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> 
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 51, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF33.FKW(Hd.Mh{path, 51, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, X, U, v, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat))))), RL70.fcq(U, Tar.ini(Tar.comps(path))), iF)

def FKF52() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
  @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> 
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 52, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF33.FKW(Hd.Mh{path, 52, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, X, U, v, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat))))), RL70.fcq(U, Tar.ini(Tar.comps(path))), iF)

def FKF53() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
  @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> 
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 53, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF33.FKW(Hd.Mh{path, 53, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, X, U, v, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (4n + 0n : Nat))))), RL90.G53(U, Tar.comps(path)), iF)

def FKF54() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
  @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> 
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} -> @+X: M.Xs ->
  @+tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 54, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool} -> @+hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr} ->
  @+v: Bool -> @+iF: Nat -> XF33.FKW(Hd.Mh{path, 54, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, X, U, v, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat))))), RL70.fcq(U, Tar.ini(Tar.comps(path))), iF)

# The regular member's file step (xf35 K48F_MK): xf24 MSF at cr(pc h, vn(v, Fk48), fcq, size)
def K48F() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+size: U64.U64 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+d: List<&2, U32> ->
  @+hd: {List.length(&2, U32, d) == U64.to_nat(size) : Nat} ->
  @+tl: List<&2, CE1.Mm> -> @+z: Nat -> @+U: Nat -> @+eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat} -> @+eU2: {U64.up(32n, 1n) == U : Nat} ->
  @+v: Bool -> @+ip: String -> @+B: List<&2, U32> -> @+iF: Nat -> @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 ->
  @+N0: Nat -> @+eN: {1n+Lk.Bd(14n) == N0 : Nat} -> @+ok: {UT.h_okn(N0, Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool} -> @+mok: {RX0.mok(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool} ->
  @+hm: {Tar.meta_kind(48) == False{} : Bool} -> @+hl0: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool} -> @+kb: {U32.is_eq(48, Ustar.bad_kind()) == False{} : Bool} ->
  @+hc: {M.cname_ok(Hs.utf8(ip)) == True{} : Bool} -> @+hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat} -> @+h8: {RL40.m8(B) == B : List<&2, U32>} -> @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} ->
  @+F0: RL79.Fr -> @+hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>} -> @+hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>} ->
  XF24.MSF(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}, tl, z, RL100.cr(RP7.pc(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), RL75.vn(v, RL100.Fk48(U, path)), RL70.fcq(U, Tar.ini(Tar.comps(path))), size), U, F0, v, ip, B, iF, inp, out, th)

# RL96.P48's body verbatim (rl96 is ~230 s; it holds no big literal, so the
# copy converts both ways with RL96.P48 -- checked)
def P48L() -> Type:
  @+path: String -> @+mode: U32 -> @+uid: U32 -> @+gid: U32 -> @+size: U64.U64 -> @+mtime: U64.U64 -> @+ns: U32 -> @+uname: String -> @+gname: String -> @+link: String -> @+maj: U32 -> @+min: U32 -> @+d: List<&2, U32> ->
  @+hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>} -> @+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool} -> RL79.PRS(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d})

# one member's providers (XF36.PV = PV)
def PV() -> Type:
  Sigma<&1, &1, FKF49(), a49 => Sigma<&1, &1, FKF50(), a50 => Sigma<&1, &1, FKF51(), a51 => Sigma<&1, &1, FKF52(), a52 =>
  Sigma<&1, &1, FKF53(), a53 => Sigma<&1, &1, FKF54(), a54 => Sigma<&1, &1, K48F(), a48 => P48L()>>>>>>>

# one copy per member (a Pi value is used once; XF36.KPF = KPF)
def KPF(ms: List<&2, CE1.Mm>) -> Type:
  match ms:
    case Nil{}:
      Unit
    case Con{m, t}:
      Sigma<&1, &1, PV(), a => KPF(t)>

# the providers for every member list (XF37.KPFA = KPFA)
def KPFA() -> Type:
  @+ms: List<&2, CE1.Mm> -> KPF(ms)
