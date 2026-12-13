# bridge-real, layer 155 (bridge-real 31): the hard link (49) member step at ANY v, htc derived.
#   MSF49V(v, RL95.MSF49D's parameters) : RL140.MSF(Mm{h49, []}, tl, z, cz(pc h49, vn(v, Fk49), G), U, F0, v, ..)
#     = RL152.K49(v)'s shape: RL144.MSZ with RL154.FK49 (the v-lifted rl105 provider over RL137/RL138's
#     FSL49UV / FSL49RV) and htc from RL95.HTCM per state (as RL95.MSF49D does at v = False).
#   K49V(v) : RL152.K49(v).
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./rx0.bend as RX0
import ./rl40.bend as RL40
import ./rl53.bend as RL53
import ./rl70.bend as RL70
import ./rl75.bend as RL75
import ./rl77.bend as RL77
import ./rl79.bend as RL79
import ./rl95.bend as RL95
import ./rl100.bend as RL100
import ./rl140.bend as RL140
import ./rl144.bend as RL144
import ./rl152.bend as RL152
import ./rl154.bend as RL154
import ./rp7.bend as RP7
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

def MSF49V(+v: Bool, +path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +tl: List<&2, CE1.Mm>, +z: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +eU2: {U64.up(32n, 1n) == U : Nat}, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +N0: Nat, +eN: {1n+Lk.Bd(14n) == N0 : Nat}, +ok: {UT.h_okn(N0, Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}, +mok: {RX0.mok(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hm: {Tar.meta_kind(49) == False{} : Bool}, +hl0: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, +kb: {U32.is_eq(49, Ustar.bad_kind()) == False{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}, +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool},
    +F0: RL79.Fr, +hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>}, +hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>})
    -> RL140.MSF(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}, tl, z, RL77.cz(RP7.pc(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}), RL75.vn(v, RL100.Fk49(U, path, link)), RL70.fcq(U, Tar.ini(Tar.comps(path)))), U, F0, v, inp, out, th):
  q => X => i => tm => fb => hf => hw =>
    RL144.MSZ(path, 49, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, tl, z, U, eU, v, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hI, h8, RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path))),
      q, X, i, fb, hf, RL154.FK49(v, path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, U, eU2, hcc, hcn, RL95.HTCM(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, mok, F6.xw(X), tm), F0, hu0, hg0, X, tm, hw))

def K49V(+v: Bool) -> RL152.K49(v):
  path => mode => uid => gid => mtime => ns => uname => gname => link => maj => min => tl => z => U => eU => eU2 => inp => out => th =>
  N0 => eN => ok => mok => hm => hl0 => kb => hI => h8 => hcc => hcn => F0 => hu0 => hg0 =>
    MSF49V(v, path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, tl, z, U, eU, eU2, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hI, h8, hcc, hcn, F0, hu0, hg0)
