# bridge-real, layer 98 (bridge-real 30): rl83 HYPSF from tar_real's own
# hypotheses, then rl64 XRUN and rl65 XRUNV at v = False.
#   HYPSF_MK(w, roots, ok, sm, kp) : RL83.HYPSF(w, roots): cs := RL95.csx(ms,
#     U); the member steps by RL96.HYPX at F0 = fr(clear(w, roots)) (hu0 /
#     hg0: rl94, allx: rl93 AXM, hI: rl64 HI, h8: ls22 H8P); the fuel by
#     RL97.CSUM (xfd_go(rdall ms) < U from xsmall_b's xfd and er).
#   The regular member's step / frame fact (bridge-real 28's RL110.MSF48 /
#   PRS48) come in as kp: KPA() (one RL96.KP copy per member list).
#   XRUN_MK2 : RL64.XRUN(w, roots);  XRVF : RL65.XRUNV(w, roots, False).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl59.bend as RL59
import ./rl64.bend as RL64
import ./rl65.bend as RL65
import ./rl79.bend as RL79
import ./rl83.bend as RL83
import ./rl93.bend as RL93
import ./rl94.bend as RL94
import ./rl95.bend as RL95
import ./rl96.bend as RL96
import ./rl97.bend as RL97
import ./ls22.bend as LS22
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# the regular member's step / frame fact for every member list
def KPA() -> Type:
  @+ms: List<&2, CE1.Mm> -> RL96.KP(ms)

# xfd_go(rdall ms) < U from xsmall_b
def HX(+w: Fs.World, +roots: List<&2, String>, +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat})
    -> {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool}:
  +a = RL59.XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)
  +b = Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)), True{},
    Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)),
      Equal.cong(List<&2, Fs.Xe>, Bool, x => Nat.is_lt(SM.xfd(x), U), CE2.rdall(ms), M.entries(w, roots), er),
      Equal.cong(Nat, Bool, x => Nat.is_lt(SM.xfd(M.entries(w, roots)), x), U, U64.up(32n, 1n), Equal.sym(Nat, U64.up(32n, 1n), U, eU))), a)
  Nt.lt.k(1n, SM.xfd_go(CE2.rdall(ms)), U, b)

def HYPSF_MK.k(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, kp: RL96.KP(ms), +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL79.HYPF(ms, cs, z, U, RL83.F0W(w, roots), CE2.plain(ms, z), [], 1), H =>
         {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>:
  +B = CE2.plain(ms, z)
  +eU4 = Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, RL96.UPC(32n, 1n), eU)
  (RL95.csx(ms, U),
   (RL96.HYPX(ms, z, U, eU4, eU, B, [], 1, RL83.F0W(w, roots), RL94.HU0(w, roots, ok), RL94.HG0(w, roots, ok), RL64.HI(B, T, hT), LS22.H8P(ms, z, hok), kp,
      hok, RL93.AXM(w, roots, ok, ms, er)),
    RL97.CSUM(ms, z, hok, T, hT, o, ho, U, eU, HX(w, roots, sm, ms, er, U, eU))))

def HYPSF_MK(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, kp: KPA()) -> RL83.HYPSF(w, roots):
  ms => z => hok => er => T => hT => e => hz => U => eU => o => ho =>
    HYPSF_MK.k(w, roots, ok, sm, ms, z, kp(ms), hok, er, T, hT, U, eU, o, ho)

# rl64 XRUN and rl65 XRUNV at v = False
def XRUN_MK2(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, kp: KPA()) -> RL64.XRUN(w, roots):
  RL83.XRUN_MKF(w, roots, ok, sm, HYPSF_MK(w, roots, ok, sm, kp))

def XRVF(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, kp: KPA()) -> RL65.XRUNV(w, roots, False{}):
  RL65.XRUNF(w, roots, XRUN_MK2(w, roots, ok, sm, kp))
