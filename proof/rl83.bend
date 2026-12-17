# bridge-real, layer 83: rl64's XRUN from rl79 RUNF (the run with the
# world's frame) at rl62's first look Q0: rl59's XRUN_MK with HYPF in
# place of rl53 HYP. The frame F0 is the start world's, fr(clear(w,
# roots)), and ids_ok (rt_ok's) gives its "no account named ''" (rl64 AE),
# which the root branch's member steps take.
#   HYPSF(xt, w, roots): for every member list rl64 CENF names, U = 2^32 and
#     o = u64_max: costs cs, RL79.HYPF(ms, cs, z, U, fr(clear(w, roots)),
#     plain, [], xt) and fs(cs, 8) < lw(xinner(o), o).
#   XRUN_MKF(xt, w, roots, ok: rt_ok, sm: xsmall_b(.., 2^32, ..), hy) : RL64.XRUN(xt, w, roots).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl59.bend as RL59
import ./rl61.bend as RL61
import ./rl62.bend as RL62
import ./rl64.bend as RL64
import ./rl79.bend as RL79
import ./ls22.bend as LS22
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# the start's frame
def F0W(+w: Fs.World, +roots: List<&2, String>) -> RL79.Fr:
  RL79.fr(M.clear(w, roots))

# the member steps for every member list, with their fuel
def HYPSF(+xt: U32, +w: Fs.World, +roots: List<&2, String>) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> RL64.CENF(w, roots, ms, z,
    @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
    Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL79.HYPF(ms, cs, z, U, F0W(w, roots), CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)

def XRUN_MKF.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat},
    +o: U64.U64, +z0: U32, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool},
    i: RL53.INV(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), CE2.plain(ms, z), CE2.plain(ms, z), RL62.X0(M.clear(w, roots))),
    r: Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL79.HYPF(ms, cs, z, U, F0W(w, roots), CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)
    -> RL53.RT(ms, RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), RL62.X0(M.clear(w, roots)), CE2.plain(ms, z), [], xt):
  match r:
    case (+cs, r1):
      match r1:
        case (H, +hf0):
          +B = CE2.plain(ms, z)
          +C = M.clear(w, roots)
          RL79.RUNF(ms, cs, z, U, F0W(w, roots), B, [], xt, RL62.Q0(B, C, o, z0), RL62.X0(C), H,
            RL59.ESZ(z, e, hz, U, B, [], xt, RL61.ESFP(Nat.add(512n, e), U, eU, B, [], xt, RL64.HI(B, T, hT), LS22.H8P(ms, z, hok))),
            i, RL59.TA0(w, roots, ok, ms, er), RL59.FB0(w, roots, ms, z, o, z0, U, er, hx), RL59.HF0(ms, z, C, o, z0, cs, hf0), {==})

# rl64 XRUN for the law's world and roots
def XRUN_MKF(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    hy: HYPSF(xt, w, roots)) -> RL64.XRUN(xt, w, roots):
  ms => z => hok => er => T => hT => e => hz => o => ho => z0 => ez => i =>
    XRUN_MKF.k(xt, w, roots, ok, ms, z, hok, er, T, hT, e, hz, o, z0, U64.up(32n, 1n), {==},
      RL59.XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm), i,
      hy(ms, z, hok, er, T, hT, e, hz, U64.up(32n, 1n), {==}, o, ho))
