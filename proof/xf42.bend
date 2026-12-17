# bridge-xfile, layer 42: the TYPE of xf25 XRFP_MK's member steps (moved out of xf25 so a light
# file can state its result in it: a verbatim copy holding U64.up(64n, 1n)
# does not convert -- the checker expands the literal; an alias does).
#   (xf25 and xf27 state XF42.HYPSF(xt) itself: with the parameter xt an
#   alias no longer converts by name.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl64.bend as RL64
import ./rl79.bend as RL79
import ./cl11.bend as C11
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./xf24.bend as XF24
import ../../bend2-libs/u64/u64.bend as U64

# the member steps over the file, for every member list, with their fuel
def HYPSF(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+f: String -> @+v: Bool -> @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} -> @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} -> @+fo: {Wo.in_ok(w, roots, f) == True{} : Bool} -> @+hd0: {String.eq(f, "-") == False{} : Bool} ->
  @+iF: Nat -> @+ms: List<&2, CE1.Mm> -> @+z: Nat -> RL64.CENF(w, roots, ms, z,
    @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
    Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, XF24.HYPF(ms, cs, z, U, RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), v, Tar.afd(), CE2.plain(ms, z), iF, CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(Tar.fsize(CE2.plain(ms, z))), o)) == True{} : Bool}>>)
