# bridge-wire 1, layer 3: law tar_cli wired, with only the open parameters
# left typed:
#   cgz  : CE24.CGZ()   -- bridge-gzo's CE_GZ (in progress)
#   pxz  : XG35.PXZA(xt)  -- tar t over gzip: streamed long heads (user decision)
#   pxa  : XG52.PXA(xt)   -- tar x of gzip'd stdin: the same case
#   pxf  : XF49.PXAF(xt)  -- tar x of a gzip'd archive FILE: the same case
#   ptqa : CL27.PTQA()  -- tar c's stdout run's target facts (the user's hL decision)
# PXF = rl66 PXF_MK(ls22 XBFV, LS_PLAIN, cgz, rl68 FX0, rl69 HMW,
# xf27 XRFP_MK1(xf37 HYPSF_MKF(xf43 KPFA_MK)), xf28 XRFZ_MK(xf49 GHYPSZ_MK(pxf)), LS_GZ);
# PZS = ce32 PZSX; PEN, PXS from wr1/wr2; tar_cli = cl33 TCLIZ.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../small.bend as SM
import ../fsm.bend as Fm
import ./cl27.bend as CL27
import ./cl33.bend as CL33
import ./ce24.bend as CE24
import ./ce32.bend as CE32
import ./ls22.bend as LS22
import ./ls28.bend as L28
import ./rl66.bend as RL66
import ./rl68.bend as RL68
import ./rl69.bend as RL69
import ./xf27.bend as XF27
import ./xf28.bend as XF28
import ./xf37.bend as XF37
import ./xf43.bend as XF43
import ./xf49.bend as XF49
import ./xg35.bend as XG35
import ./xg52.bend as XG52
import ./wr1.bend as WR1
import ./wr2.bend as WR2
import ../../bend2-libs/u64/u64.bend as U64

# the plain archive file's walk (no parameters)
def XRFPW(+xt: U32) -> RL66.XRFP(xt):
  XF27.XRFP_MK1(xt, XF37.HYPSF_MKF(xt, XF43.KPFA_MK()))

# the gzip'd archive file's walk
def XRFZW(+xt: U32, pxf: XF49.PXAF(xt)) -> RL66.XRFZ(xt):
  XF28.XRFZ_MK(xt, XF49.GHYPSZ_MK(xt, pxf))

# tar x -[z][v]f F of tar c's archive file (CL27's parameter type)
def PXFW(+xt: U32, cgz: CE24.CGZ(), pxz: XG35.PXZA(xt), pxf: XF49.PXAF(xt)) -> CL27.PXF(xt):
  RL66.PXF_MK(xt, w => roots => LS22.XBFV(w, roots), L28.LS_PLAIN(xt), cgz,
    w => roots => f => B => ok => fo => hd0 => hdk => RL68.FX0(w, roots, f, B, ok, fo, hd0, hdk),
    B => RL69.HMW(B), XRFPW(xt), XRFZW(xt, pxf), WR1.LGZW(xt, pxz))

# Laws.tar_cli in direct-call style: the law's binders are parameters (hl 1:
# with hL, a law-typed Pi RETURN type compared against another overflows the
# stock checker's stack, so wirings and PROOF.bend call TCLID, not TCLIW)
def TCLID(+xt: U32, cgz: CE24.CGZ(), cgz2: CE24.CGZ(), cgz3: CE24.CGZ(), pxz: XG35.PXZA(xt), pxz2: XG35.PXZA(xt), pxz3: XG35.PXZA(xt),
    pxa: XG52.PXA(xt), pxf: XF49.PXAF(xt), ptqa: CL27.PTQA(),
    +z: Bool, cv: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +threads: U32, +f: String,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(Fm.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool}) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  CL33.TCLIZ(xt, z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive,
    WR1.PENW(xt, cgz, pxz), WR2.PXSW(xt, cgz2, pxz2, pxa), PXFW(xt, cgz3, pxz3, pxf), L28.LS_PLAIN(xt), ptqa, CE32.PZSX())

# Laws.tar_cli, exactly LAWS.bend's statement
# (a Pi-typed parameter is linear: cgz and pxz are taken once per use, the
#  same lemma passed three times once they close)
def TCLIW(+xt: U32, cgz: CE24.CGZ(), cgz2: CE24.CGZ(), cgz3: CE24.CGZ(), pxz: XG35.PXZA(xt), pxz2: XG35.PXZA(xt), pxz3: XG35.PXZA(xt),
    pxa: XG52.PXA(xt), pxf: XF49.PXAF(xt), ptqa: CL27.PTQA()) ->
  @+z: Bool -> @+cv: Bool -> @+k: Nat -> @+xv: Bool -> @+w: Fs.World -> @+roots: List<&2, String> -> @+threads: U32 -> @+f: String ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+fo: {Wo.arch_ok(w, roots, f) == True{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @+hL: {Nat.is_lt(Fm.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool} ->
  @+alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool} ->
  {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  z => cv => k => xv => w => roots => threads => f => ok => fo => sm => hL => alive =>
    TCLID(xt, cgz, cgz2, cgz3, pxz, pxz2, pxz3, pxa, pxf, ptqa, z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive)
