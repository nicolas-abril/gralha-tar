# bridge-wire 1, layer 4: law tar_real at any archive name f and any
# thread count xt for tar x.
#   f "-": wr2 TREALW's parts (rl67 TREAL: tar x of the standard input).
#   f not "-": F = typed(f) is f, a fresh single component of the current
#   directory (Wo.in_ok), and Tar.arch_put writes tar c's output there as
#   tar c's QPut would (APW: cl11 W1 with new_meta(w, 438), cl15's MISS);
#   tar x -f F is rl66 PXR_MK's CL27.PXR (B on the standard input is not
#   read: QOpenIn replaces it by F's bytes), the entries are wr1 PENW's,
#   and the model's round trip at W1 is cl27 FFIN2's tail (cl11 ENT/EXP,
#   cl12 RT, fsm38 RT_ALL). tar c's output is bytes (db1 DCR).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./fsm1.bend as F1
import ./fsm38.bend as F38
import ./cl11.bend as C11
import ./cl12.bend as C12
import ./cl13.bend as C13
import ./cl15.bend as C15
import ./cl27.bend as CL27
import ./db1.bend as DB1
import ./ce24.bend as CE24
import ./ls22.bend as LS22
import ./ls28.bend as L28
import ./rl66.bend as RL66
import ./rl67.bend as RL67
import ./rl68.bend as RL68
import ./rl69.bend as RL69
import ./xf49.bend as XF49
import ./xg35.bend as XG35
import ./xg52.bend as XG52
import ./wr1.bend as WR1
import ./wr2.bend as WR2
import ./wr3.bend as WR3
import ./cg9c1.bend as CG9C1
import ./pz8x.bend as PZ8X
import ./hl1.bend as HL1
import ../../bend2-libs/u64/u64.bend as U64

# wput of a fresh single component F: W1 with new_meta(w, 438), any bytes
# (cl15 WPUT0 at B)
def WPUTB(+w: Fs.World, +F: String, +B: List<&2, U32>, +hc: {M.cname_ok(F) == True{} : Bool},
    +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool})
    -> {Tar.wput(w, F, B, False{}) == C11.W1(w, F, M.new_meta(w, 438), B) : Fs.World}:
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      Equal.cong(M.Rv, Fs.World, r => Tar.wp_rv(r, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, B, False{}), M.res(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, wc, F, True{}), M.VMiss{wc, F}, C15.MISS(ns, wr, wc, us, gs, eu, eg, um, nw, F, hc, hf))

# arch_put of a name that is not "-": W1
def APW(+w: Fs.World, +roots: List<&2, String>, +f: String, +B: List<&2, U32>, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.arch_put(w, Wo.typed(f), B) == C11.W1(w, f, M.new_meta(w, 438), B) : Fs.World}:
  %Equal.sym(Bool, String.eq(Wo.typed(f), "-"), False{}, RL66.HPF(w, roots, f, fo, hd0)) : {Tar.arch_put_if(_, w, Wo.typed(f), B) == C11.W1(w, f, M.new_meta(w, 438), B) : Fs.World}
  %Equal.sym(String, Hs.utf8(Wo.typed(f)), f, RL66.HUF(w, roots, f, fo)) : {Tar.wput(w, _, B, False{}) == C11.W1(w, f, M.new_meta(w, 438), B) : Fs.World}
  WPUTB(w, f, B, CL27.HCF(w, roots, f, hd0, fo), CL27.HFF(w, roots, f, hd0, fo))

# tar_real's file case
def TREALF(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +f: String, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    pxr: CL27.PXR(xt), pen: CL27.PEN(xt))
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  +hdk = DB1.DCR(w, roots, gz, level, threads, True{})
  +ex = pxr(w, roots, gz, level, threads, f, Tar.run_create(w, roots, gz, level, threads), ok, fo, hd0, sm, Inl{({==}, alive)}, hdk)
  +en = pen(w, roots, gz, level, threads, ok, alive, CL27.SML(w, roots, sm))
  %Equal.sym(Fs.World, Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), APW(w, roots, f, Tar.run_create(w, roots, gz, level, threads), fo, hd0)) : {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt, Wo.clear(_, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(Fs.World, Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots)), M.fs_apply(Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt), Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots)), ex) : {Wo.view(_, roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(List<&2, Fs.Xe>, Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt), Wo.entries(w, roots), en) : {Wo.view(M.fs_apply(_, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %C11.ENT(w, roots, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads), ok) : {Wo.view(M.fs_apply(_, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %C11.EXP(w, roots, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads), ok) : {Wo.view(M.fs_apply(M.entries(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots), Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == _ : List<&2, Fs.Ent>}
  F38.RT_ALL(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads)), roots, C12.RT(w, roots, f, M.new_meta(w, 438), Tar.run_create(w, roots, gz, level, threads), ok, CL27.HCF(w, roots, f, hd0, fo), CL27.HFF(w, roots, f, hd0, fo), C13.MNEW(w, 438), hdk))

# split on f == "-"
def TREALC(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +f: String, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +c: Bool, +ec: {String.eq(f, "-") == c : Bool},
    pxs: CL27.PXS(xt), pen: CL27.PEN(xt), pxr: CL27.PXR(xt), pen2: CL27.PEN(xt))
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  match c:
    case True{}:
      %Equal.sym(String, f, "-", F1.seqs(f, "-", ec)) : {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(_), xt, Wo.clear(Tar.arch_put(w, Wo.typed(_), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
      RL67.TREAL(xt, w, roots, gz, level, threads, ok, alive, sm, pxs, pen)
    case False{}:
      TREALF(xt, w, roots, gz, level, threads, ok, alive, sm, f, fo, ec, pxr, pen2)

# tar x -f F as run_extract (CL27's PXR), as wr3 PXFW
def PXRW(+xt: U32, cgz: CE24.CGZ(), pxz: XG35.PXZA(xt), pxf: XF49.PXAF(xt)) -> CL27.PXR(xt):
  RL66.PXR_MK(xt, w => roots => LS22.XBFV(w, roots), L28.LS_PLAIN(xt), cgz,
    w => roots => f => B => ok => fo => hd0 => hdk => RL68.FX0(w, roots, f, B, ok, fo, hd0, hdk),
    B => RL69.HMW(B), WR3.XRFPW(xt), WR3.XRFZW(xt, pxf), WR1.LGZW(xt, pxz))

# Laws.tar_real, direct-call form (a Pi-typed parameter is linear: one
# copy per use)
def TREALD(+xt: U32, cgz: CE24.CGZ(), cgz2: CE24.CGZ(), cgz3: CE24.CGZ(), cgz4: CE24.CGZ(),
    pxz: XG35.PXZA(xt), pxz2: XG35.PXZA(xt), pxz3: XG35.PXZA(xt), pxz4: XG35.PXZA(xt), pxa: XG52.PXA(xt), pxf: XF49.PXAF(xt),
    +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +f: String, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool})
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  TREALC(xt, w, roots, gz, level, threads, ok, alive, sm, f, fo, String.eq(f, "-"), {==},
    WR2.PXSW(xt, cgz, pxz, pxa), WR1.PENW(xt, cgz2, pxz2), PXRW(xt, cgz3, pxz3, pxf), WR1.PENW(xt, cgz4, pxz4))

# Laws.tar_real with every parameter closed (the law's xthreads is linear:
# it is taken once here, as +xt)
def TREALP(+w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +xt: U32, +f: String, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool})
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  TREALD(xt, CG9C1.CE_GZ(), CG9C1.CE_GZ(), CG9C1.CE_GZ(), CG9C1.CE_GZ(), PZ8X.PXZL0(xt), PZ8X.PXZL0(xt), PZ8X.PXZL0(xt), PZ8X.PXZL0(xt), PZ8X.PXAL0(xt), PZ8X.PXFL0(xt), w, roots, gz, level, threads, ok, alive, sm, f, fo)

# Laws.tar_cli with every parameter closed, any xthreads (wr3 TCLID)
def TCLIP(+z: Bool, cv: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +threads: U32, +f: String,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(M.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool}, +xt: U32) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  WR3.TCLID(xt, CG9C1.CE_GZ(), CG9C1.CE_GZ(), CG9C1.CE_GZ(), PZ8X.PXZL0(xt), PZ8X.PXZL0(xt), PZ8X.PXZL0(xt), PZ8X.PXAL0(xt), PZ8X.PXFL0(xt), HL1.PTQA_MK(), z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive)
