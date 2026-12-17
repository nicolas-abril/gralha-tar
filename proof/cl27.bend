# bridge-cli 10: law tar_cli assembled (TCLI). Every result that has not
# landed yet is an explicit typed parameter (the P* types below), so wiring
# Laws.tar_cli in PROOF.bend is one application of TCLI:
#   PEN   tar_entries (LAWS.bend's statement; PROOF.bend's tar_entries)
#   PXS   tar x of tar c's output on stdin, -v or not: the run's world is
#         fs_apply of what tar t lists (rl1 TOP's `ex`, at any verbose flag)
#   PXF   the same for tar x of the archive file F (EXT(XFile)), for an
#         archive XB: tar c's stdout output (alive), or (plain) any CEN
#         member stream (bridge-entries' ce18 CEN: plain(ms, Z), Z >= 1024)
#   PLS   LS_PLAIN (bridge-list): tar t of plain(ms, Z) lists rdall(ms)
#   PTQA  CT.TQA_ALL (bridge-clitgt): the stdout run's target facts, n steps;
#         takes the law's hL (fewer than 2^64 nodes) after sm (CT7.PTQAL)
#   PTAIL bridge-cli's own next step (FTAIL), plain only: the file run's
#         end when cl25 FRUN reaches the tail pair (case (B)); gzip'd, the
#         runs stay related to the end (cl28 LOCKZ), no tail case
# "-": cl7t VC (tar c -v), cl3 (CWLD/COUT/DIED/XDASH), cl5t HW, PXS, PEN,
# fsm38 RT_ALL.  F: cl25 CLI0 + FRUN at depth(); case (A) (FA: the file
# run related to the stdout run at its stop) gives F's bytes = tar c's
# stdout output, alive; case (B) is PTAIL; then PXF + PEN/PLS + cl11
# ENT/EXP + cl12 RT + fsm38 RT_ALL at W1 = w + F.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ../world.bend as Wo
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./fsm1.bend as F1
import ./fsm38.bend as F38
import ./rl1.bend as RL1
import ./db1.bend as DB
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./ce18.bend as CE18
import ./cl2.bend as C2
import ./cl3.bend as C3
import ./cl4u.bend as C4U
import ./cl5t.bend as C5
import ./cl7t.bend as C7T
import ./cl11.bend as C11
import ./cl12.bend as C12
import ./cl13.bend as C13
import ./cl18.bend as C18
import ./cl19.bend as C19
import ./cl21.bend as C21
import ./cl23.bend as C23
import ./cl25.bend as C25
import ./cl28.bend as CL28

# The archive file's bytes B: tar c's standard output (that run alive), or,
# plain, a member stream as bridge-entries' CEN gives it (any Z >= 1024)
def XB(+w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32, +B: List<&2, U32>) -> Type:
  Either<&1, &1,
    Sigma<&1, &1, {B == Tar.run_create(w, roots, gz, level, threads) : List<&2, U32>}, _ => {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool}>,
    Sigma<&1, &1, {gz == False{} : Bool}, _ => CE18.CEN(w, roots, B)>>

# Parameters (results not landed yet)
# ---------------------------------

# tar_entries, as LAWS.bend states it
def PEN(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} ->
  @+sm: {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}

# tar x -[z][v]f - of tar c's output (EXT(XIn) with the verbose flag v; at v = False this is rl1 TOP's ex)
def PXS(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 -> @+v: Bool ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  {Tar.mt_world(Tar.m_run(Tar.xdepth_in(Tar.run_create(w, roots, gz, level, threads)), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{gz, v, "-"}}, Tar.mw_new(Tar.OqM{}, Wo.clear(w, roots), Tar.run_create(w, roots, gz, level, threads), xt)))) == M.fs_apply(Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt), Wo.clear(w, roots)) : Fs.World}

# tar x -[z][v]f F with F (bytes B) made by tar c in the current directory (EXT(XFile), xf14 XTAME for its TAME)
def PXF(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 -> @+v: Bool -> @+f: String -> @+B: List<&2, U32> ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+fo: {Wo.in_ok(w, roots, f) == True{} : Bool} ->
  @+hd0: {String.eq(f, "-") == False{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @xb: XB(w, roots, gz, level, threads, B) ->
  @+hdk: {M.data_ok(B) == True{} : Bool} ->
  {Tar.cli_extract(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), [], Wo.x_args(gz, v, f), xt) == M.fs_apply(Tar.run_list(B, gz, "-", xt), Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)) : Fs.World}

# tar x -f F as run_extract (tar_real's file case: F made by tar c, B on
# the standard input, not read)
def PXR(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 -> @+f: String -> @+B: List<&2, U32> ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+fo: {Wo.in_ok(w, roots, f) == True{} : Bool} ->
  @+hd0: {String.eq(f, "-") == False{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @xb: XB(w, roots, gz, level, threads, B) ->
  @+hdk: {M.data_ok(B) == True{} : Bool} ->
  {Tar.run_extract(B, gz, Wo.typed(f), xt, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)) == M.fs_apply(Tar.run_list(B, gz, "-", xt), Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)) : Fs.World}

# LS_PLAIN over CEN's facts
def PLS(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+T: U64.U64 -> @+hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool} ->
  @+e: Nat -> @+hz: {z == Nat.add(U32.to_nat(1024), e) : Nat} ->
  {Tar.run_list(CE2.plain(ms, z), False{}, "-", xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}

# CT.TQA_ALL (n kept a variable)
def PTQA() -> Type:
  @+n: Nat -> @+gz: Bool -> @+ns: List<&2, Fs.Node> -> @+wr: Nat -> @+wc: Nat -> @+us: List<&2, Fs.Acct> -> @+gs: List<&2, Fs.Acct> -> @+eu: U32 -> @+eg: U32 -> @+um: U32 -> @+nw: U64.U64 -> @+roots: List<&2, String> -> @+level: U32 -> @+threads: U32 -> @+F: String ->
  @+ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool} ->
  @+sm: {SM.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @+hL: {Nat.is_lt(M.nlen(Fs.nodes(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw})), U64.up(64n, 1n)) == True{} : Bool} ->
  @+fo: {Wo.arch_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, F) == True{} : Bool} ->
  @+hd0: {String.eq(F, "-") == False{} : Bool} ->
  C23.TQA(n, gz, ns, wr, wc, us, gs, eu, eg, um, nw, roots, level, threads, F)

# The file run's end (tar c -f F)
# ------------------------------

# tar c's stdout run as XB's first case wants it, at depth d
def XBd(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32, +B: List<&2, U32>) -> Type:
  Either<&1, &1,
    Sigma<&1, &1, {B == Tar.mt_out(Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th))) : List<&2, U32>}, _ => {Bool.not(Tar.mt_ended(Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)))) == False{} : Bool}>,
    Sigma<&1, &1, {z == False{} : Bool}, _ => CE18.CEN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, B)>>

# the cli run (cl25 Y0) at depth d leaves F holding B, nothing on stdout
def FOKd(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32) -> Type:
  Sigma<&1, &1, List<&2, U32>, B =>
  Sigma<&1, &1, {Tar.cli_world(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B) : Fs.World}, _ =>
  Sigma<&1, &1, {Tar.cli_out(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == [] : List<&2, U32>}, _ =>
  Sigma<&1, &1, {M.data_ok(B) == True{} : Bool}, _ =>
  XBd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th, B)>>>>

# cl25 OUT's case (B): the tail pair at kk, the run's end any stop after it
def INR(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32) -> Type:
  Sigma<&1, &1, Nat, kk => Sigma<&1, &1, C23.TlM(Tar.m_steps(kk, C25.TFF(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), Tar.m_steps(kk, C25.T0S(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), C23.PVK(kk, z, ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th), ns, wr, wc, us, gs, eu, eg, um, nw, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), [], th, U64.U64{0, 1}, U64.from_nat(M.nlen(ns)), Tar.path_out(Wo.typed(f)), z), _ =>
    @c: Nat -> {Tar.mt_stop(Tar.m_steps(c, Tar.m_steps(kk, C25.TFF(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == True{} : Bool} -> {Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)) == Tar.m_steps(c, Tar.m_steps(kk, C25.TFF(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th))) : Tar.Mt}>>

# bridge-cli's own next step (plain: FTAIL), as a parameter until proved (gzip'd: no tail case, cl28)
def TAILd(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32) -> Type:
  @q: INR(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th) ->
  @+hs: {Tar.mt_stop(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th))) == True{} : Bool} ->
  @+al: {Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == False{} : Bool} ->
  FOKd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)

def PTAIL() -> Type:
  @+d: Nat -> @+ns: List<&2, Fs.Node> -> @+wr: Nat -> @+wc: Nat -> @+us: List<&2, Fs.Acct> -> @+gs: List<&2, Fs.Acct> -> @+eu: U32 -> @+eg: U32 -> @+um: U32 -> @+nw: U64.U64 -> @+roots: List<&2, String> -> @+k: Nat -> @+f: String -> @+th: U32 ->
  @+ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool} ->
  @+sm: {SM.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @+fo: {Wo.arch_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f) == True{} : Bool} ->
  @+hd0: {String.eq(f, "-") == False{} : Bool} ->
  TAILd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, False{}, k, f, th)

# Small facts
# -----------

def ORF(a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == True{} : Bool}, ha)
    case False{}:
      h

# rt_ok's parts
def FSOK(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}) -> {M.fs_ok(w) == True{} : Bool}:
  F1.andl(M.fs_ok(w), M.ids_ok(w), F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), h))

def HDC(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}) -> {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool}:
  +a = F1.andl(Bool.and(M.is_dir(M.nget(Fs.nodes(w), Fs.root(w))), M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w)))), Bool.and(M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.root(w))), Fs.nodes(w)), M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)))), FSOK(w, roots, h))
  F1.andr(M.is_dir(M.nget(Fs.nodes(w), Fs.root(w))), M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))), a)

def NOK(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}) -> {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}:
  +a = F1.andr(Bool.and(M.is_dir(M.nget(Fs.nodes(w), Fs.root(w))), M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w)))), Bool.and(M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.root(w))), Fs.nodes(w)), M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)))), FSOK(w, roots, h))
  F1.andl(M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.root(w))), Fs.nodes(w)), M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w))), a)

# xsmall's small part

# with the bounds as variables (a closed 2^64 in a conversion overflows the checker)
def SMLG(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat, +h: {SM.xsmall_b(w, roots, B32, B40, B64) == True{} : Bool}) -> {SM.small_b(w, roots, B32, B40, B64) == True{} : Bool}:
  F1.andl(SM.small_b(w, roots, B32, B40, B64), Nat.is_lt(SM.xfd(M.entries(w, roots)), B32), h)

def SML(+w: Fs.World, +roots: List<&2, String>, +h: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}) -> {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}:
  SMLG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), h)

# arch_ok's parts
def AOR(+w: Fs.World, +roots: List<&2, String>, +f: String, +h: {Wo.arch_ok(w, roots, f) == True{} : Bool}) -> {Bool.and(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), Wo.u8_all(roots)) == True{} : Bool}:
  F1.andr(M.arch_ok(w, roots, f), Bool.and(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), Wo.u8_all(roots)), h)

def HU(+w: Fs.World, +roots: List<&2, String>, +f: String, +h: {Wo.arch_ok(w, roots, f) == True{} : Bool}) -> {Wo.u8_all(roots) == True{} : Bool}:
  F1.andr(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), Wo.u8_all(roots), AOR(w, roots, f, h))

# in_ok from arch_ok (the roots need not be typed in in_ok)
def AIN(+w: Fs.World, +roots: List<&2, String>, +f: String, +h: {Wo.arch_ok(w, roots, f) == True{} : Bool}) -> {Wo.in_ok(w, roots, f) == True{} : Bool}:
  Arr.BP.and.mk(M.arch_ok(w, roots, f), Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), F1.andl(M.arch_ok(w, roots, f), Bool.and(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), Wo.u8_all(roots)), h), F1.andl(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), Wo.u8_all(roots), AOR(w, roots, f, h)))

def AORI(+w: Fs.World, +roots: List<&2, String>, +f: String, +h: {Wo.in_ok(w, roots, f) == True{} : Bool}) -> {Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)) == True{} : Bool}:
  F1.andr(M.arch_ok(w, roots, f), Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), h)

def HO(+w: Fs.World, +roots: List<&2, String>, +f: String, +h: {Wo.in_ok(w, roots, f) == True{} : Bool}) -> {Hd.utf8_ok(f) == True{} : Bool}:
  F1.andl(Hd.utf8_ok(f), Tar.fits(65536n, f), AORI(w, roots, f, h))

def HFL(+w: Fs.World, +roots: List<&2, String>, +f: String, +h: {Wo.in_ok(w, roots, f) == True{} : Bool}) -> {Tar.fits(65536n, f) == True{} : Bool}:
  F1.andr(Hd.utf8_ok(f), Tar.fits(65536n, f), AORI(w, roots, f, h))

# F not "-": cname_ok F, F fresh in the current directory
def MAF(+w: Fs.World, +roots: List<&2, String>, +f: String, +hd0: {String.eq(f, "-") == False{} : Bool}, +h: {Wo.in_ok(w, roots, f) == True{} : Bool})
    -> {Bool.and(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f)) == True{} : Bool}:
  ORF(String.eq(f, "-"), Bool.and(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f)), hd0,
    F1.andl(M.arch_ok(w, roots, f), Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), h))

def HCF(+w: Fs.World, +roots: List<&2, String>, +f: String, +hd0: {String.eq(f, "-") == False{} : Bool}, +h: {Wo.in_ok(w, roots, f) == True{} : Bool}) -> {M.cname_ok(f) == True{} : Bool}:
  F1.andl(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f)), F1.andl(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f), MAF(w, roots, f, hd0, h)))

def HFF(+w: Fs.World, +roots: List<&2, String>, +f: String, +hd0: {String.eq(f, "-") == False{} : Bool}, +h: {Wo.in_ok(w, roots, f) == True{} : Bool}) -> {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f)) == True{} : Bool}:
  F1.andr(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f)), F1.andl(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f), MAF(w, roots, f, hd0, h)))

# a stopped, ended state: its stdout twin (cl21 cs) is ended too
def ENDC(s: Bool, st: Tar.St, +z: Bool, +h: {Bool.not(Tar.ended(s, st)) == False{} : Bool}) -> {Tar.ended(s, C21.cs(st, z)) == True{} : Bool}:
  match s:
    case False{}:
      Arr.C1.Bool.clash.tf({Tar.ended(False{}, C21.cs(st, z)) == True{} : Bool}, h)
    case True{}:
      match st:
        case Tar.SArgs{}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SArgs{}, z)) == True{} : Bool}, h)
        case Tar.SEnv{}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SEnv{}, z)) == True{} : Bool}, h)
        case Tar.SThreads{x0, x1, x2, x3, x4}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SThreads{x0, x1, x2, x3, x4}, z)) == True{} : Bool}, h)
        case Tar.SMan{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SMan{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SManSay{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SManSay{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SCreated{x0, x1}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCreated{x0, x1}, z)) == True{} : Bool}, h)
        case Tar.SHead{x0, x1}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SHead{x0, x1}, z)) == True{} : Bool}, h)
        case Tar.SFillW{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SFillW{x0, x1, x2, x3, x4, x5, x6, x7, x8}, z)) == True{} : Bool}, h)
        case Tar.SPlainW{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SPlainW{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SParts{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SParts{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SXIn{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXIn{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SWalk{x0, x1, x2, x3, x4, x5, x6}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SWalk{x0, x1, x2, x3, x4, x5, x6}, z)) == True{} : Bool}, h)
        case Tar.SXSay{x0, x1, x2, x3, x4, x5, x6, x7}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXSay{x0, x1, x2, x3, x4, x5, x6, x7}, z)) == True{} : Bool}, h)
        case Tar.SXPut{x0, x1, x2, x3, x4, x5}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXPut{x0, x1, x2, x3, x4, x5}, z)) == True{} : Bool}, h)
        case Tar.SLSize{x0}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SLSize{x0}, z)) == True{} : Bool}, h)
        case Tar.SLFirst{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SLFirst{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SLNext{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SLNext{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SLHdr{x0, x1, x2, x3, x4}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SLHdr{x0, x1, x2, x3, x4}, z)) == True{} : Bool}, h)
        case Tar.SXSize{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXSize{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SXFirst{x0, x1, x2, x3, x4, x5}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXFirst{x0, x1, x2, x3, x4, x5}, z)) == True{} : Bool}, h)
        case Tar.SOIn{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOIn{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SLv{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SLv{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SOArr{x0, x1, x2, x3, x4, x5}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOArr{x0, x1, x2, x3, x4, x5}, z)) == True{} : Bool}, h)
        case Tar.SXa{x0, x1, x2, x3, x4, x5, x6, x7}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXa{x0, x1, x2, x3, x4, x5, x6, x7}, z)) == True{} : Bool}, h)
        case Tar.SXEnt{x0, x1, x2, x3, x4, x5}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXEnt{x0, x1, x2, x3, x4, x5}, z)) == True{} : Bool}, h)
        case Tar.SXEntW{x0, x1}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXEntW{x0, x1}, z)) == True{} : Bool}, h)
        case Tar.SX{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SX{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SXMeta{x0, x1, x2, x3, x4, x5, x6, x7}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXMeta{x0, x1, x2, x3, x4, x5, x6, x7}, z)) == True{} : Bool}, h)
        case Tar.SXClose{x0, x1, x2, x3, x4, x5, x6}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXClose{x0, x1, x2, x3, x4, x5, x6}, z)) == True{} : Bool}, h)
        case Tar.SXStop{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXStop{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SXChk{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXChk{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SXChk2{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXChk2{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SXWho{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXWho{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SOIn2{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOIn2{x0, x1, x2, x3, x4, x5, x6, x7, x8}, z)) == True{} : Bool}, h)
        case Tar.SOFeed{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOFeed{x0, x1, x2, x3, x4, x5, x6, x7, x8}, z)) == True{} : Bool}, h)
        case Tar.SOFeedIn{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOFeedIn{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9}, z)) == True{} : Bool}, h)
        case Tar.SOYield{x0, x1, x2, x3, x4, x5, x6}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOYield{x0, x1, x2, x3, x4, x5, x6}, z)) == True{} : Bool}, h)
        case Tar.SOWin{x0, x1, x2, x3, x4, x5}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SOWin{x0, x1, x2, x3, x4, x5}, z)) == True{} : Bool}, h)
        case Tar.SORd{x0, x1, x2, x3, x4, x5}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SORd{x0, x1, x2, x3, x4, x5}, z)) == True{} : Bool}, h)
        case Tar.SXOpen{x0, x1, x2}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SXOpen{x0, x1, x2}, z)) == True{} : Bool}, h)
        case Tar.SLOpen{}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SLOpen{}, z)) == True{} : Bool}, h)
        case Tar.SCrOut{x0, x1}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCrOut{x0, x1}, z)) == True{} : Bool}, h)
        case Tar.SCrId{x0, x1}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCrId{x0, x1}, z)) == True{} : Bool}, h)
        case Tar.SCrHead{x0, x1}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCrHead{x0, x1}, z)) == True{} : Bool}, h)
        case Tar.SScan{x0, x1, x2, x3, x4}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SScan{x0, x1, x2, x3, x4}, z)) == True{} : Bool}, h)
        case Tar.SCRead{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCRead{x0, x1, x2, x3, x4, x5, x6, x7, x8}, z)) == True{} : Bool}, h)
        case Tar.SCRd{x0, x1, x2, x3, x4, x5, x6, x7}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCRd{x0, x1, x2, x3, x4, x5, x6, x7}, z)) == True{} : Bool}, h)
        case Tar.SCPlain{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCPlain{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SCParts{x0, x1, x2, x3}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCParts{x0, x1, x2, x3}, z)) == True{} : Bool}, h)
        case Tar.SCTrail{x0}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SCTrail{x0}, z)) == True{} : Bool}, h)
        case Tar.SEnd{}:
          {==}
        case Tar.SDie{}:
          Arr.C1.Bool.clash.tf({Tar.ended(True{}, C21.cs(Tar.SDie{}, z)) == True{} : Bool}, h)

# Case (A): the file run (stopped, alive) related to the stdout run
# -----------------------------------------------------------------
def FA(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32, tf: Tar.Mt, -ts: Tar.Mt, rel: C23.Rel(tf, ts, ns, wr, wc, us, gs, eu, eg, um, nw, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), [], th, U64.U64{0, 1}, U64.from_nat(M.nlen(ns)), Tar.path_out(Wo.typed(f)), z),
    +e1: {Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)) == tf : Tar.Mt}, +e2: {Tar.m_steps(C2.pw(d), C25.T0S(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)) == ts : Tar.Mt},
    +al: {Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == False{} : Bool}) -> FOKd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th):
  match tf:
    case Tar.Mt{st, Tar.Mr{a, mw, s}}:
      match rel:
        case (+o, r1):
          match r1:
            case (+fds, r2):
              match r2:
                case (+tr, r3):
                  match r3:
                    case (+ms, r4):
                      match r4:
                        case (+log, r5):
                          match r5:
                            case (+em, r6):
                              match r6:
                                case (+et, vs):
                                  +eqt = Equal.trans(Tar.Mt, Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), Tar.Mt{st, Tar.Mr{a, mw, s}}, Tar.Mt{st, Tar.Mr{a, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), s}}, e1, Equal.cong(Tar.Mw, Tar.Mt, x => Tar.Mt{st, Tar.Mr{a, x, s}}, mw, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), em))
                                  +ew = Equal.cong(Tar.Mt, Fs.World, t => Tar.cli_world(Tar.mt_cr(t)), Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), Tar.Mt{st, Tar.Mr{a, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), s}}, eqt)
                                  +eo = Equal.cong(Tar.Mt, List<&2, U32>, t => Tar.cli_out(Tar.mt_cr(t)), Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), Tar.Mt{st, Tar.Mr{a, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), s}}, eqt)
                                  +al2 = Equal.trans(Bool, Tar.cr_died(Tar.mt_cr(Tar.Mt{st, Tar.Mr{a, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), s}})), Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))), False{}, Equal.sym(Bool, Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))), Tar.cr_died(Tar.mt_cr(Tar.Mt{st, Tar.Mr{a, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), s}})), Equal.cong(Tar.Mt, Bool, t => Tar.cr_died(Tar.mt_cr(t)), Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), Tar.Mt{st, Tar.Mr{a, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), fds, [], o, th, tr, ms, log), s}}, eqt)), al)
                                  +he = ENDC(s, st, z, al2)
                                  +ets = Equal.trans(Tar.Mt, Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), ts, Tar.Mt{C21.cs(st, z), Tar.Mr{a, C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log), s}}, Equal.trans(Tar.Mt, Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), Tar.m_steps(C2.pw(d), C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), ts, Equal.sym(Tar.Mt, Tar.m_steps(C2.pw(d), C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), C7T.MS(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th))), e2), et)
                                  +eB = Equal.sym(List<&2, U32>, Tar.mt_out(Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th))), Tar.mt_out(Tar.Mt{C21.cs(st, z), Tar.Mr{a, C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log), s}}), Equal.cong(Tar.Mt, List<&2, U32>, t => Tar.mt_out(t), Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), Tar.Mt{C21.cs(st, z), Tar.Mr{a, C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log), s}}, ets))
                                  +eE = Equal.trans(Bool, Bool.not(Tar.mt_ended(Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)))), Bool.not(Tar.ended(s, C21.cs(st, z))), False{}, Equal.cong(Tar.Mt, Bool, t => Bool.not(Tar.mt_ended(t)), Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), Tar.Mt{C21.cs(st, z), Tar.Mr{a, C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log), s}}, ets), Equal.cong(Bool, Bool, b => Bool.not(b), Tar.ended(s, C21.cs(st, z)), True{}, he))
                                  +hdk = Equal.trans(Bool, M.data_ok(List.reverse(&2, U32, o)), M.data_ok(Tar.mt_out(Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)))), True{}, Equal.cong(List<&2, U32>, Bool, x => M.data_ok(x), List.reverse(&2, U32, o), Tar.mt_out(Tar.m_run(d, C19.T0(z, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th))), eB), DB.DGO(d, Tar.cr_begin(True{}, roots, Tar.m_cfg(z, Wo.lvl(k), th, True{})), Tar.mw_new(Tar.OqM{}, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, [], th), {==}))
                                  (List.reverse(&2, U32, o), (ew, (eo, (hdk, Inl{(eB, eE)}))))

# case (A) or (B) of cl25 OUT
def FCA(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32, out: C25.OUT(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th),
    +hs: {Tar.mt_stop(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th))) == True{} : Bool},
    +al: {Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == False{} : Bool}, tail: TAILd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)) -> FOKd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th):
  match out:
    case Inl{p}:
      match p:
        case (+e, rel):
          FA(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th, Tar.m_steps(C2.pw(d), C25.TFF(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), Tar.m_steps(C2.pw(d), C25.T0S(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)), rel, e, {==}, al)
    case Inr{q}:
      tail(q, hs, al)

# gzip'd: related to the stdout run at 2^d steps (cl28 LOCKZ), the run's end (cl25 EA): case (A)
def FGZ(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +k: Nat, +f: String, +th: U32, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool}, +hno: {M.nodes_ok(ns, ns, 0n, wr) == True{} : Bool},
    +hc: {M.cname_ok(f) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), f)) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +ho: {Hd.utf8_ok(f) == True{} : Bool}, +hfl: {Tar.fits(65536n, f) == True{} : Bool},
    +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>},
    +hs: {Tar.mt_stop(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th))) == True{} : Bool},
    +al: {Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th)))) == False{} : Bool},
    tqa: C23.TQA(C2.pw(d), True{}, ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th, f)) -> FOKd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th):
  FA(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th, Tar.m_steps(C2.pw(d), C25.TFF(ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th)), Tar.m_steps(C2.pw(d), C25.T0S(ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th)),
    CL28.LOCKZ(C2.pw(d), ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), U64.U64{0, 1}, U64.from_nat(M.nlen(ns)), Tar.path_out(Wo.typed(f)), hd, hno, hc, hf, C25.HNEP(f, hc, hd0, ho, hfl), C25.HUP(f, hd0, ho, hfl), {==}, tqa),
    C25.EA(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th, C25.MS3(ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th, hd, hno, hc, hf, hd0, ho, hfl, hr), C7T.HSV(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, True{}, k, f, th), hs)), {==}, al)

# the file run at depth d (d a variable: instantiated at depth() in FILE)
def FCASE(+d: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +z: Bool, +k: Nat, +f: String, +th: U32, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool}, +hno: {M.nodes_ok(ns, ns, 0n, wr) == True{} : Bool},
    +hc: {M.cname_ok(f) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), f)) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +ho: {Hd.utf8_ok(f) == True{} : Bool}, +hfl: {Tar.fits(65536n, f) == True{} : Bool},
    +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>},
    +hs: {Tar.mt_stop(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th))) == True{} : Bool},
    +al: {Tar.cr_died(Tar.mt_cr(Tar.m_run(d, C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))) == False{} : Bool},
    tqa: C23.TQA(C2.pw(d), z, ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th, f), tail: TAILd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, False{}, k, f, th)) -> FOKd(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th):
  match z:
    case True{}:
      FGZ(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, f, th, hd, hno, hc, hf, hd0, ho, hfl, hr, hs, al, tqa)
    case False{}:
      FCA(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, False{}, k, f, th, C25.FRUN(d, ns, wr, wc, us, gs, eu, eg, um, nw, roots, False{}, k, f, th, hd, hno, hc, hf, hd0, ho, hfl, hr, hs, tqa), hs, al, tail)

# What tar t lists of B
# --------------------
def ENX(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +z: Bool, +level: U32, +th: U32, +B: List<&2, U32>,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    xb: XB(w, roots, z, level, th, B), pen: PEN(xt), pls: PLS(xt))
    -> Sigma<&1, &1, XB(w, roots, z, level, th, B), _ => {Tar.run_list(B, z, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}>:
  match xb:
    case Inl{p}:
      match p:
        case (+eB, +eD):
          +en0 = pen(w, roots, z, level, th, ok, eD, SML(w, roots, sm))
          (Inl{(eB, eD)}, Equal.trans(List<&2, Fs.Xe>, Tar.run_list(B, z, "-", xt), Tar.run_list(Tar.run_create(w, roots, z, level, th), z, "-", xt), Wo.entries(w, roots), Equal.cong(List<&2, U32>, List<&2, Fs.Xe>, x => Tar.run_list(x, z, "-", xt), B, Tar.run_create(w, roots, z, level, th), eB), en0))
    case Inr{p}:
      match p:
        case (+ez, cen):
          match cen:
            case (+ms, c1):
              match c1:
                case (+Z, c2):
                  match c2:
                    case (+eB, c3):
                      match c3:
                        case (+erd, c4):
                          match c4:
                            case (+hms, c5):
                              match c5:
                                case (+T, c6):
                                  match c6:
                                    case (+hT, c7):
                                      match c7:
                                        case (+e, +hz):
                                          +ls = pls(ms, Z, hms, T, hT, e, hz)
                                          +a1 = Equal.cong(List<&2, U32>, List<&2, Fs.Xe>, x => Tar.run_list(x, z, "-", xt), B, CE2.plain(ms, Z), eB)
                                          +a2 = Equal.cong(Bool, List<&2, Fs.Xe>, y => Tar.run_list(CE2.plain(ms, Z), y, "-", xt), z, False{}, ez)
                                          +a3 = Equal.trans(List<&2, Fs.Xe>, Tar.run_list(CE2.plain(ms, Z), z, "-", xt), Tar.run_list(CE2.plain(ms, Z), False{}, "-", xt), M.entries(w, roots), a2, Equal.trans(List<&2, Fs.Xe>, Tar.run_list(CE2.plain(ms, Z), False{}, "-", xt), CE2.rdall(ms), M.entries(w, roots), ls, erd))
                                          (Inr{(ez, (ms, (Z, (eB, (erd, (hms, (T, (hT, (e, hz)))))))))}, Equal.trans(List<&2, Fs.Xe>, Tar.run_list(B, z, "-", xt), Tar.run_list(CE2.plain(ms, Z), z, "-", xt), M.entries(w, roots), a1, a3))

# F: from the file run's end to the goal
# -------------------------------------
def FFIN2(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +th: U32, +f: String, +B: List<&2, U32>,
    +ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool}, +fo: {Wo.arch_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +sm: {SM.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hdk: {M.data_ok(B) == True{} : Bool},
    pk: Sigma<&1, &1, XB(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, Wo.lvl(k), th, B), _ => {Tar.run_list(B, z, "-", xt) == Wo.entries(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Xe>}>, pxf: PXF(xt))
    -> {Wo.view(Tar.cli_extract(Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots), [], Wo.x_args(z, xv, f), xt), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}:
  match pk:
    case (xb, +en):
      +ex = pxf(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, Wo.lvl(k), th, xv, f, B, ok, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo), hd0, sm, xb, hdk)
      %Equal.sym(Fs.World, Tar.cli_extract(Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots), [], Wo.x_args(z, xv, f), xt), M.fs_apply(Tar.run_list(B, z, "-", xt), Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots)), ex) : {Wo.view(_, roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}
      %Equal.sym(List<&2, Fs.Xe>, Tar.run_list(B, z, "-", xt), Wo.entries(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots), en) : {Wo.view(M.fs_apply(_, Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots)), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}
      %C11.ENT(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B, ok) : {Wo.view(M.fs_apply(_, Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots)), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}
      %C11.EXP(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B, ok) : {Wo.view(M.fs_apply(M.entries(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots), Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots)), roots) == _ : List<&2, Fs.Ent>}
      F38.RT_ALL(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots, C12.RT(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B, ok, HCF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, hd0, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo)), HFF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, hd0, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo)), C13.MNEW(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), hdk))

def FFIN(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +th: U32, +f: String,
    +ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool}, +fo: {Wo.arch_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +sm: {SM.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    fk: FOKd(Tar.depth(), ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th), pen: PEN(xt), pls: PLS(xt), pxf: PXF(xt)) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}:
  match fk:
    case (+B, r1):
      match r1:
        case (+ew, r2):
          match r2:
            case (+eo, r3):
              match r3:
                case (+hdk, xb):
                  +ecc = C7T.CCF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, False{}, k, f, th)
                  +ew2 = Equal.trans(Fs.World, Tar.cli_world(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), Tar.cli_world(Tar.mt_cr(Tar.m_run(Tar.depth(), C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))), C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), Equal.cong(Tar.Cr, Fs.World, c => Tar.cli_world(c), Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th), Tar.mt_cr(Tar.m_run(Tar.depth(), C7T.T0(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, False{}, k, f, th))), ecc), ew)
                  +eo2 = Equal.trans(List<&2, U32>, Tar.cli_out(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), Tar.cli_out(Tar.mt_cr(Tar.m_run(Tar.depth(), C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))), [], Equal.cong(Tar.Cr, List<&2, U32>, c => Tar.cli_out(c), Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th), Tar.mt_cr(Tar.m_run(Tar.depth(), C7T.T0(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, False{}, k, f, th))), ecc), eo)
                  %Equal.sym(Fs.World, Tar.cli_world(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), ew2) : {Wo.view(Tar.cli_extract(Wo.clear(_, roots), Tar.cli_out(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}
                  %Equal.sym(List<&2, U32>, Tar.cli_out(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), [], eo2) : {Wo.view(Tar.cli_extract(Wo.clear(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, f, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), B), roots), _, Wo.x_args(z, xv, f), xt), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}
                  FFIN2(xt, z, k, xv, ns, wr, wc, us, gs, eu, eg, um, nw, roots, th, f, B, ok, fo, hd0, sm, hdk, ENX(xt, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, Wo.lvl(k), th, B, ok, sm, xb, pen, pls), pxf)

# F, the world's fields
def FILE(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +th: U32, +f: String,
    +ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool}, +fo: {Wo.arch_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(M.nlen(Fs.nodes(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw})), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th) == False{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool},
    pen: PEN(xt), pxf: PXF(xt), pls: PLS(xt), ptqa: PTQA(), ptail: PTAIL()) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Ent>}:
  +hs = C25.CLI0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th, alive)
  +e = C7T.CCF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, z, False{}, k, f, th)
  +al = Equal.trans(Bool, Tar.cr_died(Tar.mt_cr(Tar.m_run(Tar.depth(), C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th)))), Tar.cr_died(Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th)), False{}, Equal.cong(Tar.Cr, Bool, x => Tar.cr_died(x), Tar.mt_cr(Tar.m_run(Tar.depth(), C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th))), Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th), Equal.sym(Tar.Cr, Tar.cli_create(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Wo.c_args(z, False{}, k, f, roots), th), Tar.mt_cr(Tar.m_run(Tar.depth(), C25.Y0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th))), e)), alive)
  +hr = C4U.HR(roots, HU(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo))
  FFIN(xt, z, k, xv, ns, wr, wc, us, gs, eu, eg, um, nw, roots, th, f, ok, fo, hd0, sm,
    FCASE(Tar.depth(), ns, wr, wc, us, gs, eu, eg, um, nw, roots, z, k, f, th, HDC(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, ok), NOK(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, ok), HCF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, hd0, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo)), HFF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, hd0, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo)), hd0, HO(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo)), HFL(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, AIN(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, f, fo)), hr, hs, al,
    ptqa(C2.pw(Tar.depth()), z, ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th, f, ok, sm, hL, fo, hd0), ptail(Tar.depth(), ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, f, th, ok, sm, fo, hd0)),
    pen, pls, pxf)

def FILEW(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +th: U32, +f: String,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(M.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, f, roots), th) == False{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool},
    pen: PEN(xt), pxf: PXF(xt), pls: PLS(xt), ptqa: PTQA(), ptail: PTAIL()) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      FILE(xt, z, k, xv, ns, wr, wc, us, gs, eu, eg, um, nw, roots, th, f, ok, fo, sm, hL, alive, hd0, pen, pxf, pls, ptqa, ptail)

# "-": tar c's standard output on tar x's standard input
# ----------------------------------------------------
def DASH(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +th: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +hu: {Wo.u8_all(roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), th) == False{} : Bool},
    pen: PEN(xt), pxs: PXS(xt)) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), th)), Wo.x_args(z, xv, "-"), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  +hr = C4U.HR(roots, hu)
  +als = C3.DIED(w, roots, z, k, th, hr, alive)
  +ew = Equal.trans(Fs.World, Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), th)), Tar.mt_world(Tar.create_run(w, roots, z, Wo.lvl(k), th, True{})), w, C3.CWLD(w, roots, z, k, th, hr, alive), C5.HW(w, roots, z, Wo.lvl(k), th))
  +eo = C3.COUT(w, roots, z, k, th, hr, alive)
  +ex = pxs(w, roots, z, Wo.lvl(k), th, xv, ok, als, sm)
  +en = pen(w, roots, z, Wo.lvl(k), th, ok, als, SML(w, roots, sm))
  %Equal.sym(Fs.World, Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), th)), w, ew) : {Wo.view(Tar.cli_extract(Wo.clear(_, roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), th)), Wo.x_args(z, xv, "-"), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(List<&2, U32>, Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), th)), Tar.run_create(w, roots, z, Wo.lvl(k), th), eo) : {Wo.view(Tar.cli_extract(Wo.clear(w, roots), _, Wo.x_args(z, xv, "-"), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(Fs.World, Tar.cli_extract(Wo.clear(w, roots), Tar.run_create(w, roots, z, Wo.lvl(k), th), Wo.x_args(z, xv, "-"), xt), Tar.mt_world(Tar.m_run(Tar.xdepth_in(Tar.run_create(w, roots, z, Wo.lvl(k), th)), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, xv, "-"}}, Tar.mw_new(Tar.OqM{}, Wo.clear(w, roots), Tar.run_create(w, roots, z, Wo.lvl(k), th), xt)))), C3.XDASH(xt, z, xv, Wo.clear(w, roots), Tar.run_create(w, roots, z, Wo.lvl(k), th))) : {Wo.view(_, roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(Fs.World, Tar.mt_world(Tar.m_run(Tar.xdepth_in(Tar.run_create(w, roots, z, Wo.lvl(k), th)), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, xv, "-"}}, Tar.mw_new(Tar.OqM{}, Wo.clear(w, roots), Tar.run_create(w, roots, z, Wo.lvl(k), th), xt)))), M.fs_apply(Tar.run_list(Tar.run_create(w, roots, z, Wo.lvl(k), th), z, "-", xt), Wo.clear(w, roots)), ex) : {Wo.view(_, roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(List<&2, Fs.Xe>, Tar.run_list(Tar.run_create(w, roots, z, Wo.lvl(k), th), z, "-", xt), Wo.entries(w, roots), en) : {Wo.view(M.fs_apply(_, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  RL1.RTW(w, roots, F38.RT_ALL(w, roots, ok))

# f is "-"
def DASHF(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +th: U32, +f: String, +E: {"-" == f : String},
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +hu: {Wo.u8_all(roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, f, roots), th) == False{} : Bool},
    pen: PEN(xt), pxs: PXS(xt)) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  +a0 = Equal.trans(Bool, Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), th), Tar.cli_create_died(w, Wo.c_args(z, False{}, k, f, roots), th), False{}, Equal.cong(String, Bool, x => Tar.cli_create_died(w, Wo.c_args(z, False{}, k, x, roots), th), "-", f, E), alive)
  %E : {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, _, roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, _, roots), th)), Wo.x_args(z, xv, _), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  DASH(xt, z, k, xv, w, roots, th, ok, hu, sm, a0, pen, pxs)

# The split on String.eq(f, "-")
def TCS(+xt: U32, c: Bool, +z: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +th: U32, +f: String,
    +ec: {String.eq(f, "-") == c : Bool},
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(M.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, f, roots), th) == False{} : Bool},
    pen: PEN(xt), pxs: PXS(xt), pxf: PXF(xt), pls: PLS(xt), ptqa: PTQA(), ptail: PTAIL()) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  match c:
    case True{}:
      DASHF(xt, z, k, xv, w, roots, th, f, Equal.sym(String, f, "-", F1.seqs(f, "-", ec)), ok, HU(w, roots, f, fo), sm, alive, pen, pxs)
    case False{}:
      FILEW(xt, z, k, xv, w, roots, th, f, ok, fo, sm, hL, alive, ec, pen, pxf, pls, ptqa, ptail)

# tar c not verbose
def TC0(+xt: U32, +z: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +th: U32, +f: String,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(M.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, f, roots), th) == False{} : Bool},
    pen: PEN(xt), pxs: PXS(xt), pxf: PXF(xt), pls: PLS(xt), ptqa: PTQA(), ptail: PTAIL()) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  TCS(xt, String.eq(f, "-"), z, k, xv, w, roots, th, f, {==}, ok, fo, sm, hL, alive, pen, pxs, pxf, pls, ptqa, ptail)

# Laws.tar_cli, given the parameters
def TCLI(+xt: U32, +z: Bool, cv: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +th: U32, +f: String,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(M.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool},
    +alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), th) == False{} : Bool},
    pen: PEN(xt), pxs: PXS(xt), pxf: PXF(xt), pls: PLS(xt), ptqa: PTQA(), ptail: PTAIL()) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), th)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), th)), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  match cv:
    case False{}:
      TC0(xt, z, k, xv, w, roots, th, f, ok, fo, sm, hL, alive, pen, pxs, pxf, pls, ptqa, ptail)
    case True{}:
      +e = C7T.VC(w, roots, z, k, f, th, alive)
      +a0 = Equal.trans(Bool, Tar.cr_died(Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th)), Tar.cr_died(Tar.cli_create(w, Wo.c_args(z, True{}, k, f, roots), th)), False{}, Equal.cong(Tar.Cr, Bool, c => Tar.cr_died(c), Tar.cli_create(w, Wo.c_args(z, False{}, k, f, roots), th), Tar.cli_create(w, Wo.c_args(z, True{}, k, f, roots), th), e), alive)
      %e : {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(_), roots), Tar.cli_out(_), Wo.x_args(z, xv, f), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
      TC0(xt, z, k, xv, w, roots, th, f, ok, fo, sm, hL, a0, pen, pxs, pxf, pls, ptqa, ptail)

