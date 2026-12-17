# Each new law implies the old one: the old statements (written out over
# the new definitions: file "-", 1 thread, and for tar_safe_any the empty
# world) from the new ones, taken as parameters. {==} closes each side
# condition, so the instances are the old statements by computation.
import Base
import ../bend2-libs/ustar/ustar.bend as Ustar
import ./core.bend as Tar
import ./fs.bend as Fs
import ./fst.bend as Ft
import ./fsm.bend as Fm
import ./world.bend as Wo
import ./small.bend as M
import ../bend2-libs/gzip-frame/SPEC.bend as G
import ../bend2-libs/deflate/SPEC.bend as Sp
import ../bend2-libs/proof-kit/packed.bend as Pk
import ../bend2-libs/u64/u64.bend as U64

# The old definitions, word for word but for their names
def old_run(+bytes: List<&2, U32>, gz: Bool, +w: Fs.World) -> Tar.Mt:
  Tar.m_run(Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{gz, False{}, "-"}}, Tar.mw_new(Tar.OqM{}, w, bytes, 1)))

def old_trace(+bytes: List<&2, U32>, gz: Bool, answers: List<&1, Tar.Ans>) -> List<&2, Ft.Ev>:
  Tar.mt_tr(Tar.m_run(Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{gz, False{}, "-"}}, Tar.mw_new(Tar.OqL{answers}, Tar.w_empty(), bytes, 1))))

def old_trace_w(+bytes: List<&2, U32>, gz: Bool, +w: Fs.World) -> List<&2, Ft.Ev>:
  Tar.mt_tr(Tar.m_run(Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{gz, False{}, "-"}}, Tar.mw_new(Tar.OqM{}, w, bytes, 1))))

def old_list(+bytes: List<&2, U32>, gz: Bool) -> List<&2, Fs.Xe>:
  Tar.mt_log(Tar.m_run(Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{gz, False{}, "-"}}, Tar.mw_new(Tar.OqY{0}, Tar.w_empty(), bytes, 1))))

def old_cli(+w: Fs.World, +stdin: List<&2, U32>, args: List<&2, String>) -> Fs.World:
  Tar.mt_world(Tar.m_run(Tar.xdepth_in(stdin), Tar.m_turn(Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(args)}), Tar.mw_new(Tar.OqM{}, w, stdin, 1))))

def tar_real_old(new: @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 -> @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} -> @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} -> @+sm: {M.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} -> @+xthreads: U32 -> @+f: String -> @+fo: {Wo.in_ok(w, roots, f) == True{} : Bool} -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xthreads, Wo.clear(Tar.arch_put(w, Wo.typed(f), Tar.run_create(w, roots, gz, level, threads)), roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>},
    +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool}, +sm: {M.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}) -> {Wo.view(Tar.mt_world(old_run(Tar.run_create(w, roots, gz, level, threads), gz, Wo.clear(w, roots))), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  new(w, roots, gz, level, threads, ok, alive, sm, 1, "-", {==})

def tar_entries_old(new: @+w: Fs.World -> @+roots: List<&2, String> -> @+gz: Bool -> @+level: U32 -> @+threads: U32 -> @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} -> @+alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool} -> @+sm: {M.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} -> @+xthreads: U32 -> @+f: String -> @+fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool} -> {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xthreads) == Wo.entries(w, roots) : List<&2, Fs.Xe>},
    +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool}, +sm: {M.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}) -> {old_list(Tar.run_create(w, roots, gz, level, threads), gz) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  new(w, roots, gz, level, threads, ok, alive, sm, 1, "-", {==})

def tar_total_old(new: @+bytes: List<&2, U32> -> @+gz: Bool -> @+file: String -> @+threads: U32 -> @+w: Fs.World -> {Tar.extract_done(bytes, gz, file, threads, w) == True{} : Bool},
    +bytes: List<&2, U32>, +gz: Bool, +w: Fs.World) -> {Tar.mt_stop(old_run(bytes, gz, w)) == True{} : Bool}:
  new(bytes, gz, "-", 1, w)

def tar_safe_old(new: @+bytes: List<&2, U32> -> @+gz: Bool -> @+file: String -> @+threads: U32 -> @+w: Fs.World -> {Wo.all_inside(Tar.extract_muts(bytes, gz, file, threads, w)) == True{} : Bool},
    +bytes: List<&2, U32>, +gz: Bool, +w: Fs.World) -> {Wo.all_inside(Ft.extract_muts(old_trace_w(bytes, gz, w), w)) == True{} : Bool}:
  new(bytes, gz, "-", 1, w)

def tar_safe_any_old(new: @+bytes: List<&2, U32> -> @+gz: Bool -> @+file: String -> @+threads: U32 -> @+w: Fs.World -> @answers: List<&1, Tar.Ans> -> {Wo.trace_ok(Tar.x_trace(bytes, gz, file, threads, w, answers)) == True{} : Bool},
    +bytes: List<&2, U32>, +gz: Bool, answers: List<&1, Tar.Ans>) -> {Wo.trace_ok(old_trace(bytes, gz, answers)) == True{} : Bool}:
  new(bytes, gz, "-", 1, Tar.w_empty(), answers)

def tar_unprivileged_old(new: @+bytes: List<&2, U32> -> @+gz: Bool -> @+file: String -> @+threads: U32 -> @+w: Fs.World -> @+nr: {U32.is_eq(Fs.euid(w), 0) == False{} : Bool} -> {Wo.unpriv(Tar.x_trace_w(bytes, gz, file, threads, w)) == True{} : Bool},
    +bytes: List<&2, U32>, +gz: Bool, +w: Fs.World, +nr: {U32.is_eq(Fs.euid(w), 0) == False{} : Bool}) -> {Wo.unpriv(old_trace_w(bytes, gz, w)) == True{} : Bool}:
  new(bytes, gz, "-", 1, w, nr)

def tar_gz_bad_old(new: @+bytes: List<&2, U32> -> @+gz: Bool -> @+out: List<&2, U32> -> @+v: G.Damaged<bytes, out> -> @+isb: {Sp.is_bytes(bytes) == True{} : Bool} -> @+hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool} -> @+ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool} -> @+gin: {Wo.gz_in(bytes, gz) == True{} : Bool} -> @+file: String -> @+threads: U32 -> @+w: Fs.World -> @+has: {Tar.arch_has(bytes, file, w) == True{} : Bool} -> {Tar.extract_died(bytes, gz, file, threads, w) == True{} : Bool},
    +bytes: List<&2, U32>, +gz: Bool, +out: List<&2, U32>, +v: G.Damaged<bytes, out>, +isb: {Sp.is_bytes(bytes) == True{} : Bool}, +hz: {Nat.is_lt(Pk.lenn(bytes), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}, +gin: {Wo.gz_in(bytes, gz) == True{} : Bool}, +w: Fs.World) -> {Tar.mt_dead(old_run(bytes, gz, w)) == True{} : Bool}:
  new(bytes, gz, out, v, isb, hz, ho, gin, "-", 1, w, {==})

def tar_cli_old(new: @+z: Bool -> @+cv: Bool -> @+k: Nat -> @+xv: Bool -> @+w: Fs.World -> @+roots: List<&2, String> -> @+threads: U32 -> @+f: String -> @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} -> @+fo: {Wo.arch_ok(w, roots, f) == True{} : Bool} -> @+sm: {M.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} -> @+hL: {Nat.is_lt(Fm.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool} -> @+alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool} -> @+xthreads: U32 -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f), xthreads), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>},
    +z: Bool, +cv: Bool, +k: Nat, +xv: Bool, +w: Fs.World, +roots: List<&2, String>, +threads: U32, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}, +sm: {M.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, +hL: {Nat.is_lt(Fm.nlen(Fs.nodes(w)), U64.up(64n, 1n)) == True{} : Bool}, +alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, f, roots), threads) == False{} : Bool}) -> {Wo.view(old_cli(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, f, roots), threads)), Wo.x_args(z, xv, f)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  new(z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive, 1)
