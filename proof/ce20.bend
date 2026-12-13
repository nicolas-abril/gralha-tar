# tar_entries, create half: CE_PLAIN from O at tar c's end. The world and
# configuration facts are taken apart (ce19 WORLD, CFG) and handed to the
# end's O (ce17 OFIN once KE / KEL exist: here a hypothesis of that exact
# type, OF); CE_PLAIN0 (ce18) gives the archive's shape.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./fsm1.bend as F1
import ./cr7.bend as C7
import ./ce9.bend as CE9
import ./ce18.bend as CE18
import ./ce19.bend as CE19

# ce17 OFIN's type, its parameters past (w, roots0, level, threads)
def OF(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32) -> Type:
  @hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool} ->
  @h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool} ->
  @hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(CE19.L0(level, threads))), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool} ->
  @hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) : U32} ->
  @U: Nat -> @B40: Nat -> @B64: Nat ->
  @eU: {U64.up(32n, 1n) == U : Nat} -> @eB: {U64.up(64n, 1n) == B64 : Nat} -> @e40: {U64.up(40n, 1n) == B40 : Nat} ->
  @hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool} ->
  @hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool} ->
  @hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool} ->
  @hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool} ->
  @hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool} ->
  @hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool} ->
  @hk: {C7.kbr(roots0, w, B40) == True{} : Bool} ->
  @N: Nat -> @eN: {1n+Lk.Bd(14n) == N : Nat} ->
  @hr: {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool} ->
  @hids: {M.ids_ok(w) == True{} : Bool} ->
  CE9.OM(w, roots0, CE19.C0(level, threads), U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), CE19.L0(level, threads),
    Tar.create_run(w, roots0, False{}, level, threads, True{}))

# rt_ok's ids_ok and roots_ok
def HIDS(+w: Fs.World, +roots0: List<&2, String>, +ok: {Wo.rt_ok(w, roots0) == True{} : Bool}) -> {M.ids_ok(w) == True{} : Bool}:
  +nc = M.nget(Fs.nodes(w), Fs.cwd(w))
  F1.andr(M.fs_ok(w), M.ids_ok(w), F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots0, M.kids_of(nc)), ok))

def HR(+w: Fs.World, +roots0: List<&2, String>, +ok: {Wo.rt_ok(w, roots0) == True{} : Bool})
    -> {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool}:
  +nc = M.nget(Fs.nodes(w), Fs.cwd(w))
  F1.andr(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots0, M.kids_of(nc)), ok)

def CE_PLAINU(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +eU: {U64.up(32n, 1n) == U : Nat}, +eB: {U64.up(64n, 1n) == B64 : Nat}, +e40: {U64.up(40n, 1n) == B40 : Nat},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat},
    +ok: {Wo.rt_ok(w, roots0) == True{} : Bool}, +alive: {Tar.create_died(w, roots0, False{}, level, threads) == False{} : Bool},
    +sm: {Sm.small_b(w, roots0, U, B40, B64) == True{} : Bool}, of: OF(w, roots0, level, threads))
    -> CE18.CEN(w, roots0, Tar.run_create(w, roots0, False{}, level, threads)):
  +C = CE19.C0(level, threads)
  +D = U32.to_nat(Tar.cfg_depth(C))
  +L = CE19.L0(level, threads)
  CE19.CFG(level, threads, CE18.CEN(w, roots0, Tar.run_create(w, roots0, False{}, level, threads)), hd => h2 => hBL => hcap =>
    CE19.WORLD(w, roots0, U, B40, B64, ok, sm, CE18.CEN(w, roots0, Tar.run_create(w, roots0, False{}, level, threads)),
      hsm => hnl => hnlen => hsz => hno => hcd => hk =>
        CE18.CE_PLAIN0(w, roots0, level, threads, C, D, L,
          of(hd, h2, hBL, hcap, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hk, N, eN, HR(w, roots0, ok), HIDS(w, roots0, ok)), alive)))

# at the law's bounds (small_b at the closed 2^k: never converted)
def CE_PLAINF(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots0) == True{} : Bool}, +alive: {Tar.create_died(w, roots0, False{}, level, threads) == False{} : Bool},
    +sm: {Sm.small_b(w, roots0, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, of: OF(w, roots0, level, threads))
    -> CE18.CEN(w, roots0, Tar.run_create(w, roots0, False{}, level, threads)):
  CE_PLAINU(w, roots0, level, threads, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), {==}, {==}, {==}, 1n+Lk.Bd(14n), {==}, ok, alive, sm, of)
