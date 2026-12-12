# bridge-cli 13: FTAIL's interface to bridge-entries (PZSX). At a tail
# pair (cl23 TlM) of tar c to a file F and tar c to the standard output
# (plain), the stdout run's fill point (cl22 TAt, in TlM's PRE: the start,
# or the stdout state before the step) pins the batch's pos; PZSX says the
# batch then holds the archive's members so far, packed, exactly up to pos
# (ce9 OSCN at that point), and the scan is done (all entries).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cl21.bend as C21
import ./cl23.bend as C23
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21

# the stdout run's settings, depth and fill limit (ce25 OSDK's)
def C0(+k: Nat, +th: U32) -> Tar.Cfg:
  Tar.m_cfg(False{}, Wo.lvl(k), th, True{})

def D0(+k: Nat, +th: U32) -> Nat:
  U32.to_nat(Tar.cfg_depth(C0(k, th)))

def L0(+k: Nat, +th: U32) -> U32:
  Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, C0(k, th)})

# what PZSX gives: the batch t holds acc packed, pos = |acc|; the output o
# then acc are the members ms' bytes; ms are all the entries
def PZR(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +t: Arr.D.BT, +pos: U32, +bx: Tar.Bx, +o: List<&2, U32>) -> Type:
  Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, U32>, acc =>
  Sigma<&1, &1, {Arr.AR.toArr(t) == Arr.AR.toArr(Pk.packr(D0(k, th), acc)) : Array<U32>}, _ =>
  Sigma<&1, &1, {U32.to_nat(pos) == Pk.lenn(acc) : Nat}, _ =>
  Sigma<&1, &1, {BL.bytes_ok(acc) == True{} : Bool}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(o, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>}, _ =>
  Sigma<&1, &1, {CE2.rdall(ms) == M.entries(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Xe>}, _ =>
  Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
  Sigma<&1, &1, U64.U64, T => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool}, _ =>
  Sigma<&1, &1, {Tar.bx_cfg(C21.pb(bx, False{})) == C0(k, th) : Tar.Cfg}, _ =>
  Sigma<&1, &1, {Tar.bx_limit(C21.pb(bx, False{})) == L0(k, th) : U32}, _ =>
  {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L0(k, th))) == True{} : Bool}>>>>>>>>>>>>

# PZSX (bridge-entries 13): the law's ok/sm, a tail pair's witnesses and
# its PRE at kk (cl23 PVK: the start at kk = 0, else the stdout run's state
# at kk - 1; G = False, inp = []) give PZR
def PZST() -> Type:
  @+kk: Nat -> @+ns: List<&2, Fs.Node> -> @+wr: Nat -> @+wc: Nat -> @+us: List<&2, Fs.Acct> -> @+gs: List<&2, Fs.Acct> -> @+eu: U32 -> @+eg: U32 -> @+um: U32 -> @+nw: U64.U64 ->
  @+roots: List<&2, String> -> @+k: Nat -> @+f: String -> @+th: U32 ->
  @+ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool} ->
  @+sm: {Sm.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @+fuel: Nat -> @+t: Arr.D.BT -> @+cap: U32 -> @+pos: U32 -> @+sc: Tar.Sc -> @+bx: Tar.Bx ->
  @+o: List<&2, U32> -> @+fds: List<&2, M.Fd> -> @+tr: List<&2, Ft.Ev> -> @+ms: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> ->
  @hp: C23.PRE(C23.PVK(kk, False{}, ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th), ns, wr, wc, us, gs, eu, eg, um, nw, fds, [], o, th, tr, ms, log, False{}, fuel, t, cap, pos, sc, bx) ->
  PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o)
