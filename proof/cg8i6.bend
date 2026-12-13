# tar_entries, create half, gzip (bridge-gzo 29), step 8i6: the TYPE of the
# emission leaves of LEAF_MK (G8I7.LEAF_MK(em: EMA()) : G8I4.LFA()), fixed
# for bridge-gzo 30 (who proves a closed em : EMA()). Types only.
#   ema(k, a)  the emission (scan point, answer) pairs: KStat/KFstat with
#              AStat, KReadD with ANames, KLink/KUser/KGroup with AStr,
#              KOpenF/KOpenD with AKv (cg5's keb / kelb sites and the
#              RBOF / RBOD opens); every other (k, a) is LEAF_MK's own.
#   EMT        G8I4.LFT at a scan state SScan{k, sc, fuel, ob, bx} with
#              ema(k, a) (vs0b / stk / zss hold there by computation, so
#              they are dropped): J and O at the image, the image move's
#              frame fg, the pre-state frame (fsi, ah) -> LXFP at the real step.
#   EMA()      EMT at the closed config, with G8I4.LFA's binders (ZSTPT's
#              25 hypotheses, L, T0, w0, B, hBL), so KE7 / KEL12 / KEB /
#              KELB can be instantiated at C0.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg8b.bend as CG8B
import ./cg5c.bend as CG5C
import ./ce9.bend as CE9
import ./ce19.bend as CE19
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cg8g0.bend as G0

# The emission (scan point, answer) pairs
def ema(k: Tar.Sk, a: Tar.Ans) -> Bool:
  match k:
    case Tar.KStat{d, name, path}:
      match a:
        case Tar.AStat{k2, v, ws}:
          True{}
        case _:
          False{}
    case Tar.KOpenF{path}:
      match a:
        case Tar.AKv{k2, v}:
          True{}
        case _:
          False{}
    case Tar.KFstat{fd, path}:
      match a:
        case Tar.AStat{k2, v, ws}:
          True{}
        case _:
          False{}
    case Tar.KOpenD{st, path}:
      match a:
        case Tar.AKv{k2, v}:
          True{}
        case _:
          False{}
    case Tar.KReadD{st, fd, path}:
      match a:
        case Tar.ANames{err, names}:
          True{}
        case _:
          False{}
    case Tar.KLink{st, path}:
      match a:
        case Tar.AStr{err, s}:
          True{}
        case _:
          False{}
    case Tar.KUser{pm}:
      match a:
        case Tar.AStr{err, s}:
          True{}
        case _:
          False{}
    case Tar.KGroup{pm, uname}:
      match a:
        case Tar.AStr{err, s}:
          True{}
        case _:
          False{}
    case _:
      False{}

# The emission leaf (G8I4.LFT at SScan{k, sc, fuel, ob, bx} with ema(k, a))
def EMT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +B40: Nat, +B64: Nat) -> Type:
  @k: Tar.Sk -> @a: Tar.Ans -> @sc: Tar.Sc -> @fuel: Nat -> @ob: Words.Sink -> @bx: Tar.Bx ->
  @ps: M.Ps -> @inp: List<&2, U32> -> @out: List<&2, U32> -> @vo: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @ms: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> ->
  @hem: {ema(k, a) == True{} : Bool} -> @hgz: {Tar.cfg_gz(Tar.bx_cfg(bx)) == True{} : Bool} ->
  @jv: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), a, Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log}) ->
  @o: CE9.O(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), a, Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log}) ->
  @fg: CG3F.FG(Tar.step(CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), a), U32.to_nat(Tar.cfg_depth(C)), T0, w0, L, B, U) ->
  @fsi: CG8B.FSI(CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), U32.to_nat(Tar.cfg_depth(C)), T0, w0, L, B, U) -> @ah: CG3F.AH(Tar.SScan{k, sc, fuel, ob, bx}, a, U32.to_nat(Tar.cfg_depth(C)), T0, w0, L) ->
  G0.LXFP(Tar.m_turn(Tar.step(Tar.SScan{k, sc, fuel, ob, bx}, a), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U)

# EMT at the closed config, with G8I4.LFA's binders
def EMA() -> Type:
  @w: Fs.World ->
  @roots0: List<&2, String> ->
  @level: U32 ->
  @threads: U32 ->
  @U: Nat ->
  @B40: Nat ->
  @B64: Nat ->
  @eU: {U64.up(32n, 1n) == U : Nat} ->
  @eB: {U64.up(64n, 1n) == B64 : Nat} ->
  @e40: {U64.up(40n, 1n) == B40 : Nat} ->
  @hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool} ->
  @hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool} ->
  @hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool} ->
  @hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool} ->
  @hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool} ->
  @hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool} ->
  @hkb: {C7.kbr(roots0, w, B40) == True{} : Bool} ->
  @Cn: Nat ->
  @eCn: {U64.to_nat(Tar.arch_cap()) == Cn : Nat} ->
  @hok: {Wo.create_ok(w, roots0) == True{} : Bool} ->
  @N: Nat ->
  @eN: {1n+Lk.Bd(14n) == N : Nat} ->
  @hr: {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool} ->
  @hids: {M.ids_ok(w) == True{} : Bool} ->
  @hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool} ->
  @h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 32n) == True{} : Bool} ->
  @hcap: {Tar.cfg_cap(CE19.C0(level, threads)) == U32.shln(1, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) : U32} ->
  @hBL0: {Nat.is_lt(Nat.add(16n, U32.to_nat(CE19.L0(level, threads))), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool} ->
  @hBL1: {Nat.is_lt(Nat.add(16n, U32.to_nat(CG5C.L1(level, threads))), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool} ->
  @hl: {Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat(CG5C.L1(level, threads))) == True{} : Bool} ->
  @hD: {Nat.is_lt(12n, U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))) == True{} : Bool} ->
  @h30: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))), 30n) == True{} : Bool} ->
  @L: U32 -> @T0: Arr.D.BT -> @w0: Nat -> @B: Tar.Bx -> @hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool} ->
  EMT(w, roots0, CE19.C0(level, threads), L, T0, w0, B, U, B40, B64)
