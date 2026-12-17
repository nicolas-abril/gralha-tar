# bridge-real, layer 59: rl64's XRUN from rl53 RUN at rl62's first look
# Q0, with the member steps (rl53 HYP and its fuel) one typed parameter.
#   HYPS(xt, w, roots): for every member list rl64 CENF names, U = 2^32 (a
#     variable) and o = u64_max: costs cs, rl53 HYP(ms, cs, z, U, plain,
#     [], xt) and fs(cs, 8) < lw(xinner(o), o).
#   XRUN_MK(xt, w, roots, ok: rt_ok, sm: xsmall_b(.., 2^32, 2^40, 2^64), hy)
#     : RL64.XRUN(xt, w, roots). RUN's parts: es := rl61 ESFP (z = 512 +
#     (512 + e)), ta := fsm40 TAME_RT (rdall ms == entries), fb := sm's
#     xfd(entries) < 2^32 (rl62 QFL0 = 1, DRES0 = 0 by conversion), hf :=
#     hy's (qfc(Q0) = 0, qlw(Q0) = lw(xinner o, o) by conversion), hI
#     from CENF's T (rl64 HI), h8 from msok (ls22 H8P).
#   (rl64 XRUN itself carries neither rt_ok nor xsmall_b; RUN needs both
#   (tameness, the descriptor budget), so XRUN is built per (w, roots)
#   from the law's ok and sm.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl61.bend as RL61
import ./rl62.bend as RL62
import ./rl64.bend as RL64
import ./ls22.bend as LS22
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./fsm39.bend as F39
import ./fsm40.bend as F40
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# the member steps for every member list, with their fuel
def HYPS(+xt: U32, +w: Fs.World, +roots: List<&2, String>) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> RL64.CENF(w, roots, ms, z,
    @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
    Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL53.HYP(ms, cs, z, U, CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)

# xsmall_b's descriptor bound, the bounds variables
def XFDG(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat, +h: {SM.xsmall_b(w, roots, B32, B40, B64) == True{} : Bool})
    -> {Nat.is_lt(SM.xfd(M.entries(w, roots)), B32) == True{} : Bool}:
  Arr.BP.and.r(SM.small_b(w, roots, B32, B40, B64), Nat.is_lt(SM.xfd(M.entries(w, roots)), B32), h)

# the end at z = 1024 + e
def ESZ(+z: Nat, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat}, +U: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    es: RL53.ES(Nat.add(512n, Nat.add(512n, e)), U, inp, out, th)) -> RL53.ES(z, U, inp, out, th):
  +e1 : {Nat.add(U32.to_nat(1024), e) == Nat.add(Nat.add(512n, 512n), e) : Nat} = {==}
  +e2 = Equal.trans(Nat, z, Nat.add(U32.to_nat(1024), e), Nat.add(512n, Nat.add(512n, e)), hz,
    Equal.trans(Nat, Nat.add(U32.to_nat(1024), e), Nat.add(Nat.add(512n, 512n), e), Nat.add(512n, Nat.add(512n, e)), e1, Arr.C4.Nat.add_assoc(512n, 512n, e)))
  %Equal.sym(Nat, z, Nat.add(512n, Nat.add(512n, e)), e2) : RL53.ES(_, U, inp, out, th)
  es

# tameness at the start
def TA0(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}, +ms: List<&2, CE1.Mm>,
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>})
    -> {F39.tame_all(CE2.rdall(ms), RL62.X0(M.clear(w, roots))) == True{} : Bool}:
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er) : {F39.tame_all(_, RL62.X0(M.clear(w, roots))) == True{} : Bool}
  F40.TAME_RT(w, roots, ok)

# the descriptor budget at the start
def FB0(+w: Fs.World, +roots: List<&2, String>, +ms: List<&2, CE1.Mm>, +z: Nat, +o: U64.U64, +z0: U32, +U: Nat,
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RL53.qfl(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0)), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(M.clear(w, roots))))), U) == True{} : Bool}:
  +ea = Equal.cong(Nat, Nat, y => 1n+y, SM.xfd_go(M.entries(w, roots)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
    Equal.trans(Nat, SM.xfd_go(M.entries(w, roots)), SM.xfd_go(CE2.rdall(ms)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
      Equal.cong(List<&2, Fs.Xe>, Nat, l => SM.xfd_go(l), M.entries(w, roots), CE2.rdall(ms), Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er)),
      Equal.sym(Nat, Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n), SM.xfd_go(CE2.rdall(ms)), Arr.C4.Nat.add_zero(SM.xfd_go(CE2.rdall(ms))))))
  RL53.RWLT(1n+SM.xfd_go(M.entries(w, roots)), Nat.add(RL53.qfl(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0)), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(M.clear(w, roots))))), U, U,
    ea, {==}, hx)

# the fuel at the start
def HF0(+ms: List<&2, CE1.Mm>, +z: Nat, +C: Fs.World, +o: U64.U64, +z0: U32, +cs: List<&2, Nat>,
    +h: {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RL53.fs(cs, 8n), RL53.qfc(RL62.Q0(CE2.plain(ms, z), C, o, z0))), RL53.qlw(RL62.Q0(CE2.plain(ms, z), C, o, z0))) == True{} : Bool}:
  RL53.RWLT(RL53.fs(cs, 8n), Nat.add(RL53.fs(cs, 8n), RL53.qfc(RL62.Q0(CE2.plain(ms, z), C, o, z0))), RL29.lw(Tar.xinner(o), o), RL53.qlw(RL62.Q0(CE2.plain(ms, z), C, o, z0)),
    Equal.sym(Nat, Nat.add(RL53.fs(cs, 8n), 0n), RL53.fs(cs, 8n), Arr.C4.Nat.add_zero(RL53.fs(cs, 8n))), {==}, h)

def XRUN_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat},
    +o: U64.U64, +z0: U32, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool},
    i: RL53.INV(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), CE2.plain(ms, z), CE2.plain(ms, z), RL62.X0(M.clear(w, roots))),
    r: Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL53.HYP(ms, cs, z, U, CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)
    -> RL53.RT(ms, RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), RL62.X0(M.clear(w, roots)), CE2.plain(ms, z), [], xt):
  match r:
    case (+cs, r1):
      match r1:
        case (H, +hf0):
          +B = CE2.plain(ms, z)
          +C = M.clear(w, roots)
          RL53.RUN(ms, cs, z, U, B, [], xt, RL62.Q0(B, C, o, z0), RL62.X0(C), H,
            ESZ(z, e, hz, U, B, [], xt, RL61.ESFP(Nat.add(512n, e), U, eU, B, [], xt, RL64.HI(B, T, hT), LS22.H8P(ms, z, hok))),
            i, TA0(w, roots, ok, ms, er), FB0(w, roots, ms, z, o, z0, U, er, hx), HF0(ms, z, C, o, z0, cs, hf0))

# rl64 XRUN for the law's world and roots
def XRUN_MK(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    hy: HYPS(xt, w, roots)) -> RL64.XRUN(xt, w, roots):
  ms => z => hok => er => T => hT => e => hz => o => ho => z0 => ez => i =>
    XRUN_MK.k(xt, w, roots, ok, ms, z, hok, er, T, hT, e, hz, o, z0, U64.up(32n, 1n), {==},
      XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm), i,
      hy(ms, z, hok, er, T, hT, e, hz, U64.up(32n, 1n), {==}, o, ho))
