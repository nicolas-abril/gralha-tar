# bridge-real, layer 153 (bridge-real 31): tar x -[v]f - at ANY verbose flag v:
# RL65.XRUNV(xt, w, roots, v) from tar_real's hypotheses, with the regular member's
# and the hard link's steps at v as typed parameters (RL152.K48(v) / K49(v)).
#   ESZ(v, ..): rl59 ESZ at v (the end's zeros 1024 + e).
#   HYPSF(xt, w, roots, v): rl83 HYPSF at v (RL140.HYPF at F0 = fr(clear(w, roots))).
#   HYPSF_MK(xt, w, roots, v, ok, sm, kp: KPA(v)) : HYPSF(xt, w, roots, v): RL152.HYPX
#     at cs = RL95.csx(ms, U) (the stdin cost, every v), fuel RL97.CSUM.
#   XRUN_MK.k: rl83 XRUN_MKF.k at v (RL140.RUNF, the end RL145.ESFP).
#   LKE / RTC: rl140's look IS RL65.LOOKV; RL140.RT gives RL65.RTV.
#   XRUNV_MK(xt, w, roots, v, ok, sm, kp) : RL65.XRUNV(xt, w, roots, v).
#   XRV_MK(xt, kpv: for every v, KPA(v)) : RL65.XRV(xt).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl59.bend as RL59
import ./rl62.bend as RL62
import ./rl64.bend as RL64
import ./rl65.bend as RL65
import ./rl79.bend as RL79
import ./rl93.bend as RL93
import ./rl94.bend as RL94
import ./rl95.bend as RL95
import ./rl96.bend as RL96
import ./rl97.bend as RL97
import ./rl140.bend as RL140
import ./rl145.bend as RL145
import ./rl152.bend as RL152
import ./ls22.bend as LS22
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# the regular member's and the hard link's steps at v, one copy per member
def KPA(+v: Bool) -> Type:
  @+ms: List<&2, CE1.Mm> -> RL152.KP(ms, v)

def ESZ(+v: Bool, +z: Nat, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat}, +U: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    es: RL140.ES(Nat.add(512n, Nat.add(512n, e)), U, v, inp, out, th)) -> RL140.ES(z, U, v, inp, out, th):
  +e1 : {Nat.add(U32.to_nat(1024), e) == Nat.add(Nat.add(512n, 512n), e) : Nat} = {==}
  +e2 = Equal.trans(Nat, z, Nat.add(U32.to_nat(1024), e), Nat.add(512n, Nat.add(512n, e)), hz,
    Equal.trans(Nat, Nat.add(U32.to_nat(1024), e), Nat.add(Nat.add(512n, 512n), e), Nat.add(512n, Nat.add(512n, e)), e1, Arr.C4.Nat.add_assoc(512n, 512n, e)))
  %Equal.sym(Nat, z, Nat.add(512n, Nat.add(512n, e)), e2) : RL140.ES(_, U, v, inp, out, th)
  es

def F0W(+w: Fs.World, +roots: List<&2, String>) -> RL79.Fr:
  RL79.fr(M.clear(w, roots))

def HYPSF(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> RL64.CENF(w, roots, ms, z,
    @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
    Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL140.HYPF(ms, cs, z, U, F0W(w, roots), v, CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)

# xfd_go(rdall ms) < U from xsmall_b (rl98 HX)
def HX(+w: Fs.World, +roots: List<&2, String>, +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat})
    -> {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool}:
  +a = RL59.XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)
  +b = Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)), True{},
    Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)),
      Equal.cong(List<&2, Fs.Xe>, Bool, x => Nat.is_lt(SM.xfd(x), U), CE2.rdall(ms), M.entries(w, roots), er),
      Equal.cong(Nat, Bool, x => Nat.is_lt(SM.xfd(M.entries(w, roots)), x), U, U64.up(32n, 1n), Equal.sym(Nat, U64.up(32n, 1n), U, eU))), a)
  Nt.lt.k(1n, SM.xfd_go(CE2.rdall(ms)), U, b)

def HYPSF_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, kp: RL152.KP(ms, v), +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL140.HYPF(ms, cs, z, U, F0W(w, roots), v, CE2.plain(ms, z), [], xt), H =>
         {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>:
  +B = CE2.plain(ms, z)
  +eU4 = Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, RL96.UPC(32n, 1n), eU)
  (RL95.csx(ms, U),
   (RL152.HYPX(ms, z, U, eU4, eU, v, B, [], xt, F0W(w, roots), RL94.HU0(w, roots, ok), RL94.HG0(w, roots, ok), RL64.HI(B, T, hT), LS22.H8P(ms, z, hok), kp,
      hok, RL93.AXM(w, roots, ok, ms, er)),
    RL97.CSUM(ms, z, hok, T, hT, o, ho, U, eU, HX(w, roots, sm, ms, er, U, eU))))

def HYPSF_MK(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, kp: KPA(v)) -> HYPSF(xt, w, roots, v):
  ms => z => hok => er => T => hT => e => hz => U => eU => o => ho =>
    HYPSF_MK.k(xt, w, roots, v, ok, sm, ms, z, kp(ms), hok, er, T, hT, U, eU, o, ho)

def XRUN_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat},
    +o: U64.U64, +z0: U32, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool},
    i: RL53.INV(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), CE2.plain(ms, z), CE2.plain(ms, z), RL62.X0(M.clear(w, roots))),
    r: Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, RL140.HYPF(ms, cs, z, U, F0W(w, roots), v, CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)
    -> RL140.RT(ms, RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), RL62.X0(M.clear(w, roots)), v, CE2.plain(ms, z), [], xt):
  match r:
    case (+cs, r1):
      match r1:
        case (H, +hf0):
          +B = CE2.plain(ms, z)
          +C = M.clear(w, roots)
          RL140.RUNF(ms, cs, z, U, F0W(w, roots), v, B, [], xt, RL62.Q0(B, C, o, z0), RL62.X0(C), H,
            ESZ(v, z, e, hz, U, B, [], xt, RL145.ESFP(v, Nat.add(512n, e), U, eU, B, [], xt, RL64.HI(B, T, hT), LS22.H8P(ms, z, hok))),
            i, RL59.TA0(w, roots, ok, ms, er), RL59.FB0(w, roots, ms, z, o, z0, U, er, hx), RL59.HF0(ms, z, C, o, z0, cs, hf0), {==})

# rl140's look is RL65.LOOKV
def LKE(q: RL53.Lx, +v: Bool, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> {RL140.look(q, v, inp, out, th) == RL65.LOOKV(q, v, inp, out, th) : Tar.Mt}:
  match q:
    case RL53.Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      {==}

def RTC(+ms: List<&2, CE1.Mm>, +q: RL53.Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +v: Bool, r: RL140.RT(ms, q, X, v, inp, out, th))
    -> RL65.RTV(ms, q, X, inp, out, th, v):
  match r:
    case (+C, r1):
      match r1:
        case (+w, +s):
          +ew = Equal.trans(Fs.World, Tar.mt_world(Tar.m_steps(C, RL65.LOOKV(q, v, inp, out, th))), Tar.mt_world(Tar.m_steps(C, RL140.look(q, v, inp, out, th))), RL53.xw(CE2.rdall(ms), X),
            Equal.cong(Tar.Mt, Fs.World, y => Tar.mt_world(Tar.m_steps(C, y)), RL65.LOOKV(q, v, inp, out, th), RL140.look(q, v, inp, out, th), Equal.sym(Tar.Mt, RL140.look(q, v, inp, out, th), RL65.LOOKV(q, v, inp, out, th), LKE(q, v, inp, out, th))), w)
          +es = Equal.trans(Bool, Tar.mt_stop(Tar.m_steps(C, RL65.LOOKV(q, v, inp, out, th))), Tar.mt_stop(Tar.m_steps(C, RL140.look(q, v, inp, out, th))), True{},
            Equal.cong(Tar.Mt, Bool, y => Tar.mt_stop(Tar.m_steps(C, y)), RL65.LOOKV(q, v, inp, out, th), RL140.look(q, v, inp, out, th), Equal.sym(Tar.Mt, RL140.look(q, v, inp, out, th), RL65.LOOKV(q, v, inp, out, th), LKE(q, v, inp, out, th))), s)
          (C, (ew, es))

# rl65 XRUNV at v
def XRUNV_MK(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +ok: {M.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool}, kp: KPA(v)) -> RL65.XRUNV(xt, w, roots, v):
  ms => z => hok => er => T => hT => e => hz => o => ho => z0 => ez => i =>
    RTC(ms, RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), RL62.X0(M.clear(w, roots)), CE2.plain(ms, z), [], xt, v,
      XRUN_MK.k(xt, w, roots, v, ok, ms, z, hok, er, T, hT, e, hz, o, z0, U64.up(32n, 1n), {==},
        RL59.XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm), i,
        HYPSF_MK(xt, w, roots, v, ok, sm, kp)(ms, z, hok, er, T, hT, e, hz, U64.up(32n, 1n), {==}, o, ho)))

# rl65 XRV: every world, roots and v
def XRV_MK(+xt: U32, kpv: @+v: Bool -> KPA(v)) -> RL65.XRV(xt):
  w => roots => v => ok => sm => XRUNV_MK(xt, w, roots, v, ok, sm, kpv(v))
