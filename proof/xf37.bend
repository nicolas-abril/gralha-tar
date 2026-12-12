# bridge-xfile, layer 37: xf25 HYPSF (the plain archive FILE's member steps
# and their fuel) from tar_cli's own hypotheses (rl98 HYPSF_MK's twin), the
# per-kind FK' providers and the regular member's file step kept as typed
# parameters (XF36.PV, one copy per member: kp: KPFA()).
#   cs := RL95.csx(ms, U) (the stdin walk's per-member costs); the steps by
#   XF36.HYPXF at F0 = fr(C1), C1 = clear(W1(w, f, new_meta(w, 438),
#   plain(ms, z)), roots) (hu0/hg0: xf25 HUG.k at W1, hc: rl66 HCU, hS:
#   rl66 HSL, h8: ls22 H8P, allx: rl93 AXM); the fuel by RL97.CSUM
#   (xfd_go(rdall ms) < U from xsmall_b, HXF) and RL29.XLE:
#   lw(xinner o, o) <= lw(xinner(fsize P), o).
#   HYPSF_MKF(kp: KPFA()) : XF25.HYPSF().
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl64.bend as RL64
import ./rl66.bend as RL66
import ./rl79.bend as RL79
import ./rl93.bend as RL93
import ./rl95.bend as RL95
import ./rl96.bend as RL96
import ./rl97.bend as RL97
import ./ls22.bend as LS22
import ./cl11.bend as C11
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./xf24.bend as XF24
import ./xf25.bend as XF25
import ./xf36.bend as XF36
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# the providers for every member list
def KPFA() -> Type:
  @+ms: List<&2, CE1.Mm> -> XF36.KPF(ms)

# xfd_go(rdall ms) < U from xsmall_b (rl98 HX with xf25 XFDG)
def HXF(+w: Fs.World, +roots: List<&2, String>, +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat})
    -> {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool}:
  +a = XF25.XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)
  +b = Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)), True{},
    Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)),
      Equal.cong(List<&2, Fs.Xe>, Bool, x => Nat.is_lt(SM.xfd(x), U), CE2.rdall(ms), M.entries(w, roots), er),
      Equal.cong(Nat, Bool, x => Nat.is_lt(SM.xfd(M.entries(w, roots)), x), U, U64.up(32n, 1n), Equal.sym(Nat, U64.up(32n, 1n), U, eU))), a)
  Nt.lt.k(1n, SM.xfd_go(CE2.rdall(ms)), U, b)

# the fuel: rl97 CSUM at the first look's inner fuel xinner(fsize P) >= xinner(o)
def FUELF(+ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +hx: {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool})
    -> {Nat.is_lt(RL53.fs(RL95.csx(ms, U), 8n), RL29.lw(Tar.xinner(Tar.fsize(CE2.plain(ms, z))), o)) == True{} : Bool}:
  Nt.lt.le(RL29.lw(Tar.xinner(o), o), RL53.fs(RL95.csx(ms, U), 8n), RL29.lw(Tar.xinner(Tar.fsize(CE2.plain(ms, z))), o),
    RL97.CSUM(ms, z, hok, T, hT, o, ho, U, eU, hx),
    Nt.add.le.l(Tar.xinner(o), Tar.xinner(Tar.fsize(CE2.plain(ms, z))), Nat.mul(U64.to_nat(o), Tar.xinner(o)), RL29.XLE(o, Tar.fsize(CE2.plain(ms, z)))))

def HYPSF_MKF.h(+w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool}, +iF: Nat,
    +ms: List<&2, CE1.Mm>, +z: Nat, kp: XF36.KPF(ms), +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    hug: Sigma<&1, &1, {M.acct_id(Fs.users(M.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), "") == None{} : Maybe<&2, U32>},
      _ => {M.acct_id(Fs.groups(M.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), "") == None{} : Maybe<&2, U32>}>)
    -> XF24.HYPF(ms, RL95.csx(ms, U), z, U, RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), v, Wo.typed(f), CE2.plain(ms, z), iF, [], [], 1):
  match hug:
    case (+hu, +hg):
      XF36.HYPXF(ms, z, U, Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, RL96.UPC(32n, 1n), eU), eU,
        v, Wo.typed(f), CE2.plain(ms, z), iF, [], [], 1, RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), hu, hg,
        RL66.HCU(w, roots, f, fo, hd0), RL66.HSL(CE2.plain(ms, z), T, hT), LS22.H8P(ms, z, hok), kp, hok, RL93.AXM(w, roots, ok, ms, er))

def HYPSF_MKF.k(+w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool}, +iF: Nat,
    +ms: List<&2, CE1.Mm>, +z: Nat, kp: XF36.KPF(ms), +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, XF24.HYPF(ms, cs, z, U, RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), v, Wo.typed(f), CE2.plain(ms, z), iF, [], [], 1), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(Tar.fsize(CE2.plain(ms, z))), o)) == True{} : Bool}>>:
  (RL95.csx(ms, U),
   (HYPSF_MKF.h(w, roots, f, v, ok, fo, hd0, iF, ms, z, kp, hok, er, T, hT, U, eU,
      XF25.HUG.k(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots,
        RL64.RT_FS(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots, XF25.RTW(w, roots, f, ok, fo, hd0, CE2.plain(ms, z), XF25.DOKP(ms, z, hok))))),
    FUELF(ms, z, hok, T, hT, o, ho, U, eU, HXF(w, roots, sm, ms, er, U, eU))))

# xf25 HYPSF
def HYPSF_MKF(kp: KPFA()) -> XF25.HYPSF():
  w => roots => f => v => ok => sm => fo => hd0 => iF => ms => z => hok => er => T => hT => e => hz => U => eU => o => ho =>
    HYPSF_MKF.k(w, roots, f, v, ok, sm, fo, hd0, iF, ms, z, kp(ms), hok, er, T, hT, U, eU, o, ho)
