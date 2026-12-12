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
#   HYPSF_MKF(kp: KPFA()) : XF42.HYPSF() (= XF25.HYPSF(), an alias). xf25
#   and rl66 are NOT imported (their closure adds the gzip walk, ~100 s): the
#   few helpers used are local verbatim copies below.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl53.bend as RL53
import ./rl64.bend as RL64
import ./rl79.bend as RL79
import ./rl93.bend as RL93
import ./rl95.bend as RL95
import ./rl96.bend as RL96
import ./rl97.bend as RL97
import ./ls22.bend as LS22
import ./db1.bend as DB1
import ./cl4u.bend as C4U
import ./cl11.bend as C11
import ./cl12.bend as C12
import ./cl13.bend as C13
import ./cl27.bend as CL27
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./xf24.bend as XF24
import ./xf36.bend as XF36
import ./xf41.bend as XF41
import ./xf42.bend as XF42
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# ---- local copies (xf25 / rl66 import the gzip walk's closure: ~100 s over xf36's) ----
# xf25 D8, DOKP, RTW, HUG.k, XFDG (verbatim)
# words masked to a byte are bytes
def D8(xs: List<&2, U32>) -> {M.data_ok(RL40.m8(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Arr.BP.and.mk(U32.is_lt(U32.and(h, 255), 256), M.data_ok(RL40.m8(t)), DB1.MASK(h), D8(t))

def DOKP(+ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}) -> {M.data_ok(CE2.plain(ms, z)) == True{} : Bool}:
  Equal.trans(Bool, M.data_ok(CE2.plain(ms, z)), M.data_ok(RL40.m8(CE2.plain(ms, z))), True{},
    Equal.cong(List<&2, U32>, Bool, l => M.data_ok(l), CE2.plain(ms, z), RL40.m8(CE2.plain(ms, z)), Equal.sym(List<&2, U32>, RL40.m8(CE2.plain(ms, z)), CE2.plain(ms, z), LS22.H8P(ms, z, hok))),
    D8(CE2.plain(ms, z)))

# tar_cli's W1 is rt_ok (cl12 RT at the archive's own bytes)
def RTW(+w: Fs.World, +roots: List<&2, String>, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +B: List<&2, U32>, +hdk: {M.data_ok(B) == True{} : Bool})
    -> {M.rt_ok(C11.W1(w, f, M.new_meta(w, 438), B), roots) == True{} : Bool}:
  C12.RT(w, roots, f, M.new_meta(w, 438), B, ok, CL27.HCF(w, roots, f, hd0, fo), CL27.HFF(w, roots, f, hd0, fo), C13.MNEW(w, 438), hdk)

# no "" account at the extraction world
def HUG.k(+W: Fs.World, +roots: List<&2, String>, rf: Sigma<&1, &1, {RL64.CWD(W) == True{} : Bool}, a => {M.ids_ok(W) == True{} : Bool}>)
    -> Sigma<&1, &1, {M.acct_id(Fs.users(M.clear(W, roots)), "") == None{} : Maybe<&2, U32>}, _ => {M.acct_id(Fs.groups(M.clear(W, roots)), "") == None{} : Maybe<&2, U32>}>:
  match rf:
    case (+hcw, +hid):
      +hU = Arr.BP.and.l(M.accts_ok(Fs.users(W)), M.accts_ok(Fs.groups(W)), hid)
      +hG = Arr.BP.and.r(M.accts_ok(Fs.users(W)), M.accts_ok(Fs.groups(W)), hid)
      (Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.users(M.clear(W, roots)), ""), M.acct_id(Fs.users(W), ""), None{},
         Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, l => M.acct_id(l, ""), Fs.users(M.clear(W, roots)), Fs.users(W), RL64.CLU(roots, W)), RL64.AE(Fs.users(W), hU)),
       Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.groups(M.clear(W, roots)), ""), M.acct_id(Fs.groups(W), ""), None{},
         Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, l => M.acct_id(l, ""), Fs.groups(M.clear(W, roots)), Fs.groups(W), RL64.CLG(roots, W)), RL64.AE(Fs.groups(W), hG)))


# xsmall_b's descriptor bound (rl59 XFDG's copy)
def XFDG(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat, +h: {SM.xsmall_b(w, roots, B32, B40, B64) == True{} : Bool})
    -> {Nat.is_lt(SM.xfd(M.entries(w, roots)), B32) == True{} : Bool}:
  Arr.BP.and.r(SM.small_b(w, roots, B32, B40, B64), Nat.is_lt(SM.xfd(M.entries(w, roots)), B32), h)


# rl66 HUF, HCU, CFg, LEX, ES, HLB, HSL (verbatim)
def HUF(+w: Fs.World, +roots: List<&2, String>, +f: String, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}) -> {Hs.utf8(Wo.typed(f)) == f : String}:
  C4U.U8T(f, CL27.HO(w, roots, f, fo), CL27.HFL(w, roots, f, fo))

def HCU(+w: Fs.World, +roots: List<&2, String>, +f: String, +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {M.cname_ok(Hs.utf8(Wo.typed(f))) == True{} : Bool}:
  %Equal.sym(String, Hs.utf8(Wo.typed(f)), f, HUF(w, roots, f, fo)) : {M.cname_ok(_) == True{} : Bool}
  CL27.HCF(w, roots, f, hd0, fo)

def CFg(+x: U64.U64, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +h: {Nat.is_lt(Nat.add(U64.to_nat(x), 1n), B) == True{} : Bool}) -> {U64.carry(x, U64.from_u32(1)) == False{} : Bool}:
  +P = Nat.add(U64.to_nat(x), U64.to_nat(U64.from_u32(1)))
  +e0 = UP.CARRY(x, U64.from_u32(1))
  +e1 = Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(P, z)), U64.up(64n, 1n), B, eB)
  +e2 = Equal.cong(Bool, Bool, b => Bool.not(b), Nat.is_lt(P, B), True{}, h)
  Equal.trans(Bool, U64.carry(x, U64.from_u32(1)), Bool.not(Nat.is_lt(P, B)), False{}, Equal.trans(Bool, U64.carry(x, U64.from_u32(1)), Bool.not(Nat.is_lt(P, U64.up(64n, 1n))), Bool.not(Nat.is_lt(P, B)), e0, e1), e2)

def LEX(xs: List<&2, U32>, +acc: U64.U64, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +h: {Nat.is_lt(Nat.add(U64.to_nat(acc), Pk.lenn(xs)), B) == True{} : Bool}) -> {U64.to_nat(Tar.len64(xs, acc)) == Nat.add(U64.to_nat(acc), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U64.to_nat(acc), 0n), U64.to_nat(acc), Arr.C4.Nat.add_zero(U64.to_nat(acc)))
    case Con{hd, +t}:
      +A = U64.to_nat(acc)
      +L = Pk.lenn(t)
      +le = Nt.le.rwb(Nat.add(A, 1n), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), Arr.C4.Nat.add_assoc(A, 1n, L), Nt.le.addr(Nat.add(A, 1n), L))
      +h1 = Nt.le.lt(Nat.add(A, 1n), Nat.add(A, 1n+L), B, le, h)
      +c0 = CFg(acc, B, eB, h1)
      %Equal.sym(Bool, U64.carry(acc, U64.from_u32(1)), False{}, c0) : {U64.to_nat(Tar.len64(t, Bool.pick(U64.U64, _, acc, U64.add(acc, U64.from_u32(1))))) == Nat.add(A, 1n+L) : Nat}
      +a1 = U64.add(acc, U64.from_u32(1))
      +ea = Equal.cong(Nat, Nat, z => Nat.add(z, L), U64.to_nat(a1), Nat.add(A, 1n), UP.ADDNC(acc, U64.from_u32(1), c0))
      +e = Equal.trans(Nat, Nat.add(U64.to_nat(a1), L), Nat.add(Nat.add(A, 1n), L), Nat.add(A, 1n+L), ea, Arr.C4.Nat.add_assoc(A, 1n, L))
      +ih = LEX(t, a1, B, eB, Nt.lt.rw(Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), B, e, h))
      Equal.trans(Nat, U64.to_nat(Tar.len64(t, a1)), Nat.add(U64.to_nat(a1), L), Nat.add(A, 1n+L), ih, e)

# z's size is |z|
def ES(+z: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}) -> {U64.to_nat(Tar.fsize(z)) == Pk.lenn(z) : Nat}:
  +B = U64.up(64n, 1n)
  LEX(z, U64.zero(), B, {==}, Nt.lt.rw(Nat.add(U64.to_nat(U64.zero()), Pk.lenn(z)), Pk.lenn(z), B, {==}, hz))


# |B| < 2^64 from a U64 bound
def HLB(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

def HSL(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}:
  Equal.trans(Nat, U64.to_nat(Tar.fsize(B)), Pk.lenn(B), List.length(&2, U32, B), ES(B, HLB(B, T, hT)), Equal.sym(Nat, List.length(&2, U32, B), Pk.lenn(B), RL64.LLN(B)))

# the providers for every member list
def KPFA() -> Type:
  XF41.KPFA()

# xfd_go(rdall ms) < U from xsmall_b (rl98 HX with xf25 XFDG)
def HXF(+w: Fs.World, +roots: List<&2, String>, +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat})
    -> {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool}:
  +a = XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)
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
        HCU(w, roots, f, fo, hd0), HSL(CE2.plain(ms, z), T, hT), LS22.H8P(ms, z, hok), kp, hok, RL93.AXM(w, roots, ok, ms, er))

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
      HUG.k(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots,
        RL64.RT_FS(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots, RTW(w, roots, f, ok, fo, hd0, CE2.plain(ms, z), DOKP(ms, z, hok))))),
    FUELF(ms, z, hok, T, hT, o, ho, U, eU, HXF(w, roots, sm, ms, er, U, eU))))

# xf25 HYPSF (xf42's type, = XF25.HYPSF())
def HYPSF_MKF(kp: KPFA()) -> XF42.HYPSF():
  w => roots => f => v => ok => sm => fo => hd0 => iF => ms => z => hok => er => T => hT => e => hz => U => eU => o => ho =>
    HYPSF_MKF.k(w, roots, f, v, ok, sm, fo, hd0, iF, ms, z, kp(ms), hok, er, T, hT, U, eU, o, ho)
