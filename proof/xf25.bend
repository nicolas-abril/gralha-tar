# bridge-xfile, layer 25: rl66's XRFP, the plain archive file's walk, from
# xf24 RUNF at xf11's first look, with the member steps and the end as typed
# parameters (rl59 XRUN_MK's twin for the file).
#   QF0(B, C, o): xf11 LOOK0's look as an rl53 Lx at outer fuel o (a variable,
#     as rl62 Q0: a closed u64_max() in lw overflows the stock checker; eof :=
#     XF4.eof of the first window); lookF(QF0(B, C, u64_max()), v, afd(), B, iF,
#     B, [], xt) is LOOK0(..) (inp = B, any iF) and
#     RL53.xw(es, X0 C) is fs_apply(es, C), both by conversion.
#   INV0F: xf24 INVF at QF0 for the stream B from xf12 SJF0 (hS, h8), rl62
#     RXB (no "" account: ids_ok of W1 = C11.W1(w, f, new_meta(w, 438), B) from
#     cl12 RT), inp == B (the model's inp is B since the open: rl66) and
#     the file's frame FXA (rl68 FX0: f names iF, which holds B).
#   D8 / DOKP: data_ok(plain(ms, z)) from ls22 H8P (m8(plain) == plain).
#   TA0F: fsm39 tame_all(rdall ms, X0(C1)) from xf14 XTAME (C1 = clear(W1, roots)).
#   XF42.HYPSF(xt): for every CENF member list of tar_cli's (w, roots, f) (any v, the
#     iF), U = 2^32: costs cs, xf24 HYPF(ms, cs, z, U, F0, v, afd(),
#     plain(ms, z), iF, plain(ms, z), [], xt) at the start world's frame F0 = fr(C1),
#     C1 = clear(W1(w, f, new_meta(w, 438), plain(ms, z)), roots), and, for o == u64_max() (o a variable, as
#     rl59 HYPS), fs(cs, 8) < lw(xinner(fsize P), o) (the plain file's walk
#     starts at o = u64_max(), xf11 LOOK0).
#   ESFS(): the end over the file: xf24 ESF(512 + e2z, U, ..) for any file
#     context with fsize(B) == |B| and m8(B) == B (the
#     twin of rl61 ESFP).
#   XRFP_MK(xt, hy: XF42.HYPSF(xt), es: ESFS()) : RL66.XRFP(xt).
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
import ./rl62.bend as RL62
import ./rl64.bend as RL64
import ./rl66.bend as RL66
import ./rl68.bend as RL68
import ./rl79.bend as RL79
import ./ls22.bend as LS22
import ./db1.bend as DB1
import ./cl11.bend as C11
import ./cl12.bend as C12
import ./cl13.bend as C13
import ./cl27.bend as CL27
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./fsm39.bend as F39
import ./xf4.bend as XF4
import ./xf5.bend as XF5
import ./xf8.bend as XF8
import ./xf12.bend as XF12
import ./xf14.bend as XF14
import ./xf24.bend as XF24
import ./xf42.bend as XF42
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# xf11 LOOK0's look
def QF0(+B: List<&2, U32>, +C: Fs.World, +o: U64.U64) -> RL53.Lx:
  RL53.Lx{Tar.xinner(Tar.fsize(B)), o, XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap()))), 0, U64.clamp(Tar.fsize(B), Tar.wcap()), U64.zero(), XF4.eof(Tar.fsize(B), U64.zero(), U64.clamp(Tar.fsize(B), Tar.wcap())), Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), M.Ps{C, [M.FdNone{}]}, RL62.TR3(C), [], []}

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
def RTW(+w: Fs.World, +roots: List<&2, String>, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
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

# the first look's invariant
def INV0F.k(+w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +o: U64.U64, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
    +B: List<&2, U32>, +iF: Nat, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    fx: XF24.FXA(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), [M.FdNone{}]}, iF, B),
    hug: Sigma<&1, &1, {M.acct_id(Fs.users(M.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), "") == None{} : Maybe<&2, U32>}, _ => {M.acct_id(Fs.groups(M.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), "") == None{} : Maybe<&2, U32>}>)
    -> XF24.INVF(QF0(B, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), o), v, Tar.afd(), B, iF, B, B, RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots))):
  match hug:
    case (+hu, +hg):
      +C = Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)
      (XF12.SJF0(B, hS, h8), ({==}, ({==}, ((0n, {==}), (({==}, RL62.RXB(C, hu, hg)), ({==}, ({==}, fx)))))))

def INV0F(+w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +o: U64.U64, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +B: List<&2, U32>, +iF: Nat, +hdk: {M.data_ok(B) == True{} : Bool},
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    fx: XF24.FXA(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), [M.FdNone{}]}, iF, B))
    -> XF24.INVF(QF0(B, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), o), v, Tar.afd(), B, iF, B, B, RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots))):
  +W = C11.W1(w, f, M.new_meta(w, 438), B)
  INV0F.k(w, roots, f, v, o, fo, B, iF, hS, h8, fx, HUG.k(W, roots, RL64.RT_FS(W, roots, RTW(w, roots, f, ok, fo, hd0, B, hdk))))

# tameness at the start
def TA0F(+w: Fs.World, +roots: List<&2, String>, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool},
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>})
    -> {F39.tame_all(CE2.rdall(ms), RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots))) == True{} : Bool}:
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er) : {F39.tame_all(_, RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots))) == True{} : Bool}
  XF14.XTAME(w, roots, f, M.new_meta(w, 438), CE2.plain(ms, z), ok, CL27.HCF(w, roots, f, hd0, fo), CL27.HFF(w, roots, f, hd0, fo), C13.MNEW(w, 438), DOKP(ms, z, hok))

# xsmall_b's descriptor bound (rl59 XFDG's copy)
def XFDG(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat, +h: {SM.xsmall_b(w, roots, B32, B40, B64) == True{} : Bool})
    -> {Nat.is_lt(SM.xfd(M.entries(w, roots)), B32) == True{} : Bool}:
  Arr.BP.and.r(SM.small_b(w, roots, B32, B40, B64), Nat.is_lt(SM.xfd(M.entries(w, roots)), B32), h)

# the descriptor budget at the start
def FB0F(+w: Fs.World, +roots: List<&2, String>, +ms: List<&2, CE1.Mm>, +B: List<&2, U32>, +C: Fs.World, +o: U64.U64, +U: Nat,
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RL53.qfl(QF0(B, C, o)), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool}:
  +ea = Equal.cong(Nat, Nat, y => 1n+y, SM.xfd_go(M.entries(w, roots)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
    Equal.trans(Nat, SM.xfd_go(M.entries(w, roots)), SM.xfd_go(CE2.rdall(ms)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
      Equal.cong(List<&2, Fs.Xe>, Nat, l => SM.xfd_go(l), M.entries(w, roots), CE2.rdall(ms), Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er)),
      Equal.sym(Nat, Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n), SM.xfd_go(CE2.rdall(ms)), Arr.C4.Nat.add_zero(SM.xfd_go(CE2.rdall(ms))))))
  RL53.RWLT(1n+SM.xfd_go(M.entries(w, roots)), Nat.add(RL53.qfl(QF0(B, C, o)), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U, U,
    ea, {==}, hx)

# the fuel at the start
def HF0F(+B: List<&2, U32>, +C: Fs.World, +o: U64.U64, +cs: List<&2, Nat>,
    +h: {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(Tar.fsize(B)), o)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RL53.fs(cs, 8n), RL53.qfc(QF0(B, C, o))), RL53.qlw(QF0(B, C, o))) == True{} : Bool}:
  RL53.RWLT(RL53.fs(cs, 8n), Nat.add(RL53.fs(cs, 8n), RL53.qfc(QF0(B, C, o))), RL29.lw(Tar.xinner(Tar.fsize(B)), o), RL53.qlw(QF0(B, C, o)),
    Equal.sym(Nat, Nat.add(RL53.fs(cs, 8n), 0n), RL53.fs(cs, 8n), Arr.C4.Nat.add_zero(RL53.fs(cs, 8n))), {==}, h)

# the end over the file (rl61 ESFP's twin)
def ESFS() -> Type:
  @+e2z: Nat -> @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+v: Bool -> @+ip: U32 -> @+B: List<&2, U32> -> @+iF: Nat ->
  @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 ->
  @+hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat} -> @+h8: {RL40.m8(B) == B : List<&2, U32>} ->
  XF24.ESF(Nat.add(512n, e2z), U, v, ip, B, iF, inp, out, th)

# the end at z = 1024 + e
def ESZF(+z: Nat, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat}, +U: Nat, +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    es: XF24.ESF(Nat.add(512n, Nat.add(512n, e)), U, v, ip, B, iF, inp, out, th)) -> XF24.ESF(z, U, v, ip, B, iF, inp, out, th):
  +e1 : {Nat.add(U32.to_nat(1024), e) == Nat.add(Nat.add(512n, 512n), e) : Nat} = {==}
  +e2 = Equal.trans(Nat, z, Nat.add(U32.to_nat(1024), e), Nat.add(512n, Nat.add(512n, e)), hz,
    Equal.trans(Nat, Nat.add(U32.to_nat(1024), e), Nat.add(Nat.add(512n, 512n), e), Nat.add(512n, Nat.add(512n, e)), e1, Arr.C4.Nat.add_assoc(512n, 512n, e)))
  %Equal.sym(Nat, z, Nat.add(512n, Nat.add(512n, e)), e2) : XF24.ESF(_, U, v, ip, B, iF, inp, out, th)
  es

def XRFP_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +iF: Nat,
    fx: XF24.FXA(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots), [M.FdNone{}]}, iF, CE2.plain(ms, z)),
    r: Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, XF24.HYPF(ms, cs, z, U, RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots)), v, Tar.afd(), CE2.plain(ms, z), iF, CE2.plain(ms, z), [], xt), H =>
      {Nat.is_lt(RL53.fs(cs, 8n), RL29.lw(Tar.xinner(Tar.fsize(CE2.plain(ms, z))), o)) == True{} : Bool}>>,
    es: ESFS())
    -> RL66.RTP(xt, ms, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots), v, Wo.typed(f), CE2.plain(ms, z)):
  match r:
    case (+cs, r1):
      match r1:
        case (H, +hf0):
          +P = CE2.plain(ms, z)
          +C = Wo.clear(C11.W1(w, f, M.new_meta(w, 438), P), roots)
          +hS = RL66.HSL(P, T, hT)
          +h8 = LS22.H8P(ms, z, hok)
          %ho : XF24.RTF(ms, QF0(P, C, _), RL62.X0(C), v, Tar.afd(), P, iF, P, [], xt)
          XF24.RUNF(ms, cs, z, U, RL79.fr(C), v, Tar.afd(), P, iF, P, [], xt, QF0(P, C, o), RL62.X0(C), H,
            ESZF(z, e, hz, U, v, Tar.afd(), P, iF, P, [], xt, es(Nat.add(512n, e), U, eU, v, Tar.afd(), P, iF, P, [], xt, hS, h8)),
            INV0F(w, roots, f, v, o, ok, fo, hd0, P, iF, DOKP(ms, z, hok), hS, h8, fx),
            TA0F(w, roots, f, ok, fo, hd0, ms, z, hok, er),
            FB0F(w, roots, ms, P, C, o, U, er, hx),
            HF0F(P, C, o, cs, hf0), {==})

# the walk's iF and frame: the archive file f at the extraction world (rl68 FX0)
def XRFP_MK.f(+xt: U32, hy: XF42.HYPSF(xt), es: ESFS(), +w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat},
    s0: Sigma<&1, &1, Nat, iF => XF8.FX(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots), [M.FdNone{}]}, f, iF, CE2.plain(ms, z))>)
    -> RL66.RTP(xt, ms, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), CE2.plain(ms, z)), roots), v, Wo.typed(f), CE2.plain(ms, z)):
  match s0:
    case (+iF, fx):
      XRFP_MK.k(xt, w, roots, f, v, ok, fo, hd0, ms, z, hok, er, T, hT, e, hz, U64.up(32n, 1n), {==},
        XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm), Tar.u64_max(), {==}, iF, (f, fx),
        hy(w, roots, f, v, ok, sm, fo, hd0, iF, ms, z, hok, er, T, hT, e, hz, U64.up(32n, 1n), {==}, Tar.u64_max(), {==}), es)

# rl66's XRFP from the member steps and the end over the file
def XRFP_MK(+xt: U32, hy: XF42.HYPSF(xt), es: ESFS()) -> RL66.XRFP(xt):
  w => roots => f => v => ok => sm => fo => hd0 => ms => z => hok => er => T => hT => e => hz => j =>
    XRFP_MK.f(xt, hy, es, w, roots, f, v, ok, sm, fo, hd0, ms, z, hok, er, T, hT, e, hz,
      RL68.FX0(w, roots, f, CE2.plain(ms, z), ok, fo, hd0, DOKP(ms, z, hok)))
