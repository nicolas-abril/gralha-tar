# bridge-xgz 7, layer 19: tar x of a gzip'd standard input, the whole
# walk, with the member steps one typed parameter (rl59 XRUN_MK's twin on
# the gzip source). From x_gz's first state S0Z(B, C, v) (xg18; it IS
# rl65 S0V(B, True, v, C)):
#   xg18 XSTDIN (4 steps, then xg17 XGST: GREF to the first window, GINV
#   at q0 for the whole stream D = plain(ms, 1024)) -> xg15 GRUN over the
#   members with H : GHYP and xg16 GES_P at the end -> the stopped Mt's
#   world is xw(rdall ms, X0 C) = fs_apply(rdall ms, C).
#   GHYPS(xt): for every member list rl64 CENF names (z = 1024), any gzip'd
#     stream B of plain(ms, 1024) with |B| < 1 + T2, U = 2^32, A = (Bm +
#     Bm) + (1 + Bm) (Bm = |B| + |plain| + 2, xg11's need) and o =
#     u64_max: costs cs, xg15 GHYP(ms, cs, 1024, U, A, F0, False,
#     Tar.in_fd(), v, B, B, plain(ms, 1024), [], xt) with the frame F0 =
#     rl79 fr(clear(w, roots)) (= rl83 F0W(w, roots)) and 2 + fs(cs, A + 8) < lw(xinner
#     o, o). (bridge-real supplies it, from xg15 GMS per member.)
#   HLZ: Bm < lw from that fuel (Bm < A <= A + 8 <= fs(cs, A + 8)): no
#     closed 2^k bound needed for XSTDIN's hL.
#   HFZ: GRUN's fuel fs + qfc(q0) < gpot(q0) from XGST's lw < 2 + gpot
#     and qfc(q0) = fc(xs_new) = 0.
#   WLD: 4 steps + SE + the run's C steps, then the run's world (rl65
#     RUNXV's route, at gz True).
#   WALKZ(xt, .., H, hf0) (H at F0 = fr(C); GRUN's hw is {==} at X0(C)) : {mt_world(m_run(xdepth_in B, S0Z(B, C, v))) ==
#     fs_apply(rdall ms, C)}.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./tm2.bend as TW
import ./tm3.bend as Tm
import ./cl2.bend as C2
import ./ls1.bend as L1
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl62.bend as RL62
import ./rl63.bend as RL63
import ./rl64.bend as RL64
import ./rl79.bend as RL79
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./fsm39.bend as F39
import ./xg4.bend as XG4
import ./xg15.bend as XG15
import ./xg16.bend as XG16
import ./xg18.bend as XG18
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the member steps over the gzip'd standard input, for every
# member list, with their fuel (bridge-real)
def GHYPS(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+v: Bool ->
  @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} ->
  @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  @+ms: List<&2, CE1.Mm> -> RL64.CENF(w, roots, ms, 1024n,
    @+B: List<&2, U32> -> @+gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)> ->
    @+T2: U64.U64 -> @+hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool} ->
    @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} ->
    @+A: Nat -> @+eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat} ->
    @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
    Sigma<&1, &1, List<&2, Nat>, cs =>
    Sigma<&1, &1, XG15.GHYP(ms, cs, 1024n, U, A, RL79.fr(M.clear(w, roots)), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt), H =>
      {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)

# Bm < lw from 2 + fs(cs, A + 8) < lw
def HLZ(+Bm: Nat, +A: Nat, +eA: {A == Nat.add(Nat.add(Bm, Bm), 1n+Bm) : Nat}, +cs: List<&2, Nat>, +L: Nat,
    +h: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), L) == True{} : Bool}) -> {Nat.is_lt(Bm, L) == True{} : Bool}:
  +h1 : {Nat.is_lt(Bm, Nat.add(Nat.add(Bm, Bm), 1n+Bm)) == True{} : Bool} = Nt.le.addl(Nat.add(Bm, Bm), 1n+Bm)
  +h2 = Nt.lt.sub2(Bm, A, Nat.add(Nat.add(Bm, Bm), 1n+Bm), eA, h1)
  +h3 = Nt.lt.le(A, Bm, Nat.add(A, 8n), h2, Nt.le.addr(A, 8n))
  +h4 = Nt.lt.le(Nat.add(A, 8n), Bm, RL53.fs(cs, Nat.add(A, 8n)), h3, XG15.FSE(cs, Nat.add(A, 8n)))
  +h5 = Nt.lt.k(2n, RL53.fs(cs, Nat.add(A, 8n)), L, h)
  Nt.lt.le(RL53.fs(cs, Nat.add(A, 8n)), Bm, L, h4, Nt.lt.le1(RL53.fs(cs, Nat.add(A, 8n)), L, h5))

# GRUN's fuel: 2 + F < L < 2 + P and c == 0 give F + c < P
def HFZ(+F: Nat, +L: Nat, +P: Nat, +c: Nat, +h1: {Nat.is_lt(2n+F, L) == True{} : Bool}, +h2: {Nat.is_lt(L, 2n+P) == True{} : Bool}, +hc: {c == 0n : Nat})
    -> {Nat.is_lt(Nat.add(F, c), P) == True{} : Bool}:
  +h3 : {Nat.is_lt(F, P) == True{} : Bool} = Nt.lt.le(L, 2n+F, 2n+P, h1, Nt.lt.le1(L, 2n+P, h2))
  RL53.RWLT(F, Nat.add(F, c), P, P,
    Equal.trans(Nat, F, Nat.add(F, 0n), Nat.add(F, c), Equal.sym(Nat, Nat.add(F, 0n), F, Arr.C4.Nat.add_zero(F)),
      Equal.cong(Nat, Nat, y => Nat.add(F, y), 0n, c, Equal.sym(Nat, c, 0n, hc))), {==}, h3)

# the descriptor budget along gqfl's equation
def FBQ(+a: Nat, +b: Nat, +R: Nat, +U: Nat, +e: {a == b : Nat}, +h: {Nat.is_lt(Nat.add(b, R), U) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, R), U) == True{} : Bool}:
  Nt.lt.sub(Nat.add(a, R), Nat.add(b, R), U, Equal.cong(Nat, Nat, y => Nat.add(y, R), a, b, e), h)

# the end at zz = 1024
def ESK(+xt: U32, +U: Nat, +A: Nat, +v: Bool, +B: List<&2, U32>, +D: List<&2, U32>,
    es: XG15.GES(Nat.add(512n, 512n), U, A, False{}, Tar.in_fd(), v, B, B, D, [], xt)) -> XG15.GES(1024n, U, A, False{}, Tar.in_fd(), v, B, B, D, [], xt):
  es

# tar x's first state at any gz (rl65 S0V); it stops within its depth (rl65 TOTALV)
def S0G(+xt: U32, +B: List<&2, U32>, gz: Bool, +v: Bool, +C: Fs.World) -> Tar.Mt:
  Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{gz, v, "-"}}, Tar.mw_new(Tar.OqM{}, C, B, xt))

def TOTG(+xt: U32, +B: List<&2, U32>, +gz: Bool, +v: Bool, +C: Fs.World) -> {Tar.mt_stop(Tar.m_run(Tar.xdepth_in(B), S0G(xt, B, gz, v, C))) == True{} : Bool}:
  Tm.STOPS(Tar.xdepth_in(B), S0G(xt, B, gz, v, C), 5n+TW.qd(TW.yq(gz)), {==}, {==}, Tm.HB(B, gz))

# at gz True (a closed True in STOPS' conversions overflows: go through TOTG)
def TOTZ(+xt: U32, +B: List<&2, U32>, +C: Fs.World, +v: Bool) -> {Tar.mt_stop(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == True{} : Bool}:
  TOTG(xt, B, True{}, v, C)

# the run's world from Cn steps to a stopped Mt (rl65 RUNXV, T := the steps' own term: no relevant Mt carrying gs)
def WLD2(+xt: U32, +B: List<&2, U32>, +C: Fs.World, +v: Bool, -G: Tar.Mt, +Cn: Nat, +W: Fs.World,
    +eS: {Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v)) == G : Tar.Mt},
    +ew: {Tar.mt_world(G) == W : Fs.World}, +est: {Tar.mt_stop(G) == True{} : Bool})
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == W : Fs.World}:
  +d = Tar.xdepth_in(B)
  Equal.trans(Fs.World, Tar.mt_world(Tar.m_run(d, XG18.S0Z(xt, B, C, v))), Tar.mt_world(Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v))), W,
    RL63.WEQ(Tar.m_run(d, XG18.S0Z(xt, B, C, v)), Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v)),
      L1.RUNEQ(d, XG18.S0Z(xt, B, C, v), Cn, Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v)), C2.REC(d, XG18.S0Z(xt, B, C, v)),
        RL29.MS_ADD(Cn, C2.pw(d), XG18.S0Z(xt, B, C, v)), {==},
        Equal.trans(Bool, Tar.mt_stop(Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v))), Tar.mt_stop(G), True{},
          Equal.cong(Tar.Mt, Bool, y => Tar.mt_stop(y), Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v)), G, eS), est),
        TOTZ(xt, B, C, v))),
    Equal.trans(Fs.World, Tar.mt_world(Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v))), Tar.mt_world(G), W,
      Equal.cong(Tar.Mt, Fs.World, y => Tar.mt_world(y), Tar.m_steps(Cn, XG18.S0Z(xt, B, C, v)), G, eS), ew))

# 4 steps, SE, the run's steps: the run's world
def WLD(+xt: U32, +B: List<&2, U32>, +C: Fs.World, +v: Bool, -Y1: Tar.Mt, -G: Tar.Mt, +Cs: Nat, +Cr: Nat, +W: Fs.World,
    +e4: {Tar.m_steps(4n, XG18.S0Z(xt, B, C, v)) == Y1 : Tar.Mt}, se: XG4.SE(Cs, Y1, G),
    +ew: {Tar.mt_world(Tar.m_steps(Cr, G)) == W : Fs.World}, +est: {Tar.mt_stop(Tar.m_steps(Cr, G)) == True{} : Bool})
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == W : Fs.World}:
  WLD2(xt, B, C, v, Tar.m_steps(Cr, G), Nat.add(4n, Nat.add(Cs, Cr)), W,
    Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(4n, Nat.add(Cs, Cr)), XG18.S0Z(xt, B, C, v)), Tar.m_steps(Nat.add(Cs, Cr), Tar.m_steps(4n, XG18.S0Z(xt, B, C, v))), Tar.m_steps(Cr, G),
      RL29.MS_ADD(4n, Nat.add(Cs, Cr), XG18.S0Z(xt, B, C, v)),
      Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(Cs, Cr), Tar.m_steps(4n, XG18.S0Z(xt, B, C, v))), Tar.m_steps(Nat.add(Cs, Cr), Y1), Tar.m_steps(Cr, G),
        Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(Nat.add(Cs, Cr), y), Tar.m_steps(4n, XG18.S0Z(xt, B, C, v)), Y1, e4),
        se(Cr))),
    ew, est)

# the run's result, then the world
def WALKZ.r(+xt: U32, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>, +C: Fs.World, +v: Bool, +k0: U32, +o: U64.U64, +t: Arr.D.BT, +Cs: Nat, +q0: XG15.Gx, -gs0: Rr.Gs,
    +e4: {Tar.m_steps(4n, XG18.S0Z(xt, B, C, v)) == Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), Tar.llen(Sc.fill(B, U64.zero(), k0), 0), Bool.pick(U64.U64, U32.is_lt(Tar.llen(Sc.fill(B, U64.zero(), k0), 0), Tar.wcap()), U64.from_u32(Tar.llen(Sc.fill(B, U64.zero(), k0), 0)), o), 1048576), Tar.in_fd()}, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v), RL62.MW3(xt, B, C)) : Tar.Mt},
    se: XG4.SE(Cs, Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), Tar.llen(Sc.fill(B, U64.zero(), k0), 0), Bool.pick(U64.U64, U32.is_lt(Tar.llen(Sc.fill(B, U64.zero(), k0), 0), Tar.wcap()), U64.from_u32(Tar.llen(Sc.fill(B, U64.zero(), k0), 0)), o), 1048576), Tar.in_fd()}, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v), RL62.MW3(xt, B, C)),
      Tar.m_turn(Tar.pl_go(XG15.gf(q0), XG15.go(q0), Tar.AcWin{Tar.WHead{XG15.gt(q0)}, Arr.AR.toArr(XG15.gT(q0)), Tar.CGz{gs0, XG15.gn(q0), XG15.ge(q0), Tar.in_fd()}}, XG15.gx(q0), v), Tar.Mw{Tar.OqM{}, XG15.gps(q0), B, [], xt, XG15.gtr(q0), XG15.gms(q0), XG15.glog(q0)})),
    r: XG15.GRT(ms, q0, gs0, RL62.X0(C), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt))
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == M.fs_apply(CE2.rdall(ms), C) : Fs.World}:
  match r:
    case (+Cr, r1):
      match r1:
        case (+ew, +est):
          WLD(xt, B, C, v,
            Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(t), Tar.llen(Sc.fill(B, U64.zero(), k0), 0), Bool.pick(U64.U64, U32.is_lt(Tar.llen(Sc.fill(B, U64.zero(), k0), 0), Tar.wcap()), U64.from_u32(Tar.llen(Sc.fill(B, U64.zero(), k0), 0)), o), 1048576), Tar.in_fd()}, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v), RL62.MW3(xt, B, C)),
            Tar.m_turn(Tar.pl_go(XG15.gf(q0), XG15.go(q0), Tar.AcWin{Tar.WHead{XG15.gt(q0)}, Arr.AR.toArr(XG15.gT(q0)), Tar.CGz{gs0, XG15.gn(q0), XG15.ge(q0), Tar.in_fd()}}, XG15.gx(q0), v), Tar.Mw{Tar.OqM{}, XG15.gps(q0), B, [], xt, XG15.gtr(q0), XG15.gms(q0), XG15.glog(q0)}),
            Cs, Cr, M.fs_apply(CE2.rdall(ms), C), e4, se, ew, est)

# XSTDIN's result taken apart, GRUN at q0
def WALKZ.s(+xt: U32, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>, +C: Fs.World, +v: Bool, +mm: Fs.Meta, +ks: List<&2, Fs.Kid>, +hc: {M.nget(Fs.nodes(C), Fs.cwd(C)) == Fs.NDir{mm, ks} : Fs.Node},
    +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +A: Nat,
    +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)>,
    +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    +ta: {F39.tame_all(CE2.rdall(ms), RL62.X0(C)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool},
    +cs: List<&2, Nat>, H: XG15.GHYP(ms, cs, 1024n, U, A, RL79.fr(C), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt),
    +hf0: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool},
    s: XG18.XSTDINT(xt, B, C, v, mm, ks, hc, k0, ek, o, ho, CE2.plain(ms, 1024n)))
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == M.fs_apply(CE2.rdall(ms), C) : Fs.World}:
  match s:
    case (+t, s1):
      match s1:
        case (+e4, x0):
          match x0:
            case (+Cs, x1):
              match x1:
                case (+q0, x2):
                  match x2:
                    case (gs0, x3):
                      match x3:
                        case (se, x4):
                          match x4:
                            case (gi, x5):
                              match x5:
                                case (+hlw, x6):
                                  match x6:
                                    case (+hfc, +hfl):
                                      WALKZ.r(xt, B, ms, C, v, k0, o, t, Cs, q0, gs0, e4, se,
                                        XG15.GRUN(ms, cs, 1024n, U, A, RL79.fr(C), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt, q0, gs0, RL62.X0(C), H,
                                          ESK(xt, U, A, v, B, CE2.plain(ms, 1024n), XG16.GES_P(512n, U, eU, False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt, A, eA, gzv, hz, {==}, hI)),
                                          gi, ta,
                                          FBQ(XG15.gqfl(q0), M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C))), U, hfl, fb),
                                          HFZ(RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o), XG15.gpot(q0), XG15.gqfc(q0), hf0, hlw, hfc), {==}))

# Exported: the gzip'd standard input's tar x walk, member steps typed
def WALKZ(+xt: U32, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>, +C: Fs.World, +v: Bool, +mm: Fs.Meta, +ks: List<&2, Fs.Kid>, +hc: {M.nget(Fs.nodes(C), Fs.cwd(C)) == Fs.NDir{mm, ks} : Fs.Node},
    +hu: {M.acct_id(Fs.users(C), "") == None{} : Maybe<&2, U32>}, +hg: {M.acct_id(Fs.groups(C), "") == None{} : Maybe<&2, U32>},
    +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +A: Nat,
    +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)>,
    +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool},
    +hD: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    +ta: {F39.tame_all(CE2.rdall(ms), RL62.X0(C)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool},
    +cs: List<&2, Nat>, H: XG15.GHYP(ms, cs, 1024n, U, A, RL79.fr(C), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt),
    +hf0: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool})
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == M.fs_apply(CE2.rdall(ms), C) : Fs.World}:
  WALKZ.s(xt, B, ms, C, v, mm, ks, hc, k0, ek, o, ho, U, eU, A, eA, gzv, hz, hI, ta, fb, cs, H, hf0,
    XG18.XSTDIN(xt, B, C, v, mm, ks, hc, k0, ek, o, ho, hu, hg, CE2.plain(ms, 1024n), gzv, hz, hD,
      HLZ(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), A, eA, cs, RL29.lw(Tar.xinner(o), o), hf0)))
