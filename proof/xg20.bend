# bridge-xgz 7, layer 20: rl65's XGV (tar x -z of tar c -z's own output,
# any verbose flag v) from xg19 WALKZ, with the siblings' results as typed
# parameters:
#   cgz : CE24.CGZ()   (bridge-gzo: tar c -z's output is a gzip member of
#                       plain(ms, 1024), with msok, rdall ms == entries, bounds)
#   lgz : CE24.LGZ(xt)   (bridge-list / bridge-xgz: run_list(b, True) == rdall ms)
#   hy  : XG19.GHYPS(xt) (bridge-real: the member steps over the gzip'd stdin)
#   TA0Z / FB0Z: tameness and the descriptor budget at the start (rl59 TA0 /
#     FB0 at xg19's flen form); HZB: |B| < 2^64 from B's bound T2.
#   XGV.k: the start's facts from rt_ok (rl64 RT_FS: cwd a directory, no ""
#     account), hy at U = 2^32, A = (Bm + Bm) + (1 + Bm), o = u64_max,
#     then WALKZ. XGV.c: run_list(B, True) rewritten to rdall(ms) by lgz.
#   XGV_MK(xt, cgz, lgz, hy) : RL65.XGV(xt).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl62.bend as RL62
import ./rl64.bend as RL64
import ./rl65.bend as RL65
import ./rl79.bend as RL79
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./ce24.bend as CE24
import ./cl27.bend as CL27
import ./fsm39.bend as F39
import ./fsm40.bend as F40
import ./xg15.bend as XG15
import ./xg18.bend as XG18
import ./xg19.bend as XG19
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# tameness at the start (rl59 TA0)
def TA0Z(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}, +ms: List<&2, CE1.Mm>,
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>})
    -> {F39.tame_all(CE2.rdall(ms), RL62.X0(M.clear(w, roots))) == True{} : Bool}:
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er) : {F39.tame_all(_, RL62.X0(M.clear(w, roots))) == True{} : Bool}
  F40.TAME_RT(w, roots, ok)

# the descriptor budget at the start (rl59 FB0, xg19's form)
def FB0Z(+w: Fs.World, +roots: List<&2, String>, +ms: List<&2, CE1.Mm>, +U: Nat,
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(M.flen(M.ps_fds(M.Ps{M.clear(w, roots), [M.FdNone{}]})), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(M.clear(w, roots))))), U) == True{} : Bool}:
  +ea = Equal.cong(Nat, Nat, y => 1n+y, SM.xfd_go(M.entries(w, roots)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
    Equal.trans(Nat, SM.xfd_go(M.entries(w, roots)), SM.xfd_go(CE2.rdall(ms)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
      Equal.cong(List<&2, Fs.Xe>, Nat, l => SM.xfd_go(l), M.entries(w, roots), CE2.rdall(ms), Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er)),
      Equal.sym(Nat, Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n), SM.xfd_go(CE2.rdall(ms)), Arr.C4.Nat.add_zero(SM.xfd_go(CE2.rdall(ms))))))
  RL53.RWLT(1n+SM.xfd_go(M.entries(w, roots)), Nat.add(M.flen(M.ps_fds(M.Ps{M.clear(w, roots), [M.FdNone{}]})), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(M.clear(w, roots))))), U, U,
    ea, {==}, hx)

# xsmall_b's descriptor bound (rl59 XFDG)
def XFDZ(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat, +h: {SM.xsmall_b(w, roots, B32, B40, B64) == True{} : Bool})
    -> {Nat.is_lt(SM.xfd(M.entries(w, roots)), B32) == True{} : Bool}:
  Arr.BP.and.r(SM.small_b(w, roots, B32, B40, B64), Nat.is_lt(SM.xfd(M.entries(w, roots)), B32), h)

# |B| < 2^64 from |B| < 1 + T
def HZB(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

# hy's result taken apart, then WALKZ
def XGV.h(+xt: U32, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>, +C: Fs.World, +v: Bool, +mm: Fs.Meta, +ks: List<&2, Fs.Kid>, +hc: {M.nget(Fs.nodes(C), Fs.cwd(C)) == Fs.NDir{mm, ks} : Fs.Node},
    +hu: {M.acct_id(Fs.users(C), "") == None{} : Maybe<&2, U32>}, +hg: {M.acct_id(Fs.groups(C), "") == None{} : Maybe<&2, U32>},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +A: Nat,
    +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)>,
    +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool},
    +hD: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    +ta: {F39.tame_all(CE2.rdall(ms), RL62.X0(C)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool},
    r: Sigma<&1, &1, List<&2, Nat>, cs =>
       Sigma<&1, &1, XG15.GHYP(ms, cs, 1024n, U, A, RL79.fr(C), False{}, Tar.in_fd(), v, B, B, CE2.plain(ms, 1024n), [], xt), H =>
       {Nat.is_lt(2n+RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}>>)
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, C, v))) == M.fs_apply(CE2.rdall(ms), C) : Fs.World}:
  match r:
    case (+cs, r1):
      match r1:
        case (H, +hf0):
          XG19.WALKZ(xt, B, ms, C, v, mm, ks, hc, hu, hg, Tar.wcap(), {==}, o, ho, U, eU, A, eA, gzv, hz, hD, hI, ta, fb, cs, H, hf0)

# the cwd's directory taken apart, hy at its bounds
def XGV.d(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +hok: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool}, hy: XG19.GHYPS(xt),
    +hu: {M.acct_id(Fs.users(M.clear(w, roots)), "") == None{} : Maybe<&2, U32>}, +hg: {M.acct_id(Fs.groups(M.clear(w, roots)), "") == None{} : Maybe<&2, U32>},
    d: Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {M.nget(Fs.nodes(M.clear(w, roots)), Fs.cwd(M.clear(w, roots))) == Fs.NDir{m, ks} : Fs.Node}>>)
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, M.clear(w, roots), v))) == M.fs_apply(CE2.rdall(ms), M.clear(w, roots)) : Fs.World}:
  match d:
    case (+mm, d1):
      match d1:
        case (+ks, +hc):
          XGV.h(xt, B, ms, M.clear(w, roots), v, mm, ks, hc, hu, hg, Tar.u64_max(), {==}, U64.up(32n, 1n), {==},
            Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), {==},
            gzv, HZB(B, T2, hT2), HZB(CE2.plain(ms, 1024n), T, hT), RL64.HI(CE2.plain(ms, 1024n), T, hT),
            TA0Z(w, roots, ok, ms, er), FB0Z(w, roots, ms, U64.up(32n, 1n), er, XFDZ(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)),
            hy(w, roots, v, ok, sm, ms, hok, er, T, hT, 0n, {==}, B, gzv, T2, hT2, U64.up(32n, 1n), {==},
              Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), {==},
              Tar.u64_max(), {==}))

# the start's facts from rt_ok (rl65 PXP.k)
def XGV.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +v: Bool, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +gzv: Gz.Gzip<B, CE2.plain(ms, 1024n)>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +hok: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool}, hy: XG19.GHYPS(xt),
    rf: Sigma<&1, &1, {RL64.CWD(w) == True{} : Bool}, a => {M.ids_ok(w) == True{} : Bool}>)
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(B), XG18.S0Z(xt, B, M.clear(w, roots), v))) == M.fs_apply(CE2.rdall(ms), M.clear(w, roots)) : Fs.World}:
  match rf:
    case (+hcw, +hid):
      +C = M.clear(w, roots)
      +hU = Arr.BP.and.l(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), hid)
      +hG = Arr.BP.and.r(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), hid)
      +hu = Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.users(C), ""), M.acct_id(Fs.users(w), ""), None{},
        Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, l => M.acct_id(l, ""), Fs.users(C), Fs.users(w), RL64.CLU(roots, w)), RL64.AE(Fs.users(w), hU))
      +hg = Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.groups(C), ""), M.acct_id(Fs.groups(w), ""), None{},
        Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, l => M.acct_id(l, ""), Fs.groups(C), Fs.groups(w), RL64.CLG(roots, w)), RL64.AE(Fs.groups(w), hG))
      XGV.d(xt, w, roots, v, B, ms, ok, sm, gzv, er, hok, T, hT, T2, hT2, hy, hu, hg, RL64.DIRS(M.nget(Fs.nodes(C), Fs.cwd(C)), RL64.CLD(roots, w, hcw)))

# CE_GZ's facts taken apart; run_list(B, True) is rdall(ms) by lgz
def XGV.c(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, +v: Bool,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    c: CE24.CEZ(w, roots, Tar.run_create(w, roots, True{}, level, threads)), lgz: CE24.LGZ(xt), hy: XG19.GHYPS(xt))
    -> {Tar.mt_world(Tar.m_run(Tar.xdepth_in(Tar.run_create(w, roots, True{}, level, threads)), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{True{}, v, "-"}}, Tar.mw_new(Tar.OqM{}, Wo.clear(w, roots), Tar.run_create(w, roots, True{}, level, threads), xt)))) == M.fs_apply(Tar.run_list(Tar.run_create(w, roots, True{}, level, threads), True{}, "-", xt), Wo.clear(w, roots)) : Fs.World}:
  match c:
    case (+ms, c1):
      match c1:
        case (+gzv, c2):
          match c2:
            case (+er, c3):
              match c3:
                case (+hok, c4):
                  match c4:
                    case (+T, c5):
                      match c5:
                        case (+hT, c6):
                          match c6:
                            case (+T2, +hT2):
                              %Equal.sym(List<&2, Fs.Xe>, Tar.run_list(Tar.run_create(w, roots, True{}, level, threads), True{}, "-", xt), CE2.rdall(ms), lgz(ms, Tar.run_create(w, roots, True{}, level, threads), gzv, hok, T, hT, T2, hT2)) : {Tar.mt_world(Tar.m_run(Tar.xdepth_in(Tar.run_create(w, roots, True{}, level, threads)), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{True{}, v, "-"}}, Tar.mw_new(Tar.OqM{}, Wo.clear(w, roots), Tar.run_create(w, roots, True{}, level, threads), xt)))) == M.fs_apply(_, Wo.clear(w, roots)) : Fs.World}
                              XGV.k(xt, w, roots, v, Tar.run_create(w, roots, True{}, level, threads), ms, ok, sm, gzv, er, hok, T, hT, T2, hT2, hy, RL64.RT_FS(w, roots, ok))

# Exported: rl65's XGV from CE_GZ, LS_GZ and the member steps
def XGV_MK(+xt: U32, cgz: CE24.CGZ(), lgz: CE24.LGZ(xt), hy: XG19.GHYPS(xt)) -> RL65.XGV(xt):
  w => roots => level => threads => v => ok => alive => sm =>
    XGV.c(xt, w, roots, level, threads, v, ok, sm, cgz(w, roots, level, threads, ok, alive, CL27.SML(w, roots, sm)), lgz, hy)
