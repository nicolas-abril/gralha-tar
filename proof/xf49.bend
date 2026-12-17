# bridge-xfile 16, layer 49: xf28's parameter GHYPSZ (the gzip'd archive
# FILE's member steps over the walk, with their fuel) from the per-member
# streamed heads px alone (xg52 GHYPS_MK's twin; the fs layer providers and
# the regular member's step are closed in xf48 / xf47).
#   PXAF(xt) = @+ms @+ip @+B @+hms -> XF48.PXL(ms, 1024, ip, B, B, plain(ms, 1024), [], xt)
#     (per member: XG26.PXZ(Mh{..}, d ++ (zeros(padding sz) ++ plain(t, 1024)),
#      3 + pc Mh{..}, True, ip, B, B, plain(ms, 1024), [], xt); inp = B, the
#      archive's bytes as of its open)
#   GHYPSZ_MK(xt, px: PXAF(xt)) : XF28.GHYPSZ(xt)
#     cs = RL95.csx(ms, U); H = XF48.HYPXZF at ip = afd(), inp = B, F0 = fr(clear(W1(w,
#     f, new_meta(w, 438), B), roots)) (hu0 / hg0 by XF28.HUG.k, rl64 RT_FS,
#     XF28.RTW), hn by computation, A = XF28.AZ(B, plain(ms, 1024));
#     the fuel XG50.FUELX (hx from XG50.HX), lifted from lw(xinner o, o) to
#     lw(xinner(fsize B), o) by RL29.XLE (as xf37 FUELF).
#   So RL66.XRFZ(xt) = XF28.XRFZ_MK(xt, XF49.GHYPSZ_MK(px)) with px the only open
#   hypothesis (the streamed-head case, the same one as XG52.PXA over stdin).
import Base
import ../core.bend as Tar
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
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./cl11.bend as C11
import ./xg15.bend as XG15
import ./xg50.bend as XG50
import ./xf28.bend as XF28
import ./xf48.bend as XF48
import ../../bend2-libs/gzip-frame/SPEC.bend as GS
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the streamed heads of every msok ms over a gzip'd archive file B named ip
def PXAF(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+ip: U32 -> @+B: List<&2, U32> -> @+hms: {CE21.msok(ms) == True{} : Bool} ->
  XF48.PXL(ms, 1024n, ip, B, B, CE2.plain(ms, 1024n), [], xt)

# the steps, the accounts of the extraction world unpacked
def GHYPSZ_MK.h(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +hms: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +B: List<&2, U32>, +gzv: GS.Gzip<B, CE2.plain(ms, 1024n)>, +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool},
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    px: XF48.PXL(ms, 1024n, Tar.afd(), B, B, CE2.plain(ms, 1024n), [], xt),
    hug: Sigma<&1, &1, {M.acct_id(Fs.users(M.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), "") == None{} : Maybe<&2, U32>},
      _ => {M.acct_id(Fs.groups(M.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), "") == None{} : Maybe<&2, U32>}>)
    -> XG15.GHYP(ms, RL95.csx(ms, U), 1024n, U, XF28.AZ(B, CE2.plain(ms, 1024n)), RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), True{}, Tar.afd(), v, B, B, CE2.plain(ms, 1024n), [], xt):
  match hug:
    case (+hu, +hg):
      XF48.HYPXZF(ms, 1024n, U, Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, XF48.UPC(32n, 1n), eU), eU,
        XF28.AZ(B, CE2.plain(ms, 1024n)), RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), v, Tar.afd(), B, B, CE2.plain(ms, 1024n), [], xt,
        gzv, XG50.HZB(B, T2, hT2), XG50.HI(CE2.plain(ms, 1024n), T, hT), {==}, hu, hg, {==}, px,
        hms, RL93.AXM(w, roots, ok, ms, er))

def GHYPSZ_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +hms: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +B: List<&2, U32>, +gzv: GS.Gzip<B, CE2.plain(ms, 1024n)>, +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool},
    +hdk: {M.data_ok(B) == True{} : Bool}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64},
    px: XF48.PXL(ms, 1024n, Tar.afd(), B, B, CE2.plain(ms, 1024n), [], xt))
    -> Sigma<&1, &1, List<&2, Nat>, cs =>
       Sigma<&1, &1, XG15.GHYP(ms, cs, 1024n, U, XF28.AZ(B, CE2.plain(ms, 1024n)), RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), True{}, Tar.afd(), v, B, B, CE2.plain(ms, 1024n), [], xt), H =>
         {Nat.is_lt(2n+RL53.fs(cs, Nat.add(XF28.AZ(B, CE2.plain(ms, 1024n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(B)), o)) == True{} : Bool}>>:
  (RL95.csx(ms, U),
   (GHYPSZ_MK.h(xt, w, roots, f, v, ok, fo, hd0, ms, hms, er, T, hT, B, gzv, T2, hT2, U, eU, px,
      XF28.HUG.k(C11.W1(w, f, M.new_meta(w, 438), B), roots, RL64.RT_FS(C11.W1(w, f, M.new_meta(w, 438), B), roots, XF28.RTW(w, roots, f, ok, fo, hd0, B, hdk)))),
    Nt.lt.le(RL29.lw(Tar.xinner(o), o), 2n+RL53.fs(RL95.csx(ms, U), Nat.add(XF28.AZ(B, CE2.plain(ms, 1024n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(B)), o),
      XG50.FUELX(ms, B, hms, T, hT, T2, hT2, U, eU, XG50.HX(w, roots, sm, ms, er, U, eU), XF28.AZ(B, CE2.plain(ms, 1024n)), {==}, o, ho),
      Nt.add.le.l(Tar.xinner(o), Tar.xinner(Tar.fsize(B)), Nat.mul(U64.to_nat(o), Tar.xinner(o)), RL29.XLE(o, Tar.fsize(B))))))

# Exported: xf28 GHYPSZ from the streamed heads
def GHYPSZ_MK(+xt: U32, px: PXAF(xt)) -> XF28.GHYPSZ(xt):
  w => roots => level => threads => f => v => ok => sm => fo => hd0 => alive => ms => hok => er => T => hT => e => hz => gzv => T2 => hT2 => hdk => U => eU => o => ho =>
    GHYPSZ_MK.k(xt, w, roots, f, v, ok, sm, fo, hd0, ms, hok, er, T, hT, Tar.run_create(w, roots, True{}, level, threads), gzv, T2, hT2, hdk, U, eU, o, ho,
      px(ms, Tar.afd(), Tar.run_create(w, roots, True{}, level, threads), hok))
