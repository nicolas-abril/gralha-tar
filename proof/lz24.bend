# tar t of a gzip'd archive FILE (x6): LZ_GZP(xt, px) : LGZF(xt), the
# file twin of xg24 XGW_MK / ls26's walk. From run_list's first state over
# arch_put(w_empty(), typed(F), b) (lf25 S0W's twin): QWho, x_in == x_start,
# lz5 XSTART_Z at OqY{0} (open, fstat, first read: the gzip magic) to the
# reader's first request q0(b) with xg3 GQ<True, b, D, q0(b), 0, 0>; xg6
# GREF to the first window (LGINV of lz21 there, xg17 DR0/POT); lz21 LGRUN
# over the members (lz35 LGHYPSP's member steps and fuel, lz35 FUELZG at
# xinner(fsize b)), the end offset o = u64_max() a variable (ZLE); lz21
# LGES_P at the end; ls1 LISTF.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ./cl11.bend as C11
import ./rl29.bend as RL29
import ./rl36.bend as RL36
import ./rl53.bend as RL53
import ./rl66.bend as RL66
import ./rl68.bend as RL68
import ./rl69.bend as RL69
import ./gzr10.bend as G10
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./ls1.bend as L1
import ./ls2.bend as L2
import ./wr4.bend as WR4
import ./xf5.bend as XF5
import ./xf8.bend as XF8
import ./xf23.bend as XF23
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg6.bend as XG6
import ./xg17.bend as XG17
import ./xg24.bend as XG24
import ./lf12.bend as LF12
import ./lf25.bend as LF25
import ./lz5.bend as LZ5
import ./lz21.bend as LZ21
import ./lz35.bend as LZ35
import ../../bend2-libs/gzip-frame/gzip.bend as Gzf
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# tar t -z of the archive file F (f /= "-", Wo.in_ok at the empty world)
def LGZF(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @+v: Gz.Gzip<b, CE2.plain(ms, 1024n)> ->
  @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+Tp: U64.U64 -> @+hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool} ->
  @+Tb: U64.U64 -> @+hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool} ->
  @+F: String -> @+fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool} -> @+hd0: {String.eq(F, "-") == False{} : Bool} ->
  @+hdk: {M.data_ok(b) == True{} : Bool} ->
  {Tar.run_list(b, True{}, Wo.typed(F), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}

# the file holds b (rl68 FX0 at w_empty(), no roots; rl66 XSPF's steps)
def FXB.k(+F: String, +b: List<&2, U32>, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool},
    s: Sigma<&1, &1, Nat, iF => XF8.FX(M.Ps{Wo.clear(C11.W1(Tar.w_empty(), F, M.new_meta(Tar.w_empty(), 438), b), []), [M.FdNone{}]}, F, iF, b)>) -> {Tar.file_is(Tar.wfile(LF12.W0F(F, b), Hs.utf8(Wo.typed(F))), b) == True{} : Bool}:
  match s:
    case (+iF, fx):
      G10.FISR(Tar.wfile(Wo.clear(C11.W1(Tar.w_empty(), F, M.new_meta(Tar.w_empty(), 438), b), []), Hs.utf8(Wo.typed(F))), b, XF8.WFX(M.Ps{Wo.clear(C11.W1(Tar.w_empty(), F, M.new_meta(Tar.w_empty(), 438), b), []), [M.FdNone{}]}, Hs.utf8(Wo.typed(F)), iF, b, RL66.HCU(Tar.w_empty(), [], F, fo, hd0),
        RL66.FXU(M.Ps{Wo.clear(C11.W1(Tar.w_empty(), F, M.new_meta(Tar.w_empty(), 438), b), []), [M.FdNone{}]}, F, Hs.utf8(Wo.typed(F)), RL66.HUF(Tar.w_empty(), [], F, fo), iF, b, fx)))

def FXB(+F: String, +b: List<&2, U32>, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool}, +hdk: {M.data_ok(b) == True{} : Bool})
    -> {Tar.file_is(Tar.wfile(LF12.W0F(F, b), Hs.utf8(Wo.typed(F))), b) == True{} : Bool}:
  FXB.k(F, b, fo, hd0, RL68.FX0(Tar.w_empty(), [], F, b, LF25.RT0(), fo, hd0, hdk))

def S0WZ(+xt: U32, +b: List<&2, U32>, +F: String, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool})
    -> {L1.S0F(b, True{}, Wo.typed(F), xt) == Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}:
  Equal.cong(Fs.World, Tar.Mt, W => Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.mw_new(Tar.OqY{0}, W, b, xt)),
    Tar.arch_put(Tar.w_empty(), Wo.typed(F), b), LF12.W0F(F, b), WR4.APW(Tar.w_empty(), [], F, b, fo, hd0))

def QWZ(+xt: U32, +b: List<&2, U32>, +F: String) -> {Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) == Tar.Mt{Tar.SXWho{True{}, False{}, Wo.typed(F)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}, False{}}} : Tar.Mt}:
  {==}

def WHOZ(+xt: U32, +b: List<&2, U32>, +F: String, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})) == Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})), Tar.m_steps(1n, Tar.Mt{Tar.SXWho{True{}, False{}, Wo.typed(F)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}, False{}}}), Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}),
    Equal.cong(Tar.Mt, Tar.Mt, t => Tar.m_steps(1n, t), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.Mt{Tar.SXWho{True{}, False{}, Wo.typed(F)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}, False{}}}, QWZ(xt, b, F)),
    Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.Mt{Tar.SXWho{True{}, False{}, Wo.typed(F)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}, False{}}}), Tar.m_turn(Tar.x_in(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}),
      RL66.SWGF(1, 1, 18, True{}, False{}, Wo.typed(F), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}),
      Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.x_in(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)),
        RL66.XINF(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F), RL66.HPF(Tar.w_empty(), [], F, fo, hd0)))))

def STZT(+xt: U32, +ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +F: String) -> Type:
  Sigma<&1, &1, {Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt)) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}, _ => XG3.GQ<True{}, b, CE2.plain(ms, 1024n), Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), U64.zero(), 0n>>

# lz5 XSTART_Z's result, I rewritten to b, after WHOZ
def STZ.k(+xt: U32, +ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +F: String,
    +e1: {Tar.m_steps(1n, L1.S0F(b, True{}, Wo.typed(F), xt)) == Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt},
    s: Sigma<&1, &1, List<&2, U32>, I => Sigma<&1, &1, {I == b : List<&2, U32>}, eI =>
       Sigma<&1, &1, {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), I, [], xt, [], [], []}) : Tar.Mt}, e => XG3.GQ<True{}, b, CE2.plain(ms, 1024n), Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), U64.zero(), 0n>>>>)
    -> STZT(xt, ms, b, F):
  match s:
    case (+I, s1):
      match s1:
        case (+eI, s2):
          match s2:
            case (+e, g):
              (RL36.STN(Nat.add(1n, 3n), 4n, L1.S0F(b, True{}, Wo.typed(F), xt), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), {==}, RL36.COMP(1n, 3n, L1.S0F(b, True{}, Wo.typed(F), xt), Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), L1.MS_ADD(1n, 3n, L1.S0F(b, True{}, Wo.typed(F), xt)), e1,
                Equal.trans(Tar.Mt, Tar.m_steps(3n, Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), I, [], xt, [], [], []}), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), e,
                  Equal.cong(List<&2, U32>, Tar.Mt, y => Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), y, [], xt, [], [], []}), I, b, eI)))), g)

def STZ.m(+xt: U32, +ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +gzv: Gz.Gzip<b, CE2.plain(ms, 1024n)>, +hms: {CE21.msok(ms) == True{} : Bool},
    +Tp: U64.U64, +hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool},
    +Tb: U64.U64, +hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool},
    +F: String, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool}, +hdk: {M.data_ok(b) == True{} : Bool},
    s: Sigma<&1, &1, Bool, mg => Sigma<&1, &1, {Gzf.is_gzip(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap()))))) == (Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), mg) : Array<U32> & Bool}, _ => {Bool.and(Bool.not(L2.mgz(b)), mg) == False{} : Bool}>>)
    -> STZT(xt, ms, b, F):
  match s:
    case (+mg, s1):
      match s1:
        case (+hm, +hx):
          +e1 = Equal.trans(Tar.Mt, Tar.m_steps(1n, L1.S0F(b, True{}, Wo.typed(F), xt)), Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})), Tar.m_turn(Tar.x_start(True{}, Tar.xs_new(False{}), False{}, Wo.typed(F)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}),
            Equal.cong(Tar.Mt, Tar.Mt, t => Tar.m_steps(1n, t), L1.S0F(b, True{}, Wo.typed(F), xt), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{True{}, False{}, Wo.typed(F)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), S0WZ(xt, b, F, fo, hd0)), WHOZ(xt, b, F, fo, hd0))
          STZ.k(xt, ms, b, F, e1, LZ5.XSTART_Z(True{}, mg, Tar.xs_new(False{}), False{}, Wo.typed(F), 0, LF12.W0F(F, b), [], b, [], xt, [], [], [], b,
            XG24.HZB(b, Tb, hTb), RL66.HSL(b, Tb, hTb), hm, {==}, CE2.plain(ms, 1024n), gzv, RL66.ES(b, XG24.HZB(b, Tb, hTb)), XG24.HZB(CE2.plain(ms, 1024n), Tp, hTp), FXB(F, b, fo, hd0, hdk)))

# the first window: xg6 GREF from the reader's first request
def LSTF(+xt: U32, +b: List<&2, U32>, +D: List<&2, U32>, +Bp: Nat, +F: String, +o: U64.U64) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, LZ21.Lz, q0 => Sigma<&1, &1, Rr.Gs, gs0 =>
  Sigma<&1, &1, XG4.SE(C, Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.m_turn(Tar.pl_go(LZ21.lf(q0), LZ21.lo(q0), Tar.AcWin{Tar.WHead{LZ21.lt(q0)}, Arr.AR.toArr(LZ21.lT(q0)), Tar.CGz{gs0, LZ21.ln(q0), LZ21.le(q0), Tar.afd()}}, LZ21.lx(q0), False{}), CE3.mwy(LZ21.lk(q0), LF12.ps0F(F, b), b, [], xt, [], [], []))), _ =>
  Sigma<&1, &1, LZ21.LGINV(q0, gs0, F, b, D, D, Bp), _ =>
  {Nat.is_lt(RL29.lw(Tar.xinner(Tar.fsize(b)), o), 2n+LZ21.lpot(q0)) == True{} : Bool}>>>>>

def LS2F(+xt: U32, +b: List<&2, U32>, +D: List<&2, U32>, +Bp: Nat, +F: String, +o: U64.U64,
    r: XG6.GRF(Tar.xinner(Tar.fsize(b)), o, Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), U64.zero(), 0n, True{}, Tar.afd(), Tar.xs_new(False{}), False{}, Tar.OqY{0}, LF12.ps0F(F, b), b, b, D, [], xt, [], [], []))
    -> LSTF(xt, b, D, Bp, F, o):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+T2, r4):
                  match r4:
                    case (+n2, r5):
                      match r5:
                        case (+e2b, r6):
                          match r6:
                            case (gs2, r7):
                              match r7:
                                case (+c2, r8):
                                  match r8:
                                    case (se, r9):
                                      match r9:
                                        case (g2, r10):
                                          match r10:
                                            case (+hp, +hc):
                                              (C, (LZ21.Lz{f2, o2, T2, 0, n2, U64.zero(), e2b, c2, Tar.xs_new(False{}), 0}, (gs2,
                                                (se,
                                                ((g2, (XG17.DR0(D), ((0n, {==}), ((0n, {==}), ({==}, ({==}, ({==}, {==}))))))),
                                                  XG17.POT(RL29.lw(Tar.xinner(Tar.fsize(b)), o), RL29.lw(f2, o2), c2, hp))))))

def LS1F(+xt: U32, +b: List<&2, U32>, +D: List<&2, U32>, +Bp: Nat, +F: String, +o: U64.U64, +gzv: Gz.Gzip<b, D>, +hz: {Nat.is_lt(Pk.lenn(b), U64.up(64n, 1n)) == True{} : Bool},
    +hL: {Nat.is_lt(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(D)), 2n), RL29.lw(Tar.xinner(Tar.fsize(b)), o)) == True{} : Bool},
    g: XG3.GQ<True{}, b, D, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), U64.zero(), 0n>) -> LSTF(xt, b, D, Bp, F, o):
  LS2F(xt, b, D, Bp, F, o,
    XG6.GREF(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(D)), 2n), Tar.xinner(Tar.fsize(b)), o, Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), U64.zero(), 0n, True{}, Tar.afd(), Tar.xs_new(False{}), False{}, Tar.OqY{0}, LF12.ps0F(F, b), b, b, D, [], xt, [], [], [],
      gzv, hz, {==}, {==}, g, Nt.le.addr(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(D)), 2n), 0n), hL))

def RR(xs: List<&2, Fs.Xe>, +a: List<&2, Fs.Xe>) -> {List.reverse(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, xs, a)) == List.reverse.go(&2, Fs.Xe, a, xs) : List<&2, Fs.Xe>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      RR(t, Con{x, a})

# the run's end: run_list's log
def LENDZ(+xt: U32, +ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +F: String, +o: U64.U64, +e4: {Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt)) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}, +Cs: Nat, +q0: LZ21.Lz, -gs0: Rr.Gs,
    se: XG4.SE(Cs, Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.m_turn(Tar.pl_go(LZ21.lf(q0), LZ21.lo(q0), Tar.AcWin{Tar.WHead{LZ21.lt(q0)}, Arr.AR.toArr(LZ21.lT(q0)), Tar.CGz{gs0, LZ21.ln(q0), LZ21.le(q0), Tar.afd()}}, LZ21.lx(q0), False{}), CE3.mwy(LZ21.lk(q0), LF12.ps0F(F, b), b, [], xt, [], [], []))), r: LZ21.LGRT(ms, q0, gs0, [], F, b, [], xt, [], []))
    -> {Tar.run_list(b, True{}, Wo.typed(F), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  match r:
    case (+Cr, r1):
      match r1:
        case (+k2, s):
          match s:
            case (st, +er):
              +eR = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(Cs, Cr), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})), Tar.m_steps(Cr, Tar.m_turn(Tar.pl_go(LZ21.lf(q0), LZ21.lo(q0), Tar.AcWin{Tar.WHead{LZ21.lt(q0)}, Arr.AR.toArr(LZ21.lT(q0)), Tar.CGz{gs0, LZ21.ln(q0), LZ21.le(q0), Tar.afd()}}, LZ21.lx(q0), False{}), CE3.mwy(LZ21.lk(q0), LF12.ps0F(F, b), b, [], xt, [], [], []))), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(F, b), b, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}}, se(Cr), er)
              +eS = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(4n, Nat.add(Cs, Cr)), L1.S0F(b, True{}, Wo.typed(F), xt)), Tar.m_steps(Nat.add(Cs, Cr), Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt))), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(F, b), b, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}},
                L1.MS_ADD(4n, Nat.add(Cs, Cr), L1.S0F(b, True{}, Wo.typed(F), xt)),
                Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(Cs, Cr), Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt))), Tar.m_steps(Nat.add(Cs, Cr), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []})), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(F, b), b, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}},
                  Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(Nat.add(Cs, Cr), y), Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt)), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), e4), eR))
              Equal.trans(List<&2, Fs.Xe>, Tar.run_list(b, True{}, Wo.typed(F), xt), Tar.mt_log(Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(F, b), b, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}}), CE2.rdall(ms),
                L1.LISTF(b, True{}, Wo.typed(F), xt, Nat.add(4n, Nat.add(Cs, Cr)), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(F, b), b, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}}, eS, {==}), RR(CE2.rdall(ms), []))

def WALKZ.s(+xt: U32, +ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +F: String, +o: U64.U64, +gzv: Gz.Gzip<b, CE2.plain(ms, 1024n)>,
    +Tp: U64.U64, +hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool},
    +Tb: U64.U64, +hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool},
    +cs: List<&2, Nat>, +Bp: Nat, H: LZ21.LGHYP(ms, cs, 1024n, Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), Bp, F, b, CE2.plain(ms, 1024n), [], xt, [], []),
    +hf0: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(b)), o)) == True{} : Bool},
    +e4: {Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt)) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}, st: LSTF(xt, b, CE2.plain(ms, 1024n), Bp, F, o))
    -> {Tar.run_list(b, True{}, Wo.typed(F), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  match st:
    case (+Cs, s2):
      match s2:
        case (+q0, s3):
          match s3:
            case (gs0, s4):
              match s4:
                case (se, s5):
                  match s5:
                    case (i, +hp):
                      LENDZ(xt, ms, b, F, o, e4, Cs, q0, gs0, se,
                        LZ21.LGRUN(ms, cs, 1024n, Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), Bp, F, b, CE2.plain(ms, 1024n), [], xt, [], [], q0, gs0, [], H,
                          LZ21.LGES_P(512n, Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), Bp, F, b, CE2.plain(ms, 1024n), [], xt, [], [], {==}, gzv, XG24.HZB(b, Tb, hTb), XG24.HI(CE2.plain(ms, 1024n), Tp, hTp)),
                          i, XG24.F2P(RL53.fs(cs, Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(b)), o), LZ21.lpot(q0), hf0, hp)))

# xf23's first look with the end offset o = u64_max() kept a variable (the walk
# never meets xinner(fsize b) at a closed offset)
def ZLE(+xt: U32, +b: List<&2, U32>, +F: String, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> {Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}:
  %Equal.sym(U64.U64, o, Tar.u64_max(), ho) : {Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) == Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), _, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}) : Tar.Mt}
  {==}

def WALKZ.r(+xt: U32, +ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +F: String, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +gzv: Gz.Gzip<b, CE2.plain(ms, 1024n)>,
    +Tp: U64.U64, +hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool},
    +Tb: U64.U64, +hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool},
    s0: STZT(xt, ms, b, F),
    r: Sigma<&1, &1, List<&2, Nat>, cs => Sigma<&1, &1, Nat, Bp =>
    Sigma<&1, &1, LZ21.LGHYP(ms, cs, 1024n, Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), Bp, F, b, CE2.plain(ms, 1024n), [], xt, [], []), H =>
    {Nat.is_lt(2n+RL53.fs(cs, Nat.add(Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(b)), o)) == True{} : Bool}>>>)
    -> {Tar.run_list(b, True{}, Wo.typed(F), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  match s0:
    case (+e4, g):
      match r:
        case (+cs, r1):
          match r1:
            case (+Bp, r2):
              match r2:
                case (H, +hf0):
                  WALKZ.s(xt, ms, b, F, o, gzv, Tp, hTp, Tb, hTb, cs, Bp, H, hf0,
                    Equal.trans(Tar.Mt, Tar.m_steps(4n, L1.S0F(b, True{}, Wo.typed(F), xt)), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(b)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(b, U32.to_nat(U64.clamp(Tar.fsize(b), Tar.wcap())))), U64.clamp(Tar.fsize(b), Tar.wcap()), Tar.fsize(b), 1048576), Tar.afd()}, Tar.xs_new(False{}), False{}), Tar.Mw{Tar.OqY{0}, LF12.ps0F(F, b), b, [], xt, [], [], []}), e4, ZLE(xt, b, F, o, ho)),
                    LS1F(xt, b, CE2.plain(ms, 1024n), Bp, F, o, gzv, XG24.HZB(b, Tb, hTb),
                      XG24.HLZ(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), {==}, cs, RL29.lw(Tar.xinner(Tar.fsize(b)), o), hf0), g))

# Exported: tar t -z of the archive file, from the per-member streamed heads
def LZ_GZP(+xt: U32, px: LZ35.PXZA(xt)) -> LGZF(xt):
  ms => b => v => hms => Tp => hTp => Tb => hTb => F => fo => hd0 => hdk =>
    WALKZ.r(xt, ms, b, F, Tar.u64_max(), {==}, v, Tp, hTp, Tb, hTb,
      STZ.m(xt, ms, b, v, hms, Tp, hTp, Tb, hTb, F, fo, hd0, hdk, RL69.HMW(b)),
      LZ35.LGHYPSP(xt, px)(ms, F, b, v, hms, Tp, hTp, Tb, hTb, Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), {==}, Tar.u64_max(), {==}))
