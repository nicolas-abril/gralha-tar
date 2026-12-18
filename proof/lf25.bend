# tar t of an archive FILE, part 25: the start and LS_FILEP.
#   S0W   run_list's first state over arch_put(w_empty(), typed(f), P) is
#         the state over lf12 W0F(f, P) (wr4 APW).
#   WHO1  one step: QWho under OqY{0} (uid 1), then x_in == x_start (rl66
#         XINF: f is not "-").
#   FXT   the file holds P there (rl68 FX0 at w_empty(), no roots; rl66 XSPF).
#   STARTF  four steps from run_list's first state to lf13 lookF at lf24b
#         LQ0F(P, u64_max()): WHO1, then lf5 XSTART at OqY{0} (open, fstat, first read).
#   LENDF the run's end: lf13 RT gives run_list's log (ls1 LISTF).
#   PLSBF / PLSF(xt): tar t over plain(ms, z) in the archive file f lists
#         rdall(ms) (z == 1024 + e; ls24's members, ls28's fuel).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ../hdr.bend as Hs
import ./cl11.bend as C11
import ./rl29.bend as RL29
import ./rl36.bend as RL36
import ./rl40.bend as RL40
import ./rl66.bend as RL66
import ./rl68.bend as RL68
import ./rl69.bend as RL69
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ce21.bend as CE21
import ./cl33.bend as CL33
import ./ls1.bend as L1
import ./ls2.bend as L2
import ./ls11.bend as L11
import ./ls13.bend as L13
import ./wr.bend as WR
import ./ls22.bend as LS22
import ./ls24b.bend as L24B
import ./wr4.bend as WR4
import ./xf5.bend as XF5
import ./xf7.bend as XF7
import ./xf8.bend as XF8
import ./xf11.bend as XF11
import ./lf5.bend as LF5
import ./lf12.bend as LF12
import ./lf13.bend as LF13
import ./lf24b.bend as LF24B
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def S0W(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {L1.S0F(CE2.plain(ms, z), False{}, Wo.typed(f), xt) == Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}) : Tar.Mt}:
  Equal.cong(Fs.World, Tar.Mt, W => Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.mw_new(Tar.OqY{0}, W, CE2.plain(ms, z), xt)),
    Tar.arch_put(Tar.w_empty(), Wo.typed(f), CE2.plain(ms, z)), LF12.W0F(f, CE2.plain(ms, z)), WR4.APW(Tar.w_empty(), [], f, CE2.plain(ms, z), fo, hd0))

def QW1(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +f: String) -> {Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}) == Tar.Mt{Tar.SXWho{False{}, False{}, Wo.typed(f)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}, False{}}} : Tar.Mt}:
  {==}

def WHO1(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []})) == Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []})), Tar.m_steps(1n, Tar.Mt{Tar.SXWho{False{}, False{}, Wo.typed(f)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}, False{}}}), Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}),
    Equal.cong(Tar.Mt, Tar.Mt, t => Tar.m_steps(1n, t), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}), Tar.Mt{Tar.SXWho{False{}, False{}, Wo.typed(f)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}, False{}}}, QW1(xt, ms, z, f)),
    Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.Mt{Tar.SXWho{False{}, False{}, Wo.typed(f)}, Tar.Mr{Tar.AWho{1, 1, 18}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}, False{}}}), Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}), Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}),
      RL66.SWGF(1, 1, 18, False{}, False{}, Wo.typed(f), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}),
      Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}), Tar.x_in(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)),
        RL66.XINF(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f), RL66.HPF(Tar.w_empty(), [], f, fo, hd0)))))

def RT0() -> {Wo.rt_ok(Tar.w_empty(), []) == True{} : Bool}:
  {==}

def FXT.k(+ms: List<&2, CE1.Mm>, +z: Nat, +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    s: Sigma<&1, &1, Nat, iF => XF8.FX(M.Ps{Wo.clear(C11.W1(Tar.w_empty(), f, M.new_meta(Tar.w_empty(), 438), CE2.plain(ms, z)), []), [M.FdNone{}]}, f, iF, CE2.plain(ms, z))>)
    -> {Tar.file_is(Tar.wfile(LF12.W0F(f, CE2.plain(ms, z)), Hs.utf8(Wo.typed(f))), CE2.plain(ms, z)) == True{} : Bool}:
  match s:
    case (+iF, fx):
      RL66.XSPF(Tar.w_empty(), [], f, ms, z, iF, fo, hd0, fx)

def FXT(+ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool}, +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.file_is(Tar.wfile(LF12.W0F(f, CE2.plain(ms, z)), Hs.utf8(Wo.typed(f))), CE2.plain(ms, z)) == True{} : Bool}:
  FXT.k(ms, z, f, fo, hd0, RL68.FX0(Tar.w_empty(), [], f, CE2.plain(ms, z), RT0(), fo, hd0, CL33.DOK(ms, z, hms)))

# lf5 XSTART's result, I rewritten to P
def XST.k(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +f: String,
    s: Sigma<&1, &1, List<&2, U32>, I => Sigma<&1, &1, {I == CE2.plain(ms, z) : List<&2, U32>}, eI =>
       Sigma<&1, &1, {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, M.Ps{LF12.W0F(f, CE2.plain(ms, z)), []}, CE2.plain(ms, z), [], xt, [], [], []})) == XF11.LOOK0(Tar.xs_new(False{}), False{}, Tar.afd(), Tar.OqY{0}, M.Ps{LF12.W0F(f, CE2.plain(ms, z)), []}, I, [], xt, [], [], [], CE2.plain(ms, z)) : Tar.Mt}, e => XF7.WJF(XF5.t1(CE2.plain(ms, z), U32.to_nat(U64.clamp(Tar.fsize(CE2.plain(ms, z)), Tar.wcap()))), 0, U64.clamp(Tar.fsize(CE2.plain(ms, z)), Tar.wcap()), U64.zero(), Tar.fsize(CE2.plain(ms, z)), CE2.plain(ms, z), CE2.plain(ms, z))>>>)
    -> {Tar.m_steps(3n, Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, M.Ps{LF12.W0F(f, CE2.plain(ms, z)), []}, CE2.plain(ms, z), [], xt, [], [], []})) == LF13.lookF(LF24B.LQ0F(CE2.plain(ms, z), Tar.u64_max()), f, CE2.plain(ms, z), Tar.afd(), CE2.plain(ms, z), [], xt, [], [], []) : Tar.Mt}:
  match s:
    case (+I, s1):
      match s1:
        case (+eI, s2):
          match s2:
            case (+e, j):
              Equal.trans(Tar.Mt, Tar.m_steps(3n, Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, M.Ps{LF12.W0F(f, CE2.plain(ms, z)), []}, CE2.plain(ms, z), [], xt, [], [], []})), XF11.LOOK0(Tar.xs_new(False{}), False{}, Tar.afd(), Tar.OqY{0}, M.Ps{LF12.W0F(f, CE2.plain(ms, z)), []}, I, [], xt, [], [], [], CE2.plain(ms, z)), LF13.lookF(LF24B.LQ0F(CE2.plain(ms, z), Tar.u64_max()), f, CE2.plain(ms, z), Tar.afd(), CE2.plain(ms, z), [], xt, [], [], []), e,
                Equal.cong(List<&2, U32>, Tar.Mt, y => XF11.LOOK0(Tar.xs_new(False{}), False{}, Tar.afd(), Tar.OqY{0}, M.Ps{LF12.W0F(f, CE2.plain(ms, z)), []}, y, [], xt, [], [], [], CE2.plain(ms, z)), I, CE2.plain(ms, z), eI))

# four steps from run_list's first state to lf13's first look
def STARTF(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat}, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.m_steps(4n, L1.S0F(CE2.plain(ms, z), False{}, Wo.typed(f), xt)) == LF13.lookF(LF24B.LQ0F(CE2.plain(ms, z), Tar.u64_max()), f, CE2.plain(ms, z), Tar.afd(), CE2.plain(ms, z), [], xt, [], [], []) : Tar.Mt}:
  +hm = RL66.HMP(CE2.plain(ms, z), RL69.HMW(CE2.plain(ms, z)), LS22.MGZ(ms, z, e, hz, hms))
  +x3 = XST.k(xt, ms, z, f, LF5.XSTART(Tar.xs_new(False{}), False{}, Wo.typed(f), 0, LF12.W0F(f, CE2.plain(ms, z)), [], CE2.plain(ms, z), [], xt, [], [], [], CE2.plain(ms, z),
    FXT(ms, z, hms, f, fo, hd0), RL66.HLB(CE2.plain(ms, z), T, hT), hm, RL66.HSL(CE2.plain(ms, z), T, hT), LS22.H8P(ms, z, hms)))
  +e1 = Equal.trans(Tar.Mt, Tar.m_steps(1n, L1.S0F(CE2.plain(ms, z), False{}, Wo.typed(f), xt)), Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []})), Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}),
    Equal.cong(Tar.Mt, Tar.Mt, t => Tar.m_steps(1n, t), L1.S0F(CE2.plain(ms, z), False{}, Wo.typed(f), xt), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{False{}, False{}, Wo.typed(f)}}, Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}), S0W(xt, ms, z, f, fo, hd0)), WHO1(xt, ms, z, f, fo, hd0))
  RL36.COMP(1n, 3n, L1.S0F(CE2.plain(ms, z), False{}, Wo.typed(f), xt), Tar.m_turn(Tar.x_start(False{}, Tar.xs_new(False{}), False{}, Wo.typed(f)), Tar.Mw{Tar.OqY{0}, LF12.ps0F(f, CE2.plain(ms, z)), CE2.plain(ms, z), [], xt, [], [], []}), LF13.lookF(LF24B.LQ0F(CE2.plain(ms, z), Tar.u64_max()), f, CE2.plain(ms, z), Tar.afd(), CE2.plain(ms, z), [], xt, [], [], []), L1.MS_ADD(1n, 3n, L1.S0F(CE2.plain(ms, z), False{}, Wo.typed(f), xt)), e1, x3)

def RR(xs: List<&2, Fs.Xe>, +a: List<&2, Fs.Xe>) -> {List.reverse(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, xs, a)) == List.reverse.go(&2, Fs.Xe, a, xs) : List<&2, Fs.Xe>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      RR(t, Con{x, a})

# the run's end: run_list's log
def LENDF(+xt: U32, +ms: List<&2, CE1.Mm>, +P: List<&2, U32>, +f: String,
    +e0: {Tar.m_steps(4n, L1.S0F(P, False{}, Wo.typed(f), xt)) == LF13.lookF(LF24B.LQ0F(P, Tar.u64_max()), f, P, Tar.afd(), P, [], xt, [], [], []) : Tar.Mt},
    r: WR.RT(WR.RsF{f, P, Tar.afd()}, ms, LF24B.LQ0F(P, Tar.u64_max()), [], P, [], xt, [], []))
    -> {Tar.run_list(P, False{}, Wo.typed(f), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  match r:
    case (+C, r1):
      match r1:
        case (+k2, s):
          match s:
            case (st, +e2):
              +eS = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(4n, C), L1.S0F(P, False{}, Wo.typed(f), xt)), Tar.m_steps(C, Tar.m_steps(4n, L1.S0F(P, False{}, Wo.typed(f), xt))), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(f, P), P, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}},
                L1.MS_ADD(4n, C, L1.S0F(P, False{}, Wo.typed(f), xt)),
                Equal.trans(Tar.Mt, Tar.m_steps(C, Tar.m_steps(4n, L1.S0F(P, False{}, Wo.typed(f), xt))), Tar.m_steps(C, LF13.lookF(LF24B.LQ0F(P, Tar.u64_max()), f, P, Tar.afd(), P, [], xt, [], [], [])), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(f, P), P, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}},
                  Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C, y), Tar.m_steps(4n, L1.S0F(P, False{}, Wo.typed(f), xt)), LF13.lookF(LF24B.LQ0F(P, Tar.u64_max()), f, P, Tar.afd(), P, [], xt, [], [], []), e0), e2))
              Equal.trans(List<&2, Fs.Xe>, Tar.run_list(P, False{}, Wo.typed(f), xt), Tar.mt_log(Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(f, P), P, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}}), CE2.rdall(ms),
                L1.LISTF(P, False{}, Wo.typed(f), xt, Nat.add(4n, C), Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k2, LF12.ps0F(f, P), P, [], xt, [], [], List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), [])), True{}}}, eS, {==}),
                RR(CE2.rdall(ms), []))

# tar t of the archive file f at z == 512 + e2z
def PLSBF(+xt: U32, +ms: List<&2, CE1.Mm>, +e2z: Nat, +e: Nat, +hz: {Nat.add(512n, e2z) == Nat.add(U32.to_nat(1024), e) : Nat}, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, Nat.add(512n, e2z))), 1n+U64.to_nat(T)) == True{} : Bool},
    +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.run_list(CE2.plain(ms, Nat.add(512n, e2z)), False{}, Wo.typed(f), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  LENDF(xt, ms, CE2.plain(ms, Nat.add(512n, e2z)), f, STARTF(xt, ms, Nat.add(512n, e2z), e, hz, hms, T, hT, f, fo, hd0),
    LF24B.RUNPF(xt, ms, e2z, hms, f, Tar.afd(), RL66.HSL(CE2.plain(ms, Nat.add(512n, e2z)), T, hT), LS22.H8P(ms, Nat.add(512n, e2z), hms), T, hT, Tar.u64_max(), {==}))

# CL27's PLS for the archive file f (f /= "-", Wo.in_ok at the empty world)
def PLSF(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+T: U64.U64 -> @+hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool} ->
  @+e: Nat -> @+hz: {z == Nat.add(U32.to_nat(1024), e) : Nat} ->
  @+f: String -> @+fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool} -> @+hd0: {String.eq(f, "-") == False{} : Bool} ->
  {Tar.run_list(CE2.plain(ms, z), False{}, Wo.typed(f), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}

def E1024(+e: Nat) -> {Nat.add(U32.to_nat(1024), e) == Nat.add(512n, Nat.add(512n, e)) : Nat}:
  {==}

def HTV(+ms: List<&2, CE1.Mm>, +z: Nat, +z2: Nat, +ez: {z == z2 : Nat}, +T: U64.U64, +h: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(CE2.plain(ms, z2)), 1n+U64.to_nat(T)) == True{} : Bool}:
  %ez : {Nat.is_lt(Pk.lenn(CE2.plain(ms, _)), 1n+U64.to_nat(T)) == True{} : Bool}
  h

def LSQF(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat},
    +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool})
    -> {Tar.run_list(CE2.plain(ms, z), False{}, Wo.typed(f), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  +ez = Equal.trans(Nat, z, Nat.add(U32.to_nat(1024), e), Nat.add(512n, Nat.add(512n, e)), hz, E1024(e))
  %Equal.sym(Nat, z, Nat.add(512n, Nat.add(512n, e)), ez) : {Tar.run_list(CE2.plain(ms, _), False{}, Wo.typed(f), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}
  PLSBF(xt, ms, Nat.add(512n, e), e, Equal.sym(Nat, Nat.add(U32.to_nat(1024), e), Nat.add(512n, Nat.add(512n, e)), E1024(e)), hms, T, HTV(ms, z, Nat.add(512n, Nat.add(512n, e)), ez, T, hT), f, fo, hd0)

def LS_FILEP(+xt: U32) -> PLSF(xt):
  ms => z => hms => T => hT => e => hz => f => fo => hd0 => LSQF(xt, ms, z, hms, T, hT, e, hz, f, fo, hd0)
