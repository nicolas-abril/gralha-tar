# bridge-xfile, layer 28: rl66's XRFZ, the gzip'd archive file's walk, from
# xg17 XGS at xf23's first look, then xg15 GRUN over the member
# steps (a typed parameter) and xg16 GES_P at the end (rl59 XRUN_MK's twin
# for the gz file; xf25 XRFP_MK is the plain twin).
#   Bm(B, P) = |B| + |P| + 2 and AZ(B, P) = (Bm + Bm) + (1 + Bm): xg16's
#     window bound and per-member slack A.
#   GHYPSZ(xt): for every XRFZ context, U = 2^32, o == u64_max() (o a
#     variable): costs cs, xg15 GHYP(ms, cs, 1024, U, AZ, fr(C), True, afd(), v,
#     B, B, plain(ms, 1024), [], xt) and 2 + fs(cs, AZ + 8) < lw(xinner(
#     fsize B), o), B = run_create(w, roots, True, level, threads), C =
#     clear(W1(w, f, new_meta(w, 438), B), roots) (rl79 frame F0 = fr(C)).
#   XRFZ_MK(xt, hy: GHYPSZ(xt)) : RL66.XRFZ(xt).
# The start: XGS with kb = True, ip = afd() (the archive's descriptor; it is
# not in_fd(), by computation), inp = B (the archive's bytes as of its
# open), gfx := (iF, f, FX) from rl68 FX0; GINV's X = X0(C).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../small.bend as SM
import ../world.bend as Wo
import ./xf5.bend as XF5
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./cl11.bend as C11
import ./cl13.bend as C13
import ./cl27.bend as CL27
import ./fsm1.bend as F1
import ./fsm39.bend as F39
import ./rl13.bend as RL13
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl53.bend as RL53
import ./rl60.bend as RL60
import ./rl62.bend as RL62
import ./rl79.bend as RL79
import ./rl64.bend as RL64
import ./rl66.bend as RL66
import ./rl68.bend as RL68
import ./xg6.bend as XG6
import ./xf8.bend as XF8
import ./xf14.bend as XF14
import ./xf23.bend as XF23
import ./cl12.bend as C12
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg15.bend as XG15
import ./xg16.bend as XG16
import ./xg17.bend as XG17
import ../../bend2-libs/gzip-frame/SPEC.bend as GS
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ./rl4.bend as RL4
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def Bm(+B: List<&2, U32>, +P: List<&2, U32>) -> Nat:
  Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(P)), 2n)

def AZ(+B: List<&2, U32>, +P: List<&2, U32>) -> Nat:
  Nat.add(Nat.add(Bm(B, P), Bm(B, P)), 1n+Bm(B, P))

# the member steps over the gz file, for every member list, with their fuel
def GHYPSZ(+xt: U32) -> Type:
  @+w: Fs.World -> @+roots: List<&2, String> -> @+level: U32 -> @+threads: U32 -> @+f: String -> @+v: Bool -> @+ok: {Wo.rt_ok(w, roots) == True{} : Bool} -> @+sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} -> @+fo: {Wo.in_ok(w, roots, f) == True{} : Bool} -> @+hd0: {String.eq(f, "-") == False{} : Bool} ->
  @+alive: {Tar.create_died(w, roots, True{}, level, threads) == False{} : Bool} ->
  @+ms: List<&2, CE1.Mm> -> RL64.CENF(w, roots, ms, 1024n,
    @+gzv: GS.Gzip<Tar.run_create(w, roots, True{}, level, threads), CE2.plain(ms, 1024n)> ->
    @+T2: U64.U64 -> @+hT2: {Nat.is_lt(Pk.lenn(Tar.run_create(w, roots, True{}, level, threads)), 1n+U64.to_nat(T2)) == True{} : Bool} ->
    @+hdk: {M.data_ok(Tar.run_create(w, roots, True{}, level, threads)) == True{} : Bool} ->
    @+U: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} ->
    Sigma<&1, &1, List<&2, Nat>, cs =>
    Sigma<&1, &1, XG15.GHYP(ms, cs, 1024n, U, AZ(Tar.run_create(w, roots, True{}, level, threads), CE2.plain(ms, 1024n)), RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, True{}, level, threads)), roots)), True{}, Tar.afd(), v, Tar.run_create(w, roots, True{}, level, threads), Tar.run_create(w, roots, True{}, level, threads), CE2.plain(ms, 1024n), [], xt), H =>
      {Nat.is_lt(2n+RL53.fs(cs, Nat.add(AZ(Tar.run_create(w, roots, True{}, level, threads), CE2.plain(ms, 1024n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(Tar.run_create(w, roots, True{}, level, threads))), o)) == True{} : Bool}>>)

# xf25's start helpers (copied: importing xf25 costs its whole check)
def RTW(+w: Fs.World, +roots: List<&2, String>, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +B: List<&2, U32>, +hdk: {M.data_ok(B) == True{} : Bool})
    -> {M.rt_ok(C11.W1(w, f, M.new_meta(w, 438), B), roots) == True{} : Bool}:
  C12.RT(w, roots, f, M.new_meta(w, 438), B, ok, CL27.HCF(w, roots, f, hd0, fo), CL27.HFF(w, roots, f, hd0, fo), C13.MNEW(w, 438), hdk)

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

def XFDG(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat, +h: {SM.xsmall_b(w, roots, B32, B40, B64) == True{} : Bool})
    -> {Nat.is_lt(SM.xfd(M.entries(w, roots)), B32) == True{} : Bool}:
  Arr.BP.and.r(SM.small_b(w, roots, B32, B40, B64), Nat.is_lt(SM.xfd(M.entries(w, roots)), B32), h)

# Fuel
# ----

# Bm <= AZ <= AZ + 8 <= fs(cs, AZ + 8)
def BMF(+B: List<&2, U32>, +P: List<&2, U32>, +cs: List<&2, Nat>) -> {Nat.is_lt(Bm(B, P), 1n+RL53.fs(cs, Nat.add(AZ(B, P), 8n))) == True{} : Bool}:
  +b = Bm(B, P)
  +A = AZ(B, P)
  +h1 = Nt.le.trans(b, Nat.add(b, b), A, Nt.le.addr(b, b), Nt.le.addr(Nat.add(b, b), 1n+b))
  +h2 = Nt.le.trans(b, A, Nat.add(A, 8n), h1, Nt.le.addr(A, 8n))
  Nt.le.trans(b, Nat.add(A, 8n), RL53.fs(cs, Nat.add(A, 8n)), h2, XG15.FSE(cs, Nat.add(A, 8n)))

# XGS's window bound from the parameter's fuel
def HLZ(+B: List<&2, U32>, +P: List<&2, U32>, +cs: List<&2, Nat>, +L: Nat,
    +h: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(AZ(B, P), 8n)), L) == True{} : Bool}) -> {Nat.is_lt(Bm(B, P), L) == True{} : Bool}:
  +x = RL53.fs(cs, Nat.add(AZ(B, P), 8n))
  +h1 = Nt.le.trans(Bm(B, P), x, 1n+x, BMF(B, P, cs), Nt.le.addl(1n, x))
  +h2 = Nt.lt.le(L, 2n+x, 1n+L, h, Nt.le.addl(1n, L))
  Nt.lt.le2(Bm(B, P), 2n+x, L, h1, h2)

# GRUN's fuel: fs(cs, A + 8) + gqfc(q0) < gpot(q0), from gqfc(q0) == 0 and lw < 2 + gpot(q0)
def HFZ(+x: Nat, +L: Nat, +c: Nat, +g: Nat, +ec: {c == 0n : Nat}, +h: {Nat.is_lt(2n+x, L) == True{} : Bool}, +hl: {Nat.is_lt(L, 2n+g) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(x, c), g) == True{} : Bool}:
  +h1 : {Nat.is_lt(2n+x, 1n+g) == True{} : Bool} = Nt.lt.le(L, 2n+x, 1n+g, h, hl)
  +h2 = Nt.lt.addr(1n, x, g, h1)
  +ea = Equal.trans(Nat, x, Nat.add(x, 0n), Nat.add(x, c), Equal.sym(Nat, Nat.add(x, 0n), x, Arr.C4.Nat.add_zero(x)),
    Equal.cong(Nat, Nat, y => Nat.add(x, y), 0n, c, Equal.sym(Nat, c, 0n, ec)))
  RL53.RWLT(x, Nat.add(x, c), g, g, ea, {==}, h2)

# |z| < 2^64 from a U64 bound
def H64(+z: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(z), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(List.length(&2, U32, z), U64.up(64n, 1n)) == True{} : Bool}:
  +e = Equal.sym(Nat, List.length(&2, U32, z), Pk.lenn(z), RL64.LLN(z))
  RL53.RWLT(Pk.lenn(z), List.length(&2, U32, z), U64.up(64n, 1n), U64.up(64n, 1n), e, {==}, RL66.HLB(z, T, hT))

# The start's facts
# -----------------

# tameness at the start (xf25 TA0F with the gz archive's bytes)
def TA0Z(+w: Fs.World, +roots: List<&2, String>, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +ms: List<&2, CE1.Mm>, +B: List<&2, U32>, +hdk: {M.data_ok(B) == True{} : Bool},
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>})
    -> {F39.tame_all(CE2.rdall(ms), RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots))) == True{} : Bool}:
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er) : {F39.tame_all(_, RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots))) == True{} : Bool}
  XF14.XTAME(w, roots, f, M.new_meta(w, 438), B, ok, CL27.HCF(w, roots, f, hd0, fo), CL27.HFF(w, roots, f, hd0, fo), C13.MNEW(w, 438), hdk)

# the descriptor budget at the start, at q0 (gqfl(q0) == flen([FdNone]) == 1; xf25 FB0F's arithmetic)
def FBZ(+w: Fs.World, +roots: List<&2, String>, +ms: List<&2, CE1.Mm>, +C: Fs.World, +U: Nat, +q0: XG15.Gx,
    +el: {XG15.gqfl(q0) == M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})) : Nat},
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(XG15.gqfl(q0), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool}:
  +S = Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))
  +ea : {1n+SM.xfd_go(M.entries(w, roots)) == Nat.add(1n, S) : Nat} = Equal.cong(Nat, Nat, y => 1n+y, SM.xfd_go(M.entries(w, roots)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
    Equal.trans(Nat, SM.xfd_go(M.entries(w, roots)), SM.xfd_go(CE2.rdall(ms)), Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n),
      Equal.cong(List<&2, Fs.Xe>, Nat, l => SM.xfd_go(l), M.entries(w, roots), CE2.rdall(ms), Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er)),
      Equal.sym(Nat, Nat.add(SM.xfd_go(CE2.rdall(ms)), 0n), SM.xfd_go(CE2.rdall(ms)), Arr.C4.Nat.add_zero(SM.xfd_go(CE2.rdall(ms))))))
  +e1 : {1n == XG15.gqfl(q0) : Nat} = Equal.sym(Nat, XG15.gqfl(q0), M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})), el)
  +eb = Equal.trans(Nat, 1n+SM.xfd_go(M.entries(w, roots)), Nat.add(1n, S), Nat.add(XG15.gqfl(q0), S), ea,
    Equal.cong(Nat, Nat, y => Nat.add(y, S), 1n, XG15.gqfl(q0), e1))
  RL53.RWLT(1n+SM.xfd_go(M.entries(w, roots)), Nat.add(XG15.gqfl(q0), S), U, U, eb, {==}, hx)

def RXZ.k(+W: Fs.World, +roots: List<&2, String>,
    hug: Sigma<&1, &1, {M.acct_id(Fs.users(M.clear(W, roots)), "") == None{} : Maybe<&2, U32>}, _ => {M.acct_id(Fs.groups(M.clear(W, roots)), "") == None{} : Maybe<&2, U32>}>)
    -> RL4.RX(Tar.xs_new(U32.is_eq(Fs.euid(Wo.clear(W, roots)), 0)), M.Ps{Wo.clear(W, roots), [M.FdNone{}]}, RL62.X0(Wo.clear(W, roots))):
  match hug:
    case (+hu, +hg):
      ({==}, RL62.RXB(Wo.clear(W, roots), hu, hg))

# RX at the start (xf25 INV0F's)
def RXZ(+w: Fs.World, +roots: List<&2, String>, +f: String, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +fo: {Wo.in_ok(w, roots, f) == True{} : Bool},
    +hd0: {String.eq(f, "-") == False{} : Bool}, +B: List<&2, U32>, +hdk: {M.data_ok(B) == True{} : Bool})
    -> RL4.RX(Tar.xs_new(U32.is_eq(Fs.euid(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), 0)), M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), [M.FdNone{}]}, RL62.X0(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots))):
  +W = C11.W1(w, f, M.new_meta(w, 438), B)
  RXZ.k(W, roots, HUG.k(W, roots, RL64.RT_FS(W, roots, RTW(w, roots, f, ok, fo, hd0, B, hdk))))

# the file source and GINV's frame at the start, from FX (the archive's
# bytes are inp = B)
def GFX(+ps: M.Ps, +ip: U32, +B: List<&2, U32>, +iF: Nat, +F: String, fx: XF8.FX(ps, F, iF, B))
    -> Sigma<&1, &1, {XG6.fsrc(True{}, ps, ip, B) == Some{B} : Maybe<&2, List<&2, U32>>}, _ => XG15.gfx(True{}, ps, ip, B)>:
  ({==}, (iF, (F, fx)))

# the run's world as an RTM at outer fuel o
def RTZO(+xt: U32, +ms: List<&2, CE1.Mm>, +C: Fs.World, +v: Bool, +ip: U32, +B: List<&2, U32>, +o: U64.U64) -> Type:
  RL60.RTM(Tar.m_turn(Tar.pl_go(Tar.xinner(Tar.fsize(B)), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), ip}, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v), Tar.Mw{Tar.OqM{}, M.Ps{C, [M.FdNone{}]}, B, [], xt, RL62.TR3(C), [], []}), RL53.xw(CE2.rdall(ms), RL62.X0(C)))

# The walk
# --------

# XGST taken apart: GRUN from q0, then the start's SE (xg16 GLS)
def XRZ.r(+xt: U32, +ms: List<&2, CE1.Mm>, +cs: List<&2, Nat>, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +ip: U32, +v: Bool,
    +B: List<&2, U32>, +C: Fs.World, +f0: Nat, +o: U64.U64, -q: Rr.Gq,
    +gzv: GS.Gzip<B, CE2.plain(ms, 1024n)>, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hn: {U32.is_eq(ip, Tar.in_fd()) == Bool.not(True{}) : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    H: XG15.GHYP(ms, cs, 1024n, U, AZ(B, CE2.plain(ms, 1024n)), RL79.fr(C), True{}, ip, v, B, B, CE2.plain(ms, 1024n), [], xt),
    +ta: {F39.tame_all(CE2.rdall(ms), RL62.X0(C)) == True{} : Bool},
    fbq: @+q0: XG15.Gx -> @+el: {XG15.gqfl(q0) == M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})) : Nat} -> {Nat.is_lt(Nat.add(XG15.gqfl(q0), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool},
    +hf: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(AZ(B, CE2.plain(ms, 1024n)), 8n)), RL29.lw(f0, o)) == True{} : Bool},
    s: XG17.XGST(f0, o, q, True{}, ip, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v, M.Ps{C, [M.FdNone{}]}, B, B, CE2.plain(ms, 1024n), [], xt, RL62.TR3(C), [], [], RL62.X0(C)))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f0, o, Tar.AcRd{Tar.WHead{0}, q, ip}, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v), Tar.Mw{Tar.OqM{}, M.Ps{C, [M.FdNone{}]}, B, [], xt, RL62.TR3(C), [], []}), RL53.xw(CE2.rdall(ms), RL62.X0(C))):
  match s:
    case (+C0, s1):
      match s1:
        case (+q0, s2):
          match s2:
            case (gs0, s3):
              match s3:
                case (se, s4):
                  match s4:
                    case (i, s5):
                      match s5:
                        case (+hl, s6):
                          match s6:
                            case (+ec, +el):
                              +A = AZ(B, CE2.plain(ms, 1024n))
                              es : XG15.GES(1024n, U, A, True{}, ip, v, B, B, CE2.plain(ms, 1024n), [], xt) = XG16.GES_P(512n, U, eU, True{}, ip, v, B, B, CE2.plain(ms, 1024n), [], xt, A, {==}, gzv, hz, hn, hI)
                              +hf2 = HFZ(RL53.fs(cs, Nat.add(A, 8n)), RL29.lw(f0, o), XG15.gqfc(q0), XG15.gpot(q0), ec, hf, hl)
                              XG16.GLS(C0, Tar.m_turn(Tar.pl_go(f0, o, Tar.AcRd{Tar.WHead{0}, q, ip}, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v), Tar.Mw{Tar.OqM{}, M.Ps{C, [M.FdNone{}]}, B, [], xt, RL62.TR3(C), [], []}),
                                Tar.m_turn(Tar.pl_go(XG15.gf(q0), XG15.go(q0), Tar.AcWin{Tar.WHead{XG15.gt(q0)}, Arr.AR.toArr(XG15.gT(q0)), Tar.CGz{gs0, XG15.gn(q0), XG15.ge(q0), ip}}, XG15.gx(q0), v), Tar.Mw{Tar.OqM{}, XG15.gps(q0), B, [], xt, XG15.gtr(q0), XG15.gms(q0), XG15.glog(q0)}),
                                RL53.xw(CE2.rdall(ms), RL62.X0(C)), se,
                                XG15.GRUN(ms, cs, 1024n, U, A, RL79.fr(C), True{}, ip, v, B, B, CE2.plain(ms, 1024n), [], xt, q0, gs0, RL62.X0(C), H, es, i, ta, fbq(q0, el), hf2, {==}))

# the start: XGS, then XRZ.r
def XRZ.g(+xt: U32, +ms: List<&2, CE1.Mm>, +cs: List<&2, Nat>, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +ip: U32, +v: Bool,
    +B: List<&2, U32>, +C: Fs.World, +o: U64.U64,
    +gzv: GS.Gzip<B, CE2.plain(ms, 1024n)>, +hz: {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}, +hn: {U32.is_eq(ip, Tar.in_fd()) == Bool.not(True{}) : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, CE2.plain(ms, 1024n)), U64.up(64n, 1n)) == True{} : Bool},
    H: XG15.GHYP(ms, cs, 1024n, U, AZ(B, CE2.plain(ms, 1024n)), RL79.fr(C), True{}, ip, v, B, B, CE2.plain(ms, 1024n), [], xt),
    +ta: {F39.tame_all(CE2.rdall(ms), RL62.X0(C)) == True{} : Bool},
    fbq: @+q0: XG15.Gx -> @+el: {XG15.gqfl(q0) == M.flen(M.ps_fds(M.Ps{C, [M.FdNone{}]})) : Nat} -> {Nat.is_lt(Nat.add(XG15.gqfl(q0), Nat.add(SM.xfd_go(CE2.rdall(ms)), RL53.dresX(RL62.X0(C)))), U) == True{} : Bool},
    +hf: {Nat.is_lt(2n+RL53.fs(cs, Nat.add(AZ(B, CE2.plain(ms, 1024n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(B)), o)) == True{} : Bool},
    gp: Sigma<&1, &1, {XG6.fsrc(True{}, M.Ps{C, [M.FdNone{}]}, ip, B) == Some{B} : Maybe<&2, List<&2, U32>>}, _ => XG15.gfx(True{}, M.Ps{C, [M.FdNone{}]}, ip, B)>,
    rx: RL4.RX(Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), M.Ps{C, [M.FdNone{}]}, RL62.X0(C)),
    q: XG3.GQ<True{}, B, CE2.plain(ms, 1024n), Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), U64.zero(), 0n>)
    -> RTZO(xt, ms, C, v, ip, B, o):
  match gp:
    case (+hF, gx):
      +f0 = Tar.xinner(Tar.fsize(B))
      XRZ.r(xt, ms, cs, U, eU, ip, v, B, C, f0, o, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), gzv, hz, hn, hI, H, ta, fbq, hf,
        XG17.XGS(f0, o, Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), True{}, ip, Tar.xs_new(U32.is_eq(Fs.euid(C), 0)), v, M.Ps{C, [M.FdNone{}]}, B, B, CE2.plain(ms, 1024n), [], xt, RL62.TR3(C), [], [], RL62.X0(C), gzv, hz, hn, hF, rx, {==}, gx, q,
          HLZ(B, CE2.plain(ms, 1024n), cs, RL29.lw(f0, o), hf)))

def XRFZ_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool}, +B: List<&2, U32>,
    +gzv: GS.Gzip<B, CE2.plain(ms, 1024n)>,
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool},
    +hdk: {M.data_ok(B) == True{} : Bool},
    +iF: Nat, fx: XF8.FX(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), [M.FdNone{}]}, f, iF, B),
    q: XG3.GQ<True{}, B, CE2.plain(ms, 1024n), Tar.gz_start(Arr.AR.toArr(XF5.t1(B, U32.to_nat(U64.clamp(Tar.fsize(B), Tar.wcap())))), U64.clamp(Tar.fsize(B), Tar.wcap()), Tar.fsize(B), 1048576), U64.zero(), 0n>,
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hx: {Nat.is_lt(SM.xfd(M.entries(w, roots)), U) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64},
    r: Sigma<&1, &1, List<&2, Nat>, cs =>
      Sigma<&1, &1, XG15.GHYP(ms, cs, 1024n, U, AZ(B, CE2.plain(ms, 1024n)), RL79.fr(Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)), True{}, Tar.afd(), v, B, B, CE2.plain(ms, 1024n), [], xt), H =>
      {Nat.is_lt(2n+RL53.fs(cs, Nat.add(AZ(B, CE2.plain(ms, 1024n)), 8n)), RL29.lw(Tar.xinner(Tar.fsize(B)), o)) == True{} : Bool}>>)
    -> RL66.RTZ(xt, ms, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), v, Wo.typed(f), B):
  match r:
    case (+cs, r1):
      match r1:
        case (H, +hf0):
          +P = CE2.plain(ms, 1024n)
          +C = Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots)
          +ip = Tar.afd()
          +ps : M.Ps = M.Ps{C, [M.FdNone{}]}
          +hz = RL66.HLB(B, T2, hT2)
          %ho : RTZO(xt, ms, C, v, ip, B, _)
          XRZ.g(xt, ms, cs, U, eU, ip, v, B, C, o, gzv, hz, {==}, H64(P, T, hT), H,
            TA0Z(w, roots, f, ok, fo, hd0, ms, B, hdk, er),
            q0 => el => FBZ(w, roots, ms, C, U, q0, el, er, hx),
            hf0,
            GFX(ps, ip, B, iF, f, fx),
            RXZ(w, roots, f, ok, fo, hd0, B, hdk),
            q)

# the archive's frame at the start (rl68 FX0)
def XRFZ_MK.f(+xt: U32, hy: GHYPSZ(xt), +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, +f: String, +v: Bool, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +fo: {Wo.in_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool}, +alive: {Tar.create_died(w, roots, True{}, level, threads) == False{} : Bool},
    +ms: List<&2, CE1.Mm>, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {1024n == Nat.add(U32.to_nat(1024), e) : Nat},
    +gzv: GS.Gzip<Tar.run_create(w, roots, True{}, level, threads), CE2.plain(ms, 1024n)>,
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(Tar.run_create(w, roots, True{}, level, threads)), 1n+U64.to_nat(T2)) == True{} : Bool},
    +hdk: {M.data_ok(Tar.run_create(w, roots, True{}, level, threads)) == True{} : Bool},
    q: XG3.GQ<True{}, Tar.run_create(w, roots, True{}, level, threads), CE2.plain(ms, 1024n), Tar.gz_start(Arr.AR.toArr(XF5.t1(Tar.run_create(w, roots, True{}, level, threads), U32.to_nat(U64.clamp(Tar.fsize(Tar.run_create(w, roots, True{}, level, threads)), Tar.wcap())))), U64.clamp(Tar.fsize(Tar.run_create(w, roots, True{}, level, threads)), Tar.wcap()), Tar.fsize(Tar.run_create(w, roots, True{}, level, threads)), 1048576), U64.zero(), 0n>,
    s0: Sigma<&1, &1, Nat, iF => XF8.FX(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, True{}, level, threads)), roots), [M.FdNone{}]}, f, iF, Tar.run_create(w, roots, True{}, level, threads))>)
    -> RL66.RTZ(xt, ms, Wo.clear(C11.W1(w, f, M.new_meta(w, 438), Tar.run_create(w, roots, True{}, level, threads)), roots), v, Wo.typed(f), Tar.run_create(w, roots, True{}, level, threads)):
  match s0:
    case (+iF, fx):
      XRFZ_MK.k(xt, w, roots, f, v, ok, fo, hd0, ms, er, T, hT, Tar.run_create(w, roots, True{}, level, threads), gzv, T2, hT2, hdk, iF, fx, q, U64.up(32n, 1n), {==},
        XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm), Tar.u64_max(), {==},
        hy(w, roots, level, threads, f, v, ok, sm, fo, hd0, alive, ms, hok, er, T, hT, e, hz, gzv, T2, hT2, hdk, U64.up(32n, 1n), {==}, Tar.u64_max(), {==}))

# rl66's XRFZ from the member steps over the gz file
def XRFZ_MK(+xt: U32, hy: GHYPSZ(xt)) -> RL66.XRFZ(xt):
  w => roots => level => threads => f => v => ok => sm => fo => hd0 => alive => ms => hok => er => T => hT => e => hz => gzv => T2 => hT2 => hdk => q =>
    XRFZ_MK.f(xt, hy, w, roots, level, threads, f, v, ok, sm, fo, hd0, alive, ms, hok, er, T, hT, e, hz, gzv, T2, hT2, hdk, q,
      RL68.FX0(w, roots, f, Tar.run_create(w, roots, True{}, level, threads), ok, fo, hd0, hdk))
