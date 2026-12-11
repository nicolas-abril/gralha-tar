# The round trip not as root: tar x of the roots' entries into the world
# with the roots removed gives back the roots' trees without devices, owned
# by the runner,
#   rt_ok(w, roots), is_root(w) == False ->
#   view(fs_apply(entries(w, roots), clear(w, roots)), roots) == expect(w, roots),
# and with the root case (fsm33) the round trip for every runner (RT_ALL).
# SIMU (fsm37) over the roots' kid list from the cleared world (stack of
# one frame), the deferred pass (FIN_ALL, SH_FINW, ND_FINW, FINW_DMKU), the
# target's roots are SIMU's kids (RKU: krelu keeps the order, skips
# devices), the target walk complete (KRELU_VFULL2 + VWF) and LSU_VIEW.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm8.bend as F8
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm12.bend as F12
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21.bend as F21
import ./fsm21a.bend as F21A
import ./fsm21c.bend as F21C
import ./fsm22.bend as F22
import ./fsm23.bend as F23
import ./fsm24.bend as F24
import ./fsm25.bend as F25
import ./fsm26.bend as F26
import ./fsm30.bend as F30
import ./fsm31.bend as F31
import ./fsm32.bend as S
import ./fsm33.bend as R
import ./fsm34.bend as U
import ./fsm35.bend as V
import ./fsm37.bend as SU
import ./fsl4.bend as L4
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

def PCASE(c: Bool, +a: Bool, +b: Bool, -T: Type, +h: {Bool.pick(Bool, c, a, b) == True{} : Bool},
    f: @+e: {a == True{} : Bool} -> T, g: @+e: {b == True{} : Bool} -> T) -> T:
  match c:
    case True{}:
      f(h)
    case False{}:
      g(h)

# The target's roots: krelu keeps the source's order, devices dropped
# -------------------------------------------------------------------

def FRKN(+m: String, +m2: String, +j: Nat, +r2: List<&2, Fs.Kid>, +n: String, +em: {m == m2 : String},
    +hne: {String.eq(m, n) == False{} : Bool}, +ih: {M.kfind(r2, n) == None{} : Maybe<&2, Nat>}) -> {M.kfind(Fs.Kid{m2, j} <> r2, n) == None{} : Maybe<&2, Nat>}:
  -MN = Maybe<&2, Nat>
  Equal.trans(MN, Bool.pick(MN, String.eq(m2, n), Some{j}, M.kfind(r2, n)), Bool.pick(MN, False{}, Some{j}, M.kfind(r2, n)), None{},
    Equal.cong(Bool, MN, z => Bool.pick(MN, z, Some{j}, M.kfind(r2, n)), String.eq(m2, n), False{},
      Equal.trans(Bool, String.eq(m2, n), String.eq(m, n), False{}, Equal.cong(String, Bool, z => String.eq(z, n), m2, m, Equal.sym(String, m, m2, em)), hne)),
    ih)

# a name fresh among the source names is not among the kept ones
def FRK(+g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +n: String,
    +h: {F22.krelu(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}, +hs: {M.sfresh(F24.knm(ks), n) == True{} : Bool}) -> {M.kfind(kt, n) == None{} : Maybe<&2, Nat>}:
  match ks, kt:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({M.kfind(Con{y, r2}, n) == None{} : Maybe<&2, Nat>}, h)
    case Con{k, r}, Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +r}, Con{Fs.Kid{+m2, +j}, +r2}:
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +KA = F22.krelu(1n+g, r, Fs.Kid{m2, j} <> r2, ns, NS, im, dp, A, B)
      +KB = F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B)
      +X = Bool.and(String.eq(m, m2), P)
      +hs2 = F1.andr(Bool.not(String.eq(m, n)), M.sfresh(F24.knm(r), n), hs)
      PCASE(F22.is_dev(M.nget(ns, i)), KA, Bool.and(X, KB), {M.kfind(Fs.Kid{m2, j} <> r2, n) == None{} : Maybe<&2, Nat>}, h,
        +e => FRK(g, r, Fs.Kid{m2, j} <> r2, ns, NS, im, dp, A, B, n, e, hs2),
        +e => FRKN(m, m2, j, r2, n, F1.seqs(m, m2, F1.andl(String.eq(m, m2), P, F1.andl(X, KB, e))),
          F1.nott(String.eq(m, n), F1.andl(Bool.not(String.eq(m, n)), M.sfresh(F24.knm(r), n), hs)),
          FRK(g, r, r2, ns, NS, im, dp, A, B, n, F1.andr(X, KB, e), hs2)))

def RK_NIL(xs: List<&2, String>) -> {F23.rk(xs, []) == [] : List<&2, Fs.Kid>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      RK_NIL(t)

def RKU(+g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +h: {F22.krelu(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}, +hd: {L4.dst(F24.knm(ks)) == True{} : Bool}) -> {F23.rk(F24.knm(ks), kt) == kt : List<&2, Fs.Kid>}:
  match ks, kt:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({F23.rk(F24.knm(Nil{}), Con{y, r2}) == Con{y, r2} : List<&2, Fs.Kid>}, h)
    case Con{Fs.Kid{+m, +i}, +r}, Nil{}:
      RK_NIL(F24.knm(r))
    case Con{Fs.Kid{+m, +i}, +r}, Con{Fs.Kid{+m2, +j}, +r2}:
      -L = List<&2, Fs.Kid>
      -MN = Maybe<&2, Nat>
      +R = F24.knm(r)
      +K = {Fs.Kid{m2, j} <> r2 : List<&2, Fs.Kid>}
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +KA = F22.krelu(1n+g, r, K, ns, NS, im, dp, A, B)
      +KB = F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B)
      +X = Bool.and(String.eq(m, m2), P)
      +hf = F1.andl(M.sfresh(R, m), L4.dst(R), hd)
      +hd2 = F1.andr(M.sfresh(R, m), L4.dst(R), hd)
      PCASE(F22.is_dev(M.nget(ns, i)), KA, Bool.and(X, KB), {F23.rk(m <> R, K) == K : L}, h,
        +e => Equal.trans(L, F23.rk_c(M.kfind(K, m), m, F23.rk(R, K)), F23.rk(R, K), K,
          Equal.cong(MN, L, z => F23.rk_c(z, m, F23.rk(R, K)), M.kfind(K, m), None{}, FRK(g, r, K, ns, NS, im, dp, A, B, m, e, hf)),
          RKU(g, r, K, ns, NS, im, dp, A, B, e, hd2)),
        +e =>
          +em = F1.seqs(m, m2, F1.andl(String.eq(m, m2), P, F1.andl(X, KB, e)))
          +eq = Equal.trans(Bool, String.eq(m2, m), String.eq(m, m), True{}, Equal.cong(String, Bool, z => String.eq(z, m), m2, m, Equal.sym(String, m, m2, em)), F1.seq(m))
          +hf2 = Equal.trans(Bool, M.sfresh(R, m2), M.sfresh(R, m), True{}, Equal.cong(String, Bool, z => M.sfresh(R, z), m2, m, Equal.sym(String, m, m2, em)), hf)
          Equal.trans(L, F23.rk_c(Bool.pick(MN, String.eq(m2, m), Some{j}, M.kfind(r2, m)), m, F23.rk(R, K)), F23.rk_c(Some{j}, m, F23.rk(R, K)), K,
            Equal.cong(Bool, L, z => F23.rk_c(Bool.pick(MN, z, Some{j}, M.kfind(r2, m)), m, F23.rk(R, K)), String.eq(m2, m), True{}, eq),
            Equal.trans(L, Fs.Kid{m, j} <> F23.rk(R, K), Fs.Kid{m, j} <> r2, K,
              Equal.cong(L, L, z => Fs.Kid{m, j} <> z, F23.rk(R, K), r2,
                Equal.trans(L, F23.rk(R, K), F23.rk(R, r2), r2, F26.RK_SKIP(R, m2, j, r2, hf2), RKU(g, r, r2, ns, NS, im, dp, A, B, F1.andr(X, KB, e), hd2))),
              Equal.cong(String, L, z => Fs.Kid{z, j} <> r2, m, m2, em))))

# A complete target walk
# ----------------------

def KV2U.k(D: Bool, +h: Nat, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hD: {M.is_dir(M.nget(ns, i)) == D : Bool}, +hi: {S.itok(im, NS) == True{} : Bool},
    +hP: {Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(1n+h, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im)) == True{} : Bool},
    ih: @+hk2: {F22.krelu(1n+h, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B) == True{} : Bool} -> {M.vfull(1n+h, M.kids_of(M.nget(NS, j)), NS) == True{} : Bool})
    -> {M.vfull(1n+h, M.subkids(M.nget(NS, j)), NS) == True{} : Bool}:
  match D:
    case True{}:
      +K = M.kids_of(M.nget(NS, j))
      +h0 = F1.andl(F18.kd0(j, NS, A, B, dp, i), F22.krelu(1n+h, M.subkids(M.nget(ns, i)), K, ns, NS, im, dp, A, B), hP)
      +hs = F1.andr(F18.pmem(dp, i, j), F9.ksorted(K), F1.andr(Bool.and(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(K)), h0))
      Equal.trans(Bool, M.vfull(1n+h, M.ksort(K), NS), M.vfull(1n+h, K, NS), True{},
        Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(1n+h, z, NS), M.ksort(K), K, F9.KSORT_ID(K, hs)),
        ih(F1.andr(F18.kd0(j, NS, A, B, dp, i), F22.krelu(1n+h, M.subkids(M.nget(ns, i)), K, ns, NS, im, dp, A, B), hP)))
    case False{}:
      +n = M.nget(ns, i)
      +hm = F13.MEQ_S(F17.ilook(im, i), j, F1.andr(Bool.not(M.is_free(n)), F13.meq(F17.ilook(im, i), j), hP))
      +hnd = S.ITOK_LOOK(im, NS, i, j, hi, hm)
      +hdj = F1.nott(M.is_dir(M.nget(NS, j)), F1.andl(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))), hnd))
      Equal.cong(List<&2, Fs.Kid>, Bool, z => M.vfull(1n+h, z, NS), M.subkids(M.nget(NS, j)), [], F20.KO_ND(M.nget(NS, j), hdj))

def KRELU_VFULL2(g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hk: {F22.krelu(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}, +hv: {M.vfull(g, ks, ns) == True{} : Bool},
    +hi: {S.itok(im, NS) == True{} : Bool}) -> {M.vfull(1n+g, kt, NS) == True{} : Bool}:
  match g, ks, kt:
    case g, Nil{}, Nil{}:
      {==}
    case g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({M.vfull(1n+g, Con{y, r2}, NS) == True{} : Bool}, hk)
    case g, Con{x, r}, Nil{}:
      {==}
    case 0n, Con{x, r}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({M.vfull(1n, Con{y, r2}, NS) == True{} : Bool}, hv)
    case 1n+(+h), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S0 = M.subkids(M.nget(ns, i))
      +K = {Fs.Kid{n2, j} <> r2 : List<&2, Fs.Kid>}
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(1n+h, S0, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +KA = F22.krelu(2n+h, r, K, ns, NS, im, dp, A, B)
      +KB = F22.krelu(2n+h, r, r2, ns, NS, im, dp, A, B)
      +X = Bool.and(String.eq(n, n2), P)
      +hv1 = F1.andl(M.vfull(h, S0, ns), M.vfull(1n+h, r, ns), hv)
      +hv2 = F1.andr(M.vfull(h, S0, ns), M.vfull(1n+h, r, ns), hv)
      PCASE(F22.is_dev(M.nget(ns, i)), KA, Bool.and(X, KB), {M.vfull(2n+h, K, NS) == True{} : Bool}, hk,
        +e => KRELU_VFULL2(1n+h, r, K, ns, NS, im, dp, A, B, e, hv2, hi),
        +e => F11.ANDT(M.vfull(1n+h, M.subkids(M.nget(NS, j)), NS), M.vfull(2n+h, r2, NS),
          KV2U.k(M.is_dir(M.nget(ns, i)), h, i, j, ns, NS, im, dp, A, B, {==}, hi, F1.andr(String.eq(n, n2), P, F1.andl(X, KB, e)),
            +hk2 => KRELU_VFULL2(h, S0, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B, hk2, hv1, hi)),
          KRELU_VFULL2(1n+h, r, r2, ns, NS, im, dp, A, B, F1.andr(X, KB, e), hv2, hi)))

# The top lemma
# -------------

def TOPU.b(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +cks: List<&2, Fs.Kid>, +NS0: List<&2, Fs.Node>, +dm0: Fs.Meta,
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hdc: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hvc: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool}, +hkc: {M.kids_ok(M.kids_of(M.nget(ns, c)), ns) == True{} : Bool},
    +ecks: {M.kids_of(M.nget(ns, c)) == cks : List<&2, Fs.Kid>},
    +eN0: {M.nlen(NS0) == M.nlen(ns) : Nat},
    so: V.SOU(1n+M.nlen(ns), F23.rk(roots, M.kids_of(M.nget(ns, c))), Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, "", M.Va{[], []},
      M.Xs{M.Ps{M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), []}, []}, rt, c, us, gs, eu, eg, um, tn,
      S.TS{NS0, [], [], [], [], []}, c, F12.krms(roots, cks), []))
    -> {M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots)
        == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>}:
  match so:
    case (S.TS{+N2, +D2, +A2, +P2, +Q2, +I2}, (+dm2, (+kt, (a, (+b, (+cc, (+d, (+e, (+f, (+g, (+hs, (+mv, (+gi, (+hE, +hF)))))))))))))):
      -LE = List<&2, Fs.Ent>
      -LK = List<&2, Fs.Kid>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +V0 = {M.Va{[], []} : M.Va}
      +N = M.nlen(ns)
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +K0 = F12.krms(roots, cks)
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      +VS = M.vw(1n+N, ks0, False{}, WW, "", V0)
      +hl = F21A.va_hl(VS)
      +W2 = {Fs.World{N2, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +NSF = Fs.nodes(F13.finw(D2, A2, W2))
      +WFL = {Fs.World{NSF, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +A = M.nlen(NS0)
      +B = M.nlen(N2)
      +hL = V.GU_L(hl, N2, D2, A2, P2, Q2, I2, ns, c, [], eu, eg, gi)
      +hR = V.GU_R(hl, N2, D2, A2, P2, Q2, I2, ns, c, [], eu, eg, gi)
      +hO = V.GU_O(hl, N2, D2, A2, P2, Q2, I2, ns, c, [], eu, eg, gi)
      +hok = V.U1(hl, N2, I2, ns, c, [], hL)
      +hit = V.U3(hl, N2, I2, ns, c, [], hL)
      +hti = V.U4(hl, N2, I2, ns, c, [], hL)
      +hdfs = S.G5(N2, D2, A2, P2, ns, c, hR)
      +adir = F24.ADIR_DFS(D2, A2, N2, c, hdfs)
      +hac = R.ALLCN_RO(roots, M.kids_of(M.nget(ns, c)), hRO)
      +hkd = F12.KOK_KD(cks, ns, Equal.trans(Bool, M.kids_ok(cks, ns), M.kids_ok(M.kids_of(M.nget(ns, c)), ns), True{},
        Equal.cong(LK, Bool, z => M.kids_ok(z, ns), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hkc))
      # the extraction's world
      +x1 = F30.XR_XS(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0), W2, D2, a)
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0)))
      +e1 = Equal.trans(List<&2, Fs.Xe>, M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(M.vroots(roots, False{}, WW, V0)), M.va_xs(VS), L4.L1(roots, WW, h),
        Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), M.vroots(roots, False{}, WW, V0), VS, F23.VROOTS_VW(roots, False{}, WW, V0, hac)))
      +eAp = Equal.trans(Fs.World, M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), M.ps_w(M.xs_fin(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0))), WFL,
        Equal.cong(List<&2, Fs.Xe>, Fs.World, z => M.ps_w(M.xs_fin(M.x_all(List.reverse(&2, Fs.Xe, z), X0))), M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(VS), e1),
        Equal.trans(Fs.World, M.ps_w(M.xs_fin(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0))), M.ps_w(M.xs_fin(M.Xs{M.Ps{W2, F}, D2})), WFL,
          Equal.cong(M.Xs, Fs.World, z => M.ps_w(M.xs_fin(z)), M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0), M.Xs{M.Ps{W2, F}, D2}, x1),
          Equal.trans(Fs.World, M.ps_w(M.x_fin(D2, M.Ps{W2, F})), F13.finw(D2, A2, W2), WFL, R.FRES_W(D2, A2, W2, F, F13.FIN_ALL(D2, A2, W2, F, hdfs)),
            R.WFLD_FINW(D2, A2, N2, rt, c, us, gs, eu, eg, um, tn))))
      # the target's roots are SIMU's kids
      +shE = F24.SH_FINW(D2, A2, W2, adir)
      +en = F26.RK_NAMES(roots, M.kids_of(M.nget(ns, c)), hRO)
      +hds = Equal.trans(Bool, L4.dst(F24.knm(ks0)), L4.dst(roots), True{}, Equal.cong(List<&2, String>, Bool, z => L4.dst(z), F24.knm(ks0), roots, en),
        L4.RO_DST(roots, M.kids_of(M.nget(ns, c)), hRO))
      +eK = Equal.trans(LK, F23.rk(roots, M.kids_of(M.nget(NSF, c))), F23.rk(roots, F26.kcat(K0, kt)), kt,
        Equal.cong(LK, LK, z => F23.rk(roots, z), M.kids_of(M.nget(NSF, c)), F26.kcat(K0, kt),
          Equal.trans(LK, M.kids_of(M.nget(NSF, c)), M.kids_of(M.nget(N2, c)), F26.kcat(K0, kt), F24.SHE_K(NSF, N2, c, shE),
            Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(N2, c), Fs.NDir{dm2, F26.kcat(K0, kt)}, b))),
        Equal.trans(LK, F23.rk(roots, F26.kcat(K0, kt)), F23.rk(roots, kt), kt, F26.RKM_KCAT(roots, K0, kt, F12.CLEAR_ABS(roots, cks, hkd)),
          Equal.trans(LK, F23.rk(roots, kt), F23.rk(F24.knm(ks0), kt), kt,
            Equal.cong(List<&2, String>, LK, z => F23.rk(z, kt), roots, F24.knm(ks0), Equal.sym(List<&2, String>, F24.knm(ks0), roots, en)),
            RKU(N, ks0, kt, ns, N2, I2, P2, A, B, f, hds))))
      # fuel
      +eLF = Equal.trans(Nat, M.nlen(NSF), M.nlen(F24.shl(NSF)), B, Equal.sym(Nat, M.nlen(F24.shl(NSF)), M.nlen(NSF), R.SHL_LEN(NSF)),
        Equal.trans(Nat, M.nlen(F24.shl(NSF)), M.nlen(F24.shl(N2)), B, Equal.cong(List<&2, Fs.Node>, Nat, z => M.nlen(z), F24.shl(NSF), F24.shl(N2), shE), R.SHL_LEN(N2)))
      +hge = Equal.trans(Bool, Nat.is_lt(M.nlen(NSF), N), Nat.is_lt(B, A), False{},
        Equal.trans(Bool, Nat.is_lt(M.nlen(NSF), N), Nat.is_lt(B, N), Nat.is_lt(B, A), Equal.cong(Nat, Bool, z => Nat.is_lt(z, N), M.nlen(NSF), B, eLF),
          Equal.cong(Nat, Bool, z => Nat.is_lt(B, z), N, A, Equal.sym(Nat, A, N, eN0))), e)
      +hvf = Equal.trans(Bool, M.vfull(1n+N, kt, NSF), M.vfull(1n+N, kt, N2), True{}, R.VFULL_SH(1n+N, kt, NSF, N2, shE),
        KRELU_VFULL2(N, ks0, kt, ns, N2, I2, P2, A, B, f, F23.VF_RK(roots, ns, c, hdc, hvc), hit))
      +ex = Nat.sub(M.nlen(NSF), N)
      +eF = Equal.trans(M.Va, M.vw(1n+M.nlen(NSF), kt, False{}, WFL, "", V0), M.vw(Nat.add(1n+N, ex), kt, False{}, WFL, "", V0), M.vw(1n+N, kt, False{}, WFL, "", V0),
        Equal.cong(Nat, M.Va, z => M.vw(z, kt, False{}, WFL, "", V0), 1n+M.nlen(NSF), Nat.add(1n+N, ex), Equal.sym(Nat, Nat.add(1n+N, ex), 1n+M.nlen(NSF), R.FUEL(N, M.nlen(NSF), hge))),
        F8.VWF(1n+N, kt, ex, False{}, WFL, "", V0, hvf))
      # the final comparison
      +hnd = Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(N2), F17.ndl(NSF)), F14.ntake(M.nlen(N2), F17.ndl(N2)), F17.ndl(N2),
        Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => F14.ntake(M.nlen(N2), z), F17.ndl(NSF), F17.ndl(N2), F25.ND_FINW(D2, A2, W2, adir)), F17.NDF_REFL(N2))
      +LSV = F22.LSU_VIEW(1n+N, ks0, kt, WW, WFL, I2, P2, Q2, A, B, eu, eg,
        Equal.trans(Bool, F22.krelu(1n+N, ks0, kt, ns, NSF, I2, P2, A, B), F22.krelu(1n+N, ks0, kt, ns, N2, I2, P2, A, B), True{}, F21C.KRELU_SH(1n+N, ks0, kt, ns, NSF, N2, I2, P2, A, B, shE), f),
        Equal.trans(Bool, F22.kdpu(1n+N, ks0, kt, "", ns, NSF, P2, Q2), F22.kdpu(1n+N, ks0, kt, "", ns, N2, P2, Q2), True{}, F21C.KDPU_FINW(1n+N, ks0, kt, "", ns, D2, A2, W2, P2, Q2, adir), g),
        Equal.trans(List<&2, Fs.EKind>, F22.hktu(hl, I2, ns, NSF), F22.hktu(hl, I2, ns, N2), F22.hksu(hl, ns, us, gs, eu, eg),
          U.HKU_GROW(hl, I2, I2, ns, N2, NSF, c, [], F17.IPRE_REFL(I2), hnd, hok), hE),
        U.FINW_DMKU(D2, A2, P2, Q2, N2, rt, c, us, gs, eu, eg, um, tn, ns, S.G6(N2, D2, A2, P2, ns, c, hR), hF, S.G7(N2, D2, A2, P2, ns, c, hR), adir, S.G8(N2, D2, A2, P2, ns, c, hR), hr, hO),
        {==}, {==}, hti, H1.HDIST(roots, WW, h))
      +vT = M.ents(M.va_xs(M.vw(1n+N, kt, False{}, WFL, "", V0)), [])
      +vS = M.ents(M.va_xs(VS), [])
      +un = M.acct_name(us, eu)
      +gn = M.acct_name(gs, eg)
      +uS = M.unpriv_ents(vS, eu, eg, [])
      +l1 = Equal.trans(LE, M.view(M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), roots), M.view(WFL, roots), vT,
        Equal.cong(Fs.World, LE, z => M.view(z, roots), M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), WFL, eAp),
        Equal.trans(LE, M.view(WFL, roots), M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), F23.rk(roots, M.kids_of(M.nget(NSF, c))), False{}, WFL, "", V0)), []), vT,
          Equal.cong(M.Va, LE, z => M.ents(M.va_xs(z), []), M.vroots(roots, False{}, WFL, V0), M.vw(1n+M.nlen(NSF), F23.rk(roots, M.kids_of(M.nget(NSF, c))), False{}, WFL, "", V0), F23.VROOTS_VW(roots, False{}, WFL, V0, hac)),
          Equal.trans(LE, M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), F23.rk(roots, M.kids_of(M.nget(NSF, c))), False{}, WFL, "", V0)), []), M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), kt, False{}, WFL, "", V0)), []), vT,
            Equal.cong(LK, LE, z => M.ents(M.va_xs(M.vw(1n+M.nlen(NSF), z, False{}, WFL, "", V0)), []), F23.rk(roots, M.kids_of(M.nget(NSF, c))), kt, eK),
            Equal.cong(M.Va, LE, z => M.ents(M.va_xs(z), []), M.vw(1n+M.nlen(NSF), kt, False{}, WFL, "", V0), M.vw(1n+N, kt, False{}, WFL, "", V0), eF))))
      +v = M.view(WW, roots)
      +l2 = Equal.trans(LE, M.expect(WW, roots), M.ekx(M.unpriv_ents(v, eu, eg, []), un, gn), F22.ekx(uS, un, gn),
        Equal.cong(Bool, LE, z => Bool.pick(LE, z, v, M.ekx(M.unpriv_ents(v, eu, eg, []), un, gn)), M.is_root(WW), False{}, hr),
        Equal.trans(LE, M.ekx(M.unpriv_ents(v, eu, eg, []), un, gn), M.ekx(uS, un, gn), F22.ekx(uS, un, gn),
          Equal.cong(M.Va, LE, z => M.ekx(M.unpriv_ents(M.ents(M.va_xs(z), []), eu, eg, []), un, gn), M.vroots(roots, False{}, WW, V0), VS, F23.VROOTS_VW(roots, False{}, WW, V0, hac)),
          F31.EKX_EQ(uS, un, gn)))
      Equal.trans(LE, M.view(M.fs_apply(M.entries(WW, roots), M.clear(WW, roots)), roots), vT, M.expect(WW, roots), l1,
        Equal.trans(LE, vT, F22.ekx(uS, un, gn), M.expect(WW, roots), Equal.sym(LE, F22.ekx(uS, un, gn), vT, LSV), Equal.sym(LE, M.expect(WW, roots), F22.ekx(uS, un, gn), l2)))

def TOPU.n(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    nc: Fs.Node, +enc: {M.nget(ns, c) == nc : Fs.Node},
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool},
    +hdc: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hvc: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool})
    -> {M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots)
        == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>}:
  match nc:
    case Fs.NDir{+cm, +cks}:
      -LK = List<&2, Fs.Kid>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +K0 = F12.krms(roots, cks)
      +dm0 = F12.mrms(roots, cm, tn)
      +NS0 = M.nset(ns, c, Fs.NDir{dm0, K0})
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +hclr = F12.CLEAR_W(WW, roots, cm, cks, enc)
      +ecks = Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(ns, c), Fs.NDir{cm, cks}, enc)
      +hkc = R.NOK_KIDS(M.nget(ns, c), ns, H1.NOK(ns, ns, 0n, rt, c, hno))
      +hkd = F12.KOK_KD(cks, ns, Equal.trans(Bool, M.kids_ok(cks, ns), M.kids_ok(M.kids_of(M.nget(ns, c)), ns), True{},
        Equal.cong(LK, Bool, z => M.kids_ok(z, ns), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hkc))
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      hs = {(Equal.trans(Fs.World, F6.xw(X0), M.clear(WW, roots), Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, {==}, hclr), {==}) : F6.XR(X0, Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, [])}
      so = SU.SIMU(1n+M.nlen(ns), ks0, WW, rt, "", [], M.Va{[], []}, X0, rt, c, us, gs, eu, eg, um, tn, S.TS{NS0, [], [], [], [], []}, c, dm0, K0, [],
        hno, {==}, {==}, hr, R.KOK_RK(roots, M.kids_of(M.nget(ns, c)), ns, hRO, hkc), {==}, {==}, {==}, R.NGS(ns, c, Fs.NDir{dm0, K0}, hdc),
        R.KABS_RK(roots, M.kids_of(M.nget(ns, c)), K0, F12.CLEAR_ABS(roots, cks, hkd)), {==}, {==}, {==}, {==}, hs)
      TOPU.b(roots, ns, rt, c, us, gs, eu, eg, um, tn, cks, NS0, dm0, h, hr, hdc, hvc, hRO, hkc, ecks, R.NSET_LEN(ns, c, Fs.NDir{dm0, K0}), so)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NReg{m, d}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NReg{m, d}, enc)), hdc))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NSym{m, t}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NSym{m, t}, enc)), hdc))
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFifo{m}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFifo{m}, enc)), hdc))
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NDev{m, b, x, y}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NDev{m, b, x, y}, enc)), hdc))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.view(M.fs_apply(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)), roots) == M.expect(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) : List<&2, Fs.Ent>},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFree{}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFree{}, enc)), hdc))

# The round trip not as root.
def RT_UNPRIV(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}, +hr: {M.is_root(w) == False{} : Bool})
    -> {M.view(M.fs_apply(M.entries(w, roots), M.clear(w, roots)), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +eu, +eg, +um, +tn}:
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +A = Bool.and(M.fs_ok(WW), M.ids_ok(WW))
      +RO = M.roots_ok(roots, M.kids_of(M.nget(ns, c)))
      +ha = F1.andl(A, RO, h)
      +hRO = F1.andr(A, RO, h)
      +hf = F1.andl(M.fs_ok(WW), M.ids_ok(WW), ha)
      +D = Bool.and(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)))
      +Vf = Bool.and(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns))
      +hD = F1.andl(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), Vf), hf)
      +hNV = F1.andr(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), Vf), hf)
      +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), Vf, hNV)
      +hV = F1.andr(M.nodes_ok(ns, ns, 0n, rt), Vf, hNV)
      TOPU.n(roots, ns, rt, c, us, gs, eu, eg, um, tn, M.nget(ns, c), {==}, h, hr, hno,
        F1.andr(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)), hD),
        F1.andr(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns), hV), hRO)

def RTA.c(c: Bool, +w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}, +hc: {M.is_root(w) == c : Bool})
    -> {M.view(M.fs_apply(M.entries(w, roots), M.clear(w, roots)), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}:
  match c:
    case True{}:
      R.RT_ROOT(w, roots, h, hc)
    case False{}:
      RT_UNPRIV(w, roots, h, hc)

# The round trip, for every runner.
def RT_ALL(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {M.view(M.fs_apply(M.entries(w, roots), M.clear(w, roots)), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}:
  RTA.c(M.is_root(w), w, roots, h, {==})
