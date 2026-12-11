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
