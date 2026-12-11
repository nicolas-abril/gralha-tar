# The simulation's Bool invariants: the source names still to walk are
# missing from the target directory (kabs, KABS_APP), good kid lists stay
# good when sorted (KOK_KSORT), and every hard-link memory entry's path
# names its image in the target from cwd (hok; HOK_GROW: kept by growing
# worlds and longer image lists).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm26.bend as F26
import ../../bend2-libs/proof-kit/array.bend as Arr

# Names still to walk
# -------------------

def kabs(ks: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{Fs.Kid{+n, i}, t}:
      Bool.and(Maybe.is_none(&2, Nat, M.kfind(K, n)), kabs(t, K))

def KF_APP_NE(K: List<&2, Fs.Kid>, +n: String, +L: Nat, +x: String, +hne: {String.eq(n, x) == False{} : Bool}, +h: {M.kfind(K, x) == None{} : Maybe<&2, Nat>})
    -> {M.kfind(M.kapp(K, Fs.Kid{n, L}), x) == None{} : Maybe<&2, Nat>}:
  match K:
    case Nil{}:
      Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, Some{L}, None{}), String.eq(n, x), False{}, hne)
    case Con{Fs.Kid{+m, +i}, +t}:
      F26.KFK.c(String.eq(m, x), i, M.kfind(t, x), M.kfind(M.kapp(t, Fs.Kid{n, L}), x), None{}, h, +hA => KF_APP_NE(t, n, L, x, hne, hA))

# the rest of the names, all other than n, stay missing when n is added
def KABS_APP(r: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +n: String, +L: Nat, +hf: {M.kfresh(r, n) == True{} : Bool}, +h: {kabs(r, K) == True{} : Bool})
    -> {kabs(r, M.kapp(K, Fs.Kid{n, L})) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      +A = Maybe.is_none(&2, Nat, M.kfind(K, m))
      +ne = F14.SEQ_SYM(m, n, F1.nott(String.eq(m, n), F1.andl(Bool.not(String.eq(m, n)), M.kfresh(t, n), hf)))
      +e1 = KF_APP_NE(K, n, L, m, ne, F26.NONE_OF(M.kfind(K, m), F1.andl(A, kabs(t, K), h)))
      F11.ANDT(Maybe.is_none(&2, Nat, M.kfind(M.kapp(K, Fs.Kid{n, L}), m)), kabs(t, M.kapp(K, Fs.Kid{n, L})),
        Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_none(&2, Nat, z), M.kfind(M.kapp(K, Fs.Kid{n, L}), m), None{}, e1),
        KABS_APP(t, K, n, L, F1.andr(Bool.not(String.eq(m, n)), M.kfresh(t, n), hf), F1.andr(A, kabs(t, K), h)))

# Good kid lists sorted
# ---------------------

def kino(k: Fs.Kid) -> Nat:
  match k:
    case Fs.Kid{n, i}:
      i

def KOK.t(k: Fs.Kid, +xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +hk: {Bool.and(M.cname_ok(M.kname(k)), Bool.not(M.is_free(M.nget(ns, kino(k))))) == True{} : Bool},
    +hf: {M.kfresh(xs, M.kname(k)) == True{} : Bool}, +hx: {M.kids_ok(xs, ns) == True{} : Bool}) -> {M.kids_ok(k <> xs, ns) == True{} : Bool}:
  match k:
    case Fs.Kid{+n, +i}:
      F11.ANDT(Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i)))), Bool.and(M.kfresh(xs, n), M.kids_ok(xs, ns)), hk, F11.ANDT(M.kfresh(xs, n), M.kids_ok(xs, ns), hf, hx))

def KOK.f(h: Fs.Kid, +k: Fs.Kid, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +hf: {M.kfresh(h <> t, M.kname(k)) == True{} : Bool}, +hx: {M.kids_ok(h <> t, ns) == True{} : Bool},
    ih: @+hft: {M.kfresh(t, M.kname(k)) == True{} : Bool} -> {M.kids_ok(M.kins(k, t), ns) == True{} : Bool})
    -> {M.kids_ok(h <> M.kins(k, t), ns) == True{} : Bool}:
  match h:
    case Fs.Kid{+m, +i}:
      +nk = M.kname(k)
      +A = Bool.and(M.cname_ok(m), Bool.not(M.is_free(M.nget(ns, i))))
      +B = Bool.and(M.kfresh(t, m), M.kids_ok(t, ns))
      +ne = F1.nott(String.eq(m, nk), F1.andl(Bool.not(String.eq(m, nk)), M.kfresh(t, nk), hf))
      F11.ANDT(A, Bool.and(M.kfresh(M.kins(k, t), m), M.kids_ok(M.kins(k, t), ns)), F1.andl(A, B, hx),
        F11.ANDT(M.kfresh(M.kins(k, t), m), M.kids_ok(M.kins(k, t), ns),
          F14.KFR_KINS(k, t, m, F14.SEQ_SYM(m, nk, ne), F1.andl(M.kfresh(t, m), M.kids_ok(t, ns), F1.andr(A, B, hx))),
          ih(F1.andr(Bool.not(String.eq(m, nk)), M.kfresh(t, nk), hf))))

def KOK.tl(h: Fs.Kid, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +hx: {M.kids_ok(h <> t, ns) == True{} : Bool}) -> {M.kids_ok(t, ns) == True{} : Bool}:
  match h:
    case Fs.Kid{+m, +i}:
      +A = Bool.and(M.cname_ok(m), Bool.not(M.is_free(M.nget(ns, i))))
      F1.andr(M.kfresh(t, m), M.kids_ok(t, ns), F1.andr(A, Bool.and(M.kfresh(t, m), M.kids_ok(t, ns)), hx))

def KOK.c(c: Bool, +k: Fs.Kid, +h: Fs.Kid, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +hk: {Bool.and(M.cname_ok(M.kname(k)), Bool.not(M.is_free(M.nget(ns, kino(k))))) == True{} : Bool},
    +hf: {M.kfresh(h <> t, M.kname(k)) == True{} : Bool}, +hx: {M.kids_ok(h <> t, ns) == True{} : Bool},
    ih: @+hft: {M.kfresh(t, M.kname(k)) == True{} : Bool} -> {M.kids_ok(M.kins(k, t), ns) == True{} : Bool})
    -> {M.kids_ok(Bool.pick(List<&2, Fs.Kid>, c, k <> (h <> t), h <> M.kins(k, t)), ns) == True{} : Bool}:
  match c:
    case True{}:
      KOK.t(k, h <> t, ns, hk, hf, hx)
    case False{}:
      KOK.f(h, k, t, ns, hf, hx, ih)

def KOK_KINS(+k: Fs.Kid, xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>,
    +hk: {Bool.and(M.cname_ok(M.kname(k)), Bool.not(M.is_free(M.nget(ns, kino(k))))) == True{} : Bool},
    +hf: {M.kfresh(xs, M.kname(k)) == True{} : Bool}, +hx: {M.kids_ok(xs, ns) == True{} : Bool}) -> {M.kids_ok(M.kins(k, xs), ns) == True{} : Bool}:
  match xs:
    case Nil{}:
      KOK.t(k, [], ns, hk, hf, hx)
    case Con{+h, +t}:
      KOK.c(M.sle(M.kname(k), M.kname(h)), k, h, t, ns, hk, hf, hx,
        +hft => KOK_KINS(k, t, ns, hk, hft, KOK.tl(h, t, ns, hx)))

def KOK_KSORT(xs: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {M.kids_ok(xs, ns) == True{} : Bool}) -> {M.kids_ok(M.ksort(xs), ns) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      +k = {Fs.Kid{m, i} : Fs.Kid}
      +A = Bool.and(M.cname_ok(m), Bool.not(M.is_free(M.nget(ns, i))))
      +B = Bool.and(M.kfresh(t, m), M.kids_ok(t, ns))
      +hf = F1.andl(M.kfresh(t, m), M.kids_ok(t, ns), F1.andr(A, B, h))
      KOK_KINS(k, M.ksort(t), ns, F1.andl(A, B, h), F14.KFR_KSORT(t, m, hf), KOK_KSORT(t, ns, KOK.tl(k, t, ns, h)))

# Hard-link memory paths in the target
# ------------------------------------

# the path's directory resolves to a directory holding the image j, a
# non-directory, under the path's last name
def hq2(mt: Maybe<&2, Nat>, +n: String, +j: Nat, +NS: List<&2, Fs.Node>) -> Bool:
  match mt:
    case None{}:
      False{}
    case Some{+tq}:
      Bool.and(M.is_dir(M.nget(NS, tq)), Bool.and(F13.meq(M.kfind(M.kids_of(M.nget(NS, tq)), n), j), Bool.and(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))))))

def hq(mc: Maybe<&2, List<&2, String>>, mj: Maybe<&2, Nat>, +NS: List<&2, Fs.Node>, +c0: Nat) -> Bool:
  match mc, mj:
    case Some{+tcs}, Some{+j}:
      Bool.and(M.cname_ok(M.slast(tcs)), hq2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), j, NS))
    case Some{tcs}, None{}:
      False{}
    case None{}, mj:
      False{}

def hok(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +c0: Nat) -> Bool:
  match hl:
    case Nil{}:
      True{}
    case Con{M.Hl{+i, +q, l}, t}:
      Bool.and(hq(M.clean(q), F17.ilook(im, i), NS, c0), hok(t, im, NS, c0))

def HQ2_GROW(mt: Maybe<&2, Nat>, +cs: List<&2, String>, +n: String, +j: Nat, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +c0: Nat,
    +hg: {F11.grows(NS, NS2) == True{} : Bool}, +hm: {F16.tres(cs, NS, c0) == mt : Maybe<&2, Nat>}, +h: {hq2(mt, n, j, NS) == True{} : Bool})
    -> {hq2(F16.tres(cs, NS2, c0), n, j, NS2) == True{} : Bool}:
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft({hq2(F16.tres(cs, NS2, c0), n, j, NS2) == True{} : Bool}, h)
    case Some{+tq}:
      +a = M.nget(NS, tq)
      +b = M.nget(NS2, tq)
      +X = Bool.and(F13.meq(M.kfind(M.kids_of(a), n), j), Bool.and(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j)))))
      +h1 = F1.andl(M.is_dir(a), X, h)
      +h2 = F1.andr(M.is_dir(a), X, h)
      +h3 = F1.andr(F13.meq(M.kfind(M.kids_of(a), n), j), Bool.and(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j)))), h2)
      +gq = F11.GROWS_NG(NS, NS2, tq, hg)
      +gj = F11.GROWS_NG(NS, NS2, j, hg)
      +et = F16.TRES_GROW(cs, NS, NS2, c0, tq, hg, hm)
      Equal.trans(Bool, hq2(F16.tres(cs, NS2, c0), n, j, NS2), hq2(Some{tq}, n, j, NS2), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => hq2(z, n, j, NS2), F16.tres(cs, NS2, c0), Some{tq}, et),
        F11.ANDT(M.is_dir(b), Bool.and(F13.meq(M.kfind(M.kids_of(b), n), j), Bool.and(Bool.not(M.is_dir(M.nget(NS2, j))), Bool.not(M.is_free(M.nget(NS2, j))))),
          F11.NG_DIR(a, b, gq, h1),
          F11.ANDT(F13.meq(M.kfind(M.kids_of(b), n), j), Bool.and(Bool.not(M.is_dir(M.nget(NS2, j))), Bool.not(M.is_free(M.nget(NS2, j)))),
            F13.MEQ_G(a, b, n, j, gq, F1.andl(F13.meq(M.kfind(M.kids_of(a), n), j), Bool.and(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j)))), h2)),
            F11.NG_NF(M.nget(NS, j), M.nget(NS2, j), gj,
              F1.nott(M.is_dir(M.nget(NS, j)), F1.andl(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))), h3)),
              F1.nott(M.is_free(M.nget(NS, j)), F1.andr(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))), h3))))))

def HQ_GROW(mc: Maybe<&2, List<&2, String>>, mj: Maybe<&2, Nat>, +mj2: Maybe<&2, Nat>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +c0: Nat,
    +hg: {F11.grows(NS, NS2) == True{} : Bool}, hj: @+j: Nat -> @+e: {mj == Some{j} : Maybe<&2, Nat>} -> {mj2 == Some{j} : Maybe<&2, Nat>},
    +h: {hq(mc, mj, NS, c0) == True{} : Bool}) -> {hq(mc, mj2, NS2, c0) == True{} : Bool}:
  match mc, mj:
    case Some{+tcs}, Some{+j}:
      +n = M.slast(tcs)
      +cs = M.sinit(tcs)
      +h2 = HQ2_GROW(F16.tres(cs, NS, c0), cs, n, j, NS, NS2, c0, hg, {==}, F1.andr(M.cname_ok(n), hq2(F16.tres(cs, NS, c0), n, j, NS), h))
      Equal.trans(Bool, hq(Some{tcs}, mj2, NS2, c0), hq(Some{tcs}, Some{j}, NS2, c0), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => hq(Some{tcs}, z, NS2, c0), mj2, Some{j}, hj(j, {==})),
        F11.ANDT(M.cname_ok(n), hq2(F16.tres(cs, NS2, c0), n, j, NS2), F1.andl(M.cname_ok(n), hq2(F16.tres(cs, NS, c0), n, j, NS), h), h2))
    case Some{tcs}, None{}:
      Arr.C1.Bool.clash.ft({hq(Some{tcs}, mj2, NS2, c0) == True{} : Bool}, h)
    case None{}, mj:
      Arr.C1.Bool.clash.ft({hq(None{}, mj2, NS2, c0) == True{} : Bool}, h)

# HOK_GROW: a growing world and a longer image list keep the memory's facts
def HOK_GROW(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +c0: Nat,
    +hg: {F11.grows(NS, NS2) == True{} : Bool}, +hi: {F17.ipre(im, im2) == True{} : Bool}, +h: {hok(hl, im, NS, c0) == True{} : Bool})
    -> {hok(hl, im2, NS2, c0) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+i, +q, l}, +t}:
      +A = hq(M.clean(q), F17.ilook(im, i), NS, c0)
      F11.ANDT(hq(M.clean(q), F17.ilook(im2, i), NS2, c0), hok(t, im2, NS2, c0),
        HQ_GROW(M.clean(q), F17.ilook(im, i), F17.ilook(im2, i), NS, NS2, c0, hg, +j => +e => F17.ILOOK_PRE(im, im2, i, j, hi, e), F1.andl(A, hok(t, im, NS, c0), h)),
        HOK_GROW(t, im, im2, NS, NS2, c0, hg, hi, F1.andr(A, hok(t, im, NS, c0), h)))
