# The round trip not as root, part A: the invariants and lemmas SIMU
# (fsm35) needs beyond SIM's (fsm32).
# - Devices are not created (krelu/kdpu skip them). A device's memory entry
#   has no image; a later hard link to it must find its path missing in the
#   target. hoku replaces hok: a device entry records that its parent's
#   image tq lacks its name, and for each open directory frame Fr{t, ks}
#   (the target directory being filled and the kids still to come), if
#   tq == t then the name is not among ks (so it stays missing).
# - aown: the annotated (deferred) target directories are owned by the
#   runner, so the deferred pass gives them m_own(entry metadata, eu, eg).
# - Sorting: a name list sorted pairwise is sorted against every later
#   name (srt; needs sle transitive), so krelu's sublist stays sorted.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm15.bend as F15
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21a.bend as F21A
import ./fsm21b.bend as F21B
import ./fsm22.bend as F22
import ./fsm23.bend as F23
import ./fsm24.bend as F24
import ./fsm25.bend as F25
import ./fsm26.bend as F26
import ./fsm27.bend as F27
import ./fsm28.bend as F28
import ./fsm29.bend as F29
import ./fsm30.bend as F30
import ./fsm31.bend as F31
import ./fsm32.bend as S
import ./fsl4.bend as L4
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# Bool helpers
# ------------

def OAR(a: Bool, +b: Bool, +c: Bool, +h: {Bool.or(a, Bool.and(b, c)) == True{} : Bool}) -> {Bool.or(a, c) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      F1.andr(b, c, h)

# or(not a, X) with a true gives X
def ONT(a: Bool, +X: Bool, +h: {Bool.or(Bool.not(a), X) == True{} : Bool}, +ha: {a == True{} : Bool}) -> {X == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({X == True{} : Bool}, ha)

def ONF(+a: Bool, +X: Bool, +ha: {a == False{} : Bool}) -> {Bool.or(Bool.not(a), X) == True{} : Bool}:
  F18.ORT(Bool.not(a), X, F14.NOTF(a, ha))

def EQ_SYMF(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a, b:
    case 0n, 0n:
      h
    case 0n, 1n+q:
      {==}
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      EQ_SYMF(p, q, h)

# Directory frames and device entries
# -----------------------------------

type Fr is Data:
  Fr{t: Nat, ks: List<&2, Fs.Kid>}

# every open frame on tq lacks d among its kids to come
def frok(st: List<&2, Fr>, +tq: Nat, +d: String) -> Bool:
  match st:
    case Nil{}:
      True{}
    case Con{Fr{+t, ks}, r}:
      Bool.and(Bool.or(Bool.not(Nat.is_eq(t, tq)), M.kfresh(ks, d)), frok(r, tq, d))

# the frames' directories lie below td
def sdlt(st: List<&2, Fr>, +td: Nat) -> Bool:
  match st:
    case Nil{}:
      True{}
    case Con{Fr{+t, ks}, r}:
      Bool.and(Nat.is_lt(t, td), sdlt(r, td))

def hdv2(mt: Maybe<&2, Nat>, +d: String, +NS: List<&2, Fs.Node>, +st: List<&2, Fr>) -> Bool:
  match mt:
    case None{}:
      False{}
    case Some{+tq}:
      Bool.and(M.is_dir(M.nget(NS, tq)), Bool.and(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), d)), frok(st, tq, d)))

# a device entry's path: its parent's image lacks its name (and keeps lacking it)
def hdv(mc: Maybe<&2, List<&2, String>>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>) -> Bool:
  match mc:
    case None{}:
      False{}
    case Some{+tcs}:
      Bool.and(M.cname_ok(M.slast(tcs)), hdv2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), NS, st))

# hok, not as root: device entries by hdv, the others by hq
def hoku(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>) -> Bool:
  match hl:
    case Nil{}:
      True{}
    case Con{M.Hl{+i, +q, l}, +t}:
      Bool.and(Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), hdv(M.clean(q), NS, c0, st), F28.hq(M.clean(q), F17.ilook(im, i), NS, c0)), hoku(t, im, ns, NS, c0, st))

# the annotated directories are the runner's
def aown(ans: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +u: U32, +g: U32) -> Bool:
  match ans:
    case Nil{}:
      True{}
    case Con{F13.Ip{p, +j}, r}:
      Bool.and(Bool.and(U32.is_eq(M.m_uid(M.meta_of(M.nget(NS, j))), u), U32.is_eq(M.m_gid(M.meta_of(M.nget(NS, j))), g)), aown(r, NS, u, g))

# Moving the frames
# -----------------

def HDV2_FR(mt: Maybe<&2, Nat>, +d: String, +NS: List<&2, Fs.Node>, +F1: List<&2, Fr>, +F2: List<&2, Fr>, +h: {hdv2(mt, d, NS, F1) == True{} : Bool},
    fi: @+tq: Nat -> @+e: {frok(F1, tq, d) == True{} : Bool} -> {frok(F2, tq, d) == True{} : Bool}) -> {hdv2(mt, d, NS, F2) == True{} : Bool}:
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft({hdv2(None{}, d, NS, F2) == True{} : Bool}, h)
    case Some{+tq}:
      +A = M.is_dir(M.nget(NS, tq))
      +B = Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), d))
      +hb = F1.andr(A, Bool.and(B, frok(F1, tq, d)), h)
      F11.ANDT(A, Bool.and(B, frok(F2, tq, d)), F1.andl(A, Bool.and(B, frok(F1, tq, d)), h),
        F11.ANDT(B, frok(F2, tq, d), F1.andl(B, frok(F1, tq, d), hb), fi(tq, F1.andr(B, frok(F1, tq, d), hb))))

def HDV_FR(mc: Maybe<&2, List<&2, String>>, +NS: List<&2, Fs.Node>, +c0: Nat, +F1: List<&2, Fr>, +F2: List<&2, Fr>, +h: {hdv(mc, NS, c0, F1) == True{} : Bool},
    fi: @+d: String -> @+tq: Nat -> @+e: {frok(F1, tq, d) == True{} : Bool} -> {frok(F2, tq, d) == True{} : Bool}) -> {hdv(mc, NS, c0, F2) == True{} : Bool}:
  match mc:
    case None{}:
      Arr.C1.Bool.clash.ft({hdv(None{}, NS, c0, F2) == True{} : Bool}, h)
    case Some{+tcs}:
      +A = M.cname_ok(M.slast(tcs))
      +mt = F16.tres(M.sinit(tcs), NS, c0)
      F11.ANDT(A, hdv2(mt, M.slast(tcs), NS, F2), F1.andl(A, hdv2(mt, M.slast(tcs), NS, F1), h),
        HDV2_FR(mt, M.slast(tcs), NS, F1, F2, F1.andr(A, hdv2(mt, M.slast(tcs), NS, F1), h), +tq => +e => fi(M.slast(tcs), tq, e)))

# the current frame's next kid is done
def FS_SH(+td: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +st: List<&2, Fr>, +tq: Nat, +d: String,
    +h: {frok(Fr{td, Fs.Kid{n, i} <> r} <> st, tq, d) == True{} : Bool}) -> {frok(Fr{td, r} <> st, tq, d) == True{} : Bool}:
  +A = Bool.or(Bool.not(Nat.is_eq(td, tq)), Bool.and(Bool.not(String.eq(n, d)), M.kfresh(r, d)))
  F11.ANDT(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d),
    OAR(Bool.not(Nat.is_eq(td, tq)), Bool.not(String.eq(n, d)), M.kfresh(r, d), F1.andl(A, frok(st, tq, d), h)), F1.andr(A, frok(st, tq, d), h))

def HOKU_SHIFT(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat,
    +td: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +st: List<&2, Fr>,
    +h: {hoku(hl, im, ns, NS, c0, Fr{td, Fs.Kid{n, i} <> r} <> st) == True{} : Bool}) -> {hoku(hl, im, ns, NS, c0, Fr{td, r} <> st) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +q, l}, +t}:
      +G1 = {Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, Fr>}
      +G2 = {Fr{td, r} <> st : List<&2, Fr>}
      +D = F22.is_dev(M.nget(ns, j))
      +X = hdv(M.clean(q), NS, c0, G1)
      +Y = F28.hq(M.clean(q), F17.ilook(im, j), NS, c0)
      +Z = hdv(M.clean(q), NS, c0, G2)
      F11.ANDT(Bool.pick(Bool, D, Z, Y), hoku(t, im, ns, NS, c0, G2),
        F21B.PK1(D, X, Y, Z, Y, F1.andl(Bool.pick(Bool, D, X, Y), hoku(t, im, ns, NS, c0, G1), h),
          +e => HDV_FR(M.clean(q), NS, c0, G1, G2, e, +d => +tq => +e2 => FS_SH(td, n, i, r, st, tq, d, e2)), +e => e),
        HOKU_SHIFT(t, im, ns, NS, c0, td, n, i, r, st, F1.andr(Bool.pick(Bool, D, X, Y), hoku(t, im, ns, NS, c0, G1), h)))

def HOKU_DROP(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat,
    +t0: Nat, +ks0: List<&2, Fs.Kid>, +st: List<&2, Fr>,
    +h: {hoku(hl, im, ns, NS, c0, Fr{t0, ks0} <> st) == True{} : Bool}) -> {hoku(hl, im, ns, NS, c0, st) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +q, l}, +t}:
      +G1 = {Fr{t0, ks0} <> st : List<&2, Fr>}
      +D = F22.is_dev(M.nget(ns, j))
      +X = hdv(M.clean(q), NS, c0, G1)
      +Y = F28.hq(M.clean(q), F17.ilook(im, j), NS, c0)
      +Z = hdv(M.clean(q), NS, c0, st)
      F11.ANDT(Bool.pick(Bool, D, Z, Y), hoku(t, im, ns, NS, c0, st),
        F21B.PK1(D, X, Y, Z, Y, F1.andl(Bool.pick(Bool, D, X, Y), hoku(t, im, ns, NS, c0, G1), h),
          +e => HDV_FR(M.clean(q), NS, c0, G1, st, e, +d => +tq => +e2 => F1.andr(Bool.or(Bool.not(Nat.is_eq(t0, tq)), M.kfresh(ks0, d)), frok(st, tq, d), e2)), +e => e),
        HOKU_DROP(t, im, ns, NS, c0, t0, ks0, st, F1.andr(Bool.pick(Bool, D, X, Y), hoku(t, im, ns, NS, c0, G1), h)))

def SDLT_FROK(st: List<&2, Fr>, +td: Nat, +d: String, +h: {sdlt(st, td) == True{} : Bool}) -> {frok(st, td, d) == True{} : Bool}:
  match st:
    case Nil{}:
      {==}
    case Con{Fr{+t, +ks}, +r}:
      +A = Nat.is_lt(t, td)
      F11.ANDT(Bool.or(Bool.not(Nat.is_eq(t, td)), M.kfresh(ks, d)), frok(r, td, d),
        ONF(Nat.is_eq(t, td), M.kfresh(ks, d), F3.LT_NE(t, td, F1.andl(A, sdlt(r, td), h))), SDLT_FROK(r, td, d, F1.andr(A, sdlt(r, td), h)))

def SDLT_UP(st: List<&2, Fr>, +a: Nat, +b: Nat, +h: {sdlt(st, a) == True{} : Bool}, +hab: {Nat.is_lt(a, b) == True{} : Bool}) -> {sdlt(st, b) == True{} : Bool}:
  match st:
    case Nil{}:
      {==}
    case Con{Fr{+t, ks}, +r}:
      +A = Nat.is_lt(t, a)
      F11.ANDT(Nat.is_lt(t, b), sdlt(r, b), F3.LT_TR(t, a, b, F1.andl(A, sdlt(r, a), h), S.LT_NLT(a, b, hab)), SDLT_UP(r, a, b, F1.andr(A, sdlt(r, a), h), hab))

# A step adding Kid{n, L1} to td (next kid of the current frame), a new frame
# for a directory made at nlen NS pushed
# ------------------------------------------------------------------------

def HDV_CORE.c(c: Bool, +tq: Nat, +d: String, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +td: Nat, +n: String, +r: List<&2, Fs.Kid>, +st: List<&2, Fr>,
    +ks2: List<&2, Fs.Kid>, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +dm1: Fs.Meta, +L1: Nat,
    +hc: {Nat.is_eq(td, tq) == c : Bool}, +hg: {F11.grows(NS, NS1) == True{} : Bool},
    +hfr: {F14.ntake(M.nlen(NS), NS1) == M.nset(NS, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hb: {M.nget(NS1, td) == Fs.NDir{dm1, M.kapp(K, Fs.Kid{n, L1})} : Fs.Node},
    +hdir: {M.is_dir(M.nget(NS, tq)) == True{} : Bool}, +hno: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), d)) == True{} : Bool},
    +hf1: {Bool.or(Bool.not(Nat.is_eq(td, tq)), Bool.and(Bool.not(String.eq(n, d)), M.kfresh(r, d))) == True{} : Bool},
    +hf2: {frok(st, tq, d) == True{} : Bool})
    -> {Bool.and(M.is_dir(M.nget(NS1, tq)), Bool.and(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)),
         Bool.and(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d))))) == True{} : Bool}:
  match c:
    case True{}:
      -LK = List<&2, Fs.Kid>
      -MN = Maybe<&2, Nat>
      +hd1 = F11.NG_DIR(M.nget(NS, tq), M.nget(NS1, tq), F11.GROWS_NG(NS, NS1, tq, hg), hdir)
      +lt = F4.ND_LT(NS, tq, hdir)
      +hfL = ONF(Nat.is_eq(M.nlen(NS), tq), M.kfresh(ks2, d), F3.LT_NE2(tq, M.nlen(NS), lt))
      +et = F11.NEQ_S(td, tq, hc)
      +X = Bool.and(Bool.not(String.eq(n, d)), M.kfresh(r, d))
      +hX = ONT(Nat.is_eq(td, tq), X, hf1, hc)
      +hne = F1.nott(String.eq(n, d), F1.andl(Bool.not(String.eq(n, d)), M.kfresh(r, d), hX))
      +eK = Equal.trans(LK, M.kids_of(M.nget(NS, tq)), M.kids_of(M.nget(NS, td)), K,
        Equal.cong(Nat, LK, z => M.kids_of(M.nget(NS, z)), tq, td, Equal.sym(Nat, td, tq, et)),
        Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(NS, td), Fs.NDir{dm, K}, htd))
      +hK = F26.NONE_OF(M.kfind(K, d), Equal.trans(Bool, Maybe.is_none(&2, Nat, M.kfind(K, d)), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), d)), True{},
        Equal.cong(LK, Bool, z => Maybe.is_none(&2, Nat, M.kfind(z, d)), K, M.kids_of(M.nget(NS, tq)), Equal.sym(LK, M.kids_of(M.nget(NS, tq)), K, eK)), hno))
      +K1 = M.kapp(K, Fs.Kid{n, L1})
      +eK1 = Equal.trans(LK, M.kids_of(M.nget(NS1, tq)), M.kids_of(M.nget(NS1, td)), K1,
        Equal.cong(Nat, LK, z => M.kids_of(M.nget(NS1, z)), tq, td, Equal.sym(Nat, td, tq, et)),
        Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(NS1, td), Fs.NDir{dm1, K1}, hb))
      +hk1 = F28.KF_APP_NE(K, n, L1, d, hne, hK)
      +hn1 = Equal.trans(Bool, Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)), Maybe.is_none(&2, Nat, M.kfind(K1, d)), True{},
        Equal.cong(LK, Bool, z => Maybe.is_none(&2, Nat, M.kfind(z, d)), M.kids_of(M.nget(NS1, tq)), K1, eK1),
        Equal.cong(MN, Bool, z => Maybe.is_none(&2, Nat, z), M.kfind(K1, d), None{}, hk1))
      +hR = F18.ORT2(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d), F1.andr(Bool.not(String.eq(n, d)), M.kfresh(r, d), hX))
      F11.ANDT(M.is_dir(M.nget(NS1, tq)), Bool.and(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)),
          Bool.and(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d)))), hd1,
        F11.ANDT(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)),
          Bool.and(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d))), hn1,
          F11.ANDT(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d)), hfL,
            F11.ANDT(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d), hR, hf2))))
    case False{}:
      +hd1 = F11.NG_DIR(M.nget(NS, tq), M.nget(NS1, tq), F11.GROWS_NG(NS, NS1, tq, hg), hdir)
      +lt = F4.ND_LT(NS, tq, hdir)
      +hfL = ONF(Nat.is_eq(M.nlen(NS), tq), M.kfresh(ks2, d), F3.LT_NE2(tq, M.nlen(NS), lt))
      +eN = F27.FR_GET(NS, NS1, td, tq, lt, hc, hfr)
      +hn1 = Equal.trans(Bool, Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), d)), True{},
        Equal.cong(Fs.Node, Bool, z => Maybe.is_none(&2, Nat, M.kfind(M.kids_of(z), d)), M.nget(NS1, tq), M.nget(NS, tq), eN), hno)
      +hR = ONF(Nat.is_eq(td, tq), M.kfresh(r, d), hc)
      F11.ANDT(M.is_dir(M.nget(NS1, tq)), Bool.and(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)),
          Bool.and(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d)))), hd1,
        F11.ANDT(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS1, tq)), d)),
          Bool.and(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d))), hn1,
          F11.ANDT(Bool.or(Bool.not(Nat.is_eq(M.nlen(NS), tq)), M.kfresh(ks2, d)), Bool.and(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d)), hfL,
            F11.ANDT(Bool.or(Bool.not(Nat.is_eq(td, tq)), M.kfresh(r, d)), frok(st, tq, d), hR, hf2))))

def HDV2_ADD(mt: Maybe<&2, Nat>, +cs: List<&2, String>, +d: String, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +st: List<&2, Fr>,
    +ks2: List<&2, Fs.Kid>, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +dm1: Fs.Meta, +L1: Nat,
    +et: {F16.tres(cs, NS, c0) == mt : Maybe<&2, Nat>}, +hg: {F11.grows(NS, NS1) == True{} : Bool},
    +hfr: {F14.ntake(M.nlen(NS), NS1) == M.nset(NS, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hb: {M.nget(NS1, td) == Fs.NDir{dm1, M.kapp(K, Fs.Kid{n, L1})} : Fs.Node},
    +h: {hdv2(mt, d, NS, Fr{td, Fs.Kid{n, i} <> r} <> st) == True{} : Bool})
    -> {hdv2(F16.tres(cs, NS1, c0), d, NS1, Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st) == True{} : Bool}:
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft({hdv2(F16.tres(cs, NS1, c0), d, NS1, Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st) == True{} : Bool}, h)
    case Some{+tq}:
      +F2 = {Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st : List<&2, Fr>}
      +A = M.is_dir(M.nget(NS, tq))
      +B = Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), d))
      +C1 = Bool.or(Bool.not(Nat.is_eq(td, tq)), Bool.and(Bool.not(String.eq(n, d)), M.kfresh(r, d)))
      +h1 = F1.andr(A, Bool.and(B, Bool.and(C1, frok(st, tq, d))), h)
      +h2 = F1.andr(B, Bool.and(C1, frok(st, tq, d)), h1)
      +e1 = F16.TRES_GROW(cs, NS, NS1, c0, tq, hg, et)
      Equal.trans(Bool, hdv2(F16.tres(cs, NS1, c0), d, NS1, F2), hdv2(Some{tq}, d, NS1, F2), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => hdv2(z, d, NS1, F2), F16.tres(cs, NS1, c0), Some{tq}, e1),
        HDV_CORE.c(Nat.is_eq(td, tq), tq, d, NS, NS1, td, n, r, st, ks2, dm, K, dm1, L1, {==}, hg, hfr, htd, hb,
          F1.andl(A, Bool.and(B, Bool.and(C1, frok(st, tq, d))), h), F1.andl(B, Bool.and(C1, frok(st, tq, d)), h1),
          F1.andl(C1, frok(st, tq, d), h2), F1.andr(C1, frok(st, tq, d), h2)))

def HDV_ADD(mc: Maybe<&2, List<&2, String>>, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +st: List<&2, Fr>,
    +ks2: List<&2, Fs.Kid>, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +dm1: Fs.Meta, +L1: Nat,
    +hg: {F11.grows(NS, NS1) == True{} : Bool},
    +hfr: {F14.ntake(M.nlen(NS), NS1) == M.nset(NS, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hb: {M.nget(NS1, td) == Fs.NDir{dm1, M.kapp(K, Fs.Kid{n, L1})} : Fs.Node},
    +h: {hdv(mc, NS, c0, Fr{td, Fs.Kid{n, i} <> r} <> st) == True{} : Bool})
    -> {hdv(mc, NS1, c0, Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st) == True{} : Bool}:
  match mc:
    case None{}:
      Arr.C1.Bool.clash.ft({hdv(None{}, NS1, c0, Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st) == True{} : Bool}, h)
    case Some{+tcs}:
      +A = M.cname_ok(M.slast(tcs))
      +G1 = {Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, Fr>}
      +F2 = {Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st : List<&2, Fr>}
      F11.ANDT(A, hdv2(F16.tres(M.sinit(tcs), NS1, c0), M.slast(tcs), NS1, F2), F1.andl(A, hdv2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), NS, G1), h),
        HDV2_ADD(F16.tres(M.sinit(tcs), NS, c0), M.sinit(tcs), M.slast(tcs), NS, NS1, c0, td, n, i, r, st, ks2, dm, K, dm1, L1, {==}, hg, hfr, htd, hb,
          F1.andr(A, hdv2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), NS, G1), h)))

def HOKU_ADD(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +c0: Nat,
    +td: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +st: List<&2, Fr>, +ks2: List<&2, Fs.Kid>, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +dm1: Fs.Meta, +L1: Nat,
    +hi: {F17.ipre(im, im2) == True{} : Bool}, +hg: {F11.grows(NS, NS1) == True{} : Bool},
    +hfr: {F14.ntake(M.nlen(NS), NS1) == M.nset(NS, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hb: {M.nget(NS1, td) == Fs.NDir{dm1, M.kapp(K, Fs.Kid{n, L1})} : Fs.Node},
    +h: {hoku(hl, im, ns, NS, c0, Fr{td, Fs.Kid{n, i} <> r} <> st) == True{} : Bool})
    -> {hoku(hl, im2, ns, NS1, c0, Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +q, l}, +t}:
      +G1 = {Fr{td, Fs.Kid{n, i} <> r} <> st : List<&2, Fr>}
      +F2 = {Fr{M.nlen(NS), ks2} <> Fr{td, r} <> st : List<&2, Fr>}
      +D = F22.is_dev(M.nget(ns, j))
      +X = hdv(M.clean(q), NS, c0, G1)
      +Y = F28.hq(M.clean(q), F17.ilook(im, j), NS, c0)
      +Z = hdv(M.clean(q), NS1, c0, F2)
      +W = F28.hq(M.clean(q), F17.ilook(im2, j), NS1, c0)
      F11.ANDT(Bool.pick(Bool, D, Z, W), hoku(t, im2, ns, NS1, c0, F2),
        F21B.PK1(D, X, Y, Z, W, F1.andl(Bool.pick(Bool, D, X, Y), hoku(t, im, ns, NS, c0, G1), h),
          +e => HDV_ADD(M.clean(q), NS, NS1, c0, td, n, i, r, st, ks2, dm, K, dm1, L1, hg, hfr, htd, hb, e),
          +e => F28.HQ_GROW(M.clean(q), F17.ilook(im, j), F17.ilook(im2, j), NS, NS1, c0, hg, +k => +e2 => F17.ILOOK_PRE(im, im2, j, k, hi, e2), e)),
        HOKU_ADD(t, im, im2, ns, NS, NS1, c0, td, n, i, r, st, ks2, dm, K, dm1, L1, hi, hg, hfr, htd, hb, F1.andr(Bool.pick(Bool, D, X, Y), hoku(t, im, ns, NS, c0, G1), h)))

# A device's first visit: its entry (path pre ++ n, in td lacking n)
# ------------------------------------------------------------------

def HDV_NEW(+p: String, +cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +r: List<&2, Fs.Kid>, +st: List<&2, Fr>,
    +ec: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>}, +hfr: {M.kfresh(r, n) == True{} : Bool}, +hsd: {sdlt(st, td) == True{} : Bool})
    -> {hdv(M.clean(p), NS, c0, Fr{td, r} <> st) == True{} : Bool}:
  -MC = Maybe<&2, List<&2, String>>
  +S = M.sapp(cs, [n])
  +F = {Fr{td, r} <> st : List<&2, Fr>}
  +e0 = Equal.cong(MC, Bool, z => hdv(z, NS, c0, F), M.clean(p), Some{S}, ec)
  +e1 = Equal.cong(String, Bool, z => Bool.and(M.cname_ok(z), hdv2(F16.tres(M.sinit(S), NS, c0), z, NS, F)), M.slast(S), n, F7.SLAST_SNOC(cs, n))
  +e2 = Equal.cong(List<&2, String>, Bool, z => Bool.and(M.cname_ok(n), hdv2(F16.tres(z, NS, c0), n, NS, F)), M.sinit(S), cs, F7.SINIT_SNOC(cs, n))
  +e3 = Equal.cong(Maybe<&2, Nat>, Bool, z => Bool.and(M.cname_ok(n), hdv2(z, n, NS, F)), F16.tres(cs, NS, c0), Some{td}, htr)
  +hdt = Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(NS, td), Fs.NDir{dm, K}, htd)
  +hno = Equal.trans(Bool, Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, td)), n)), Maybe.is_none(&2, Nat, M.kfind(K, n)), True{},
    Equal.cong(Fs.Node, Bool, z => Maybe.is_none(&2, Nat, M.kfind(M.kids_of(z), n)), M.nget(NS, td), Fs.NDir{dm, K}, htd),
    Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_none(&2, Nat, z), M.kfind(K, n), None{}, hk))
  +R = Bool.or(Bool.not(Nat.is_eq(td, td)), M.kfresh(r, n))
  +fin = F11.ANDT(M.cname_ok(n), hdv2(Some{td}, n, NS, F), hcn,
    F11.ANDT(M.is_dir(M.nget(NS, td)), Bool.and(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, td)), n)), Bool.and(R, frok(st, td, n))), hdt,
      F11.ANDT(Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, td)), n)), Bool.and(R, frok(st, td, n)), hno,
        F11.ANDT(R, frok(st, td, n), F18.ORT2(Bool.not(Nat.is_eq(td, td)), M.kfresh(r, n), hfr), SDLT_FROK(st, td, n, hsd)))))
  Equal.trans(Bool, hdv(M.clean(p), NS, c0, F), hdv(Some{S}, NS, c0, F), True{}, e0,
    Equal.trans(Bool, Bool.and(M.cname_ok(M.slast(S)), hdv2(F16.tres(M.sinit(S), NS, c0), M.slast(S), NS, F)), Bool.and(M.cname_ok(n), hdv2(F16.tres(M.sinit(S), NS, c0), n, NS, F)), True{}, e1,
      Equal.trans(Bool, Bool.and(M.cname_ok(n), hdv2(F16.tres(M.sinit(S), NS, c0), n, NS, F)), Bool.and(M.cname_ok(n), hdv2(F16.tres(cs, NS, c0), n, NS, F)), True{}, e2,
        Equal.trans(Bool, Bool.and(M.cname_ok(n), hdv2(F16.tres(cs, NS, c0), n, NS, F)), Bool.and(M.cname_ok(n), hdv2(Some{td}, n, NS, F)), True{}, e3, fin))))

# A memory path found for i
# -------------------------

def hent(+q: String, +i: Nat, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>) -> Bool:
  Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), hdv(M.clean(q), NS, c0, st), F28.hq(M.clean(q), F17.ilook(im, i), NS, c0))

def HUF.c(c: Bool, +j: Nat, +p: String, +t: List<&2, M.Hl>, +i: Nat, +q: String, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>,
    +hc: {Nat.is_eq(j, i) == c : Bool}, +hh: {hent(p, j, im, ns, NS, c0, st) == True{} : Bool},
    +hf: {Bool.pick(Maybe<&2, String>, c, Some{p}, M.hfind(t, i)) == Some{q} : Maybe<&2, String>},
    ih: @+hf2: {M.hfind(t, i) == Some{q} : Maybe<&2, String>} -> {hent(q, i, im, ns, NS, c0, st) == True{} : Bool})
    -> {hent(q, i, im, ns, NS, c0, st) == True{} : Bool}:
  match c:
    case True{}:
      +ej = F11.NEQ_S(j, i, hc)
      +ep = F30.SINJ(p, q, hf)
      Equal.trans(Bool, hent(q, i, im, ns, NS, c0, st), hent(p, j, im, ns, NS, c0, st), True{},
        Equal.trans(Bool, hent(q, i, im, ns, NS, c0, st), hent(p, i, im, ns, NS, c0, st), hent(p, j, im, ns, NS, c0, st),
          Equal.cong(String, Bool, z => hent(z, i, im, ns, NS, c0, st), q, p, Equal.sym(String, p, q, ep)),
          Equal.cong(Nat, Bool, z => hent(p, z, im, ns, NS, c0, st), i, j, Equal.sym(Nat, j, i, ej))),
        hh)
    case False{}:
      ih(hf)

def HOKU_FIND(hl: List<&2, M.Hl>, +i: Nat, +q: String, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>,
    +h: {hoku(hl, im, ns, NS, c0, st) == True{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>})
    -> {hent(q, i, im, ns, NS, c0, st) == True{} : Bool}:
  match hl:
    case Nil{}:
      F30.MCLS({hent(q, i, im, ns, NS, c0, st) == True{} : Bool}, q, hf)
    case Con{M.Hl{+j, +p, l}, +t}:
      +A = hent(p, j, im, ns, NS, c0, st)
      HUF.c(Nat.is_eq(j, i), j, p, t, i, q, im, ns, NS, c0, st, {==}, F1.andl(A, hoku(t, im, ns, NS, c0, st), h), hf,
        +hf2 => HOKU_FIND(t, i, q, im, ns, NS, c0, st, F1.andr(A, hoku(t, im, ns, NS, c0, st), h), hf2))

def HENT_ND(+q: String, +i: Nat, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>,
    +hv: {F22.is_dev(M.nget(ns, i)) == False{} : Bool}, +h: {hent(q, i, im, ns, NS, c0, st) == True{} : Bool})
    -> {F28.hq(M.clean(q), F17.ilook(im, i), NS, c0) == True{} : Bool}:
  +X = hdv(M.clean(q), NS, c0, st)
  +Y = F28.hq(M.clean(q), F17.ilook(im, i), NS, c0)
  Equal.trans(Bool, Y, Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), X, Y), True{},
    Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, X, Y), False{}, F22.is_dev(M.nget(ns, i)), Equal.sym(Bool, F22.is_dev(M.nget(ns, i)), False{}, hv)), h)

def HENT_D(+q: String, +i: Nat, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>,
    +hv: {F22.is_dev(M.nget(ns, i)) == True{} : Bool}, +h: {hent(q, i, im, ns, NS, c0, st) == True{} : Bool})
    -> {hdv(M.clean(q), NS, c0, st) == True{} : Bool}:
  +X = hdv(M.clean(q), NS, c0, st)
  +Y = F28.hq(M.clean(q), F17.ilook(im, i), NS, c0)
  Equal.trans(Bool, X, Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), X, Y), True{},
    Equal.cong(Bool, Bool, z => Bool.pick(Bool, z, X, Y), True{}, F22.is_dev(M.nget(ns, i)), Equal.sym(Bool, F22.is_dev(M.nget(ns, i)), True{}, hv)), h)

# Owners of the annotated directories
# -----------------------------------

def own(+m: Fs.Meta, +u: U32, +g: U32) -> Bool:
  Bool.and(U32.is_eq(M.m_uid(m), u), U32.is_eq(M.m_gid(m), g))

def MTO(m: Fs.Meta, +tn: U64.U64, +u: U32, +g: U32) -> {own(M.m_time(m, tn), u, g) == own(m, u, g) : Bool}:
  match m:
    case Fs.Meta{md, t, x, a, b}:
      {==}

def AO1.c(c: Bool, +j: Nat, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +K1: List<&2, Fs.Kid>, +tn: U64.U64, +u: U32, +g: U32,
    +hc: {Nat.is_eq(td, j) == c : Bool}, +hlt: {Nat.is_lt(j, M.nlen(NS)) == True{} : Bool},
    +hfr: {F14.ntake(M.nlen(NS), NS1) == M.nset(NS, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hb: {M.nget(NS1, td) == Fs.NDir{M.m_time(dm, tn), K1} : Fs.Node})
    -> {own(M.meta_of(M.nget(NS1, j)), u, g) == own(M.meta_of(M.nget(NS, j)), u, g) : Bool}:
  match c:
    case True{}:
      +et = F11.NEQ_S(td, j, hc)
      Equal.trans(Bool, own(M.meta_of(M.nget(NS1, j)), u, g), own(M.meta_of(M.nget(NS1, td)), u, g), own(M.meta_of(M.nget(NS, j)), u, g),
        Equal.cong(Nat, Bool, z => own(M.meta_of(M.nget(NS1, z)), u, g), j, td, Equal.sym(Nat, td, j, et)),
        Equal.trans(Bool, own(M.meta_of(M.nget(NS1, td)), u, g), own(M.m_time(dm, tn), u, g), own(M.meta_of(M.nget(NS, j)), u, g),
          Equal.cong(Fs.Node, Bool, z => own(M.meta_of(z), u, g), M.nget(NS1, td), Fs.NDir{M.m_time(dm, tn), K1}, hb),
          Equal.trans(Bool, own(M.m_time(dm, tn), u, g), own(dm, u, g), own(M.meta_of(M.nget(NS, j)), u, g), MTO(dm, tn, u, g),
            Equal.trans(Bool, own(dm, u, g), own(M.meta_of(M.nget(NS, td)), u, g), own(M.meta_of(M.nget(NS, j)), u, g),
              Equal.cong(Fs.Node, Bool, z => own(M.meta_of(z), u, g), Fs.NDir{dm, K}, M.nget(NS, td), Equal.sym(Fs.Node, M.nget(NS, td), Fs.NDir{dm, K}, htd)),
              Equal.cong(Nat, Bool, z => own(M.meta_of(M.nget(NS, z)), u, g), td, j, et)))))
    case False{}:
      Equal.cong(Fs.Node, Bool, z => own(M.meta_of(z), u, g), M.nget(NS1, j), M.nget(NS, j), F27.FR_GET(NS, NS1, td, j, hlt, hc, hfr))

# a step at td (its metadata only re-timed) keeps the annotated owners
def AOWN_ADD(ans: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +K1: List<&2, Fs.Kid>, +tn: U64.U64, +u: U32, +g: U32,
    +hfr: {F14.ntake(M.nlen(NS), NS1) == M.nset(NS, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node}, +hb: {M.nget(NS1, td) == Fs.NDir{M.m_time(dm, tn), K1} : Fs.Node},
    +ha: {F24.adir(ans, NS) == True{} : Bool}, +h: {aown(ans, NS, u, g) == True{} : Bool}) -> {aown(ans, NS1, u, g) == True{} : Bool}:
  match ans:
    case Nil{}:
      {==}
    case Con{F13.Ip{p, +j}, +r}:
      +A = own(M.meta_of(M.nget(NS, j)), u, g)
      +D = M.is_dir(M.nget(NS, j))
      +hlt = F4.ND_LT(NS, j, F1.andl(D, F24.adir(r, NS), ha))
      F11.ANDT(own(M.meta_of(M.nget(NS1, j)), u, g), aown(r, NS1, u, g),
        Equal.trans(Bool, own(M.meta_of(M.nget(NS1, j)), u, g), A, True{}, AO1.c(Nat.is_eq(td, j), j, NS, NS1, td, dm, K, K1, tn, u, g, {==}, hlt, hfr, htd, hb),
          F1.andl(A, aown(r, NS, u, g), h)),
        AOWN_ADD(r, NS, NS1, td, dm, K, K1, tn, u, g, hfr, htd, hb, F1.andr(D, F24.adir(r, NS), ha), F1.andr(A, aown(r, NS, u, g), h)))

# setting a node no annotation names keeps them
def AOWN_SET(ans: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +j: Nat, +n: Fs.Node, +U: U32, +G: U32, +hf: {F19.tfresh(ans, j) == True{} : Bool},
    +h: {aown(ans, NS, U, G) == True{} : Bool}) -> {aown(ans, M.nset(NS, j, n), U, G) == True{} : Bool}:
  match ans:
    case Nil{}:
      {==}
    case Con{F13.Ip{p, +k}, +r}:
      +A = own(M.meta_of(M.nget(NS, k)), U, G)
      +B = Bool.not(Nat.is_eq(k, j))
      +e = F1.ngs_ne(NS, j, k, n, EQ_SYMF(k, j, F1.nott(Nat.is_eq(k, j), F1.andl(B, F19.tfresh(r, j), hf))))
      F11.ANDT(own(M.meta_of(M.nget(M.nset(NS, j, n), k)), U, G), aown(r, M.nset(NS, j, n), U, G),
        Equal.trans(Bool, own(M.meta_of(M.nget(M.nset(NS, j, n), k)), U, G), A, True{},
          Equal.cong(Fs.Node, Bool, z => own(M.meta_of(z), U, G), M.nget(M.nset(NS, j, n), k), M.nget(NS, k), e), F1.andl(A, aown(r, NS, U, G), h)),
        AOWN_SET(r, NS, j, n, U, G, F1.andr(B, F19.tfresh(r, j), hf), F1.andr(A, aown(r, NS, U, G), h)))

# The memory's kinds, not as root (hktu == hksu)
# ----------------------------------------------

def HKG.c(c: Bool, +i: Nat, +q: String, +t: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +c0: Nat, +st: List<&2, Fr>, +hi: {F17.ipre(im, im2) == True{} : Bool},
    +hn: {F14.ntake(M.nlen(NS), F17.ndl(NS2)) == F17.ndl(NS) : List<&2, Fs.Node>},
    +he: {Bool.pick(Bool, c, hdv(M.clean(q), NS, c0, st), F28.hq(M.clean(q), F17.ilook(im, i), NS, c0)) == True{} : Bool},
    +et: {F22.hktu(t, im2, ns, NS2) == F22.hktu(t, im, ns, NS) : List<&2, Fs.EKind>})
    -> {Bool.pick(List<&2, Fs.EKind>, c, F22.hktu(t, im2, ns, NS2), F21A.hk1(F17.ilook(im2, i), NS2) <> F22.hktu(t, im2, ns, NS2))
        == Bool.pick(List<&2, Fs.EKind>, c, F22.hktu(t, im, ns, NS), F21A.hk1(F17.ilook(im, i), NS) <> F22.hktu(t, im, ns, NS)) : List<&2, Fs.EKind>}:
  match c:
    case True{}:
      et
    case False{}:
      -L = List<&2, Fs.EKind>
      +eh = F31.HK1_GROW(F17.ilook(im, i), F17.ilook(im2, i), NS, NS2, +j => +e => F17.ILOOK_PRE(im, im2, i, j, hi, e), hn,
        F31.HQ_NF(M.clean(q), F17.ilook(im, i), NS, c0, he))
      +a = F21A.hk1(F17.ilook(im2, i), NS2)
      +b = F21A.hk1(F17.ilook(im, i), NS)
      Equal.trans(L, a <> F22.hktu(t, im2, ns, NS2), b <> F22.hktu(t, im2, ns, NS2), b <> F22.hktu(t, im, ns, NS),
        Equal.cong(Fs.EKind, L, z => z <> F22.hktu(t, im2, ns, NS2), a, b, eh),
        Equal.cong(L, L, z => b <> z, F22.hktu(t, im2, ns, NS2), F22.hktu(t, im, ns, NS), et))

def HKU_GROW(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +c0: Nat, +st: List<&2, Fr>,
    +hi: {F17.ipre(im, im2) == True{} : Bool},
    +hn: {F14.ntake(M.nlen(NS), F17.ndl(NS2)) == F17.ndl(NS) : List<&2, Fs.Node>},
    +h: {hoku(hl, im, ns, NS, c0, st) == True{} : Bool}) -> {F22.hktu(hl, im2, ns, NS2) == F22.hktu(hl, im, ns, NS) : List<&2, Fs.EKind>}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+i, +q, +l}, +t}:
      +A = Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), hdv(M.clean(q), NS, c0, st), F28.hq(M.clean(q), F17.ilook(im, i), NS, c0))
      HKG.c(F22.is_dev(M.nget(ns, i)), i, q, t, im, im2, ns, NS, NS2, c0, st, hi, hn, F1.andl(A, hoku(t, im, ns, NS, c0, st), h),
        HKU_GROW(t, im, im2, ns, NS, NS2, c0, st, hi, hn, F1.andr(A, hoku(t, im, ns, NS, c0, st), h)))

# a first visit of a non-device: its image shows the source kind owned by the runner
def HKU_PUSH(+hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +i: Nat, +p: String, +l: Nat, +L: Nat, +N: Fs.Node,
    +hv: {F22.is_dev(M.nget(ns, i)) == False{} : Bool},
    +hL: {F17.ilook(im2, i) == Some{L} : Maybe<&2, Nat>}, +hN: {M.nget(NS2, L) == N : Fs.Node},
    +hd: {M.is_dir(N) == False{} : Bool},
    +hk: {M.ekind(N) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg) : Fs.EKind},
    +ht: {F22.hktu(hl, im2, ns, NS2) == F22.hktu(hl, im, ns, NS) : List<&2, Fs.EKind>},
    +h: {F22.hktu(hl, im, ns, NS) == F22.hksu(hl, ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {F22.hktu(M.Hl{i, p, l} <> hl, im2, ns, NS2) == F22.hksu(M.Hl{i, p, l} <> hl, ns, us, gs, eu, eg) : List<&2, Fs.EKind>}:
  -LK = List<&2, Fs.EKind>
  +D = F22.is_dev(M.nget(ns, i))
  +a = F21A.hk1(F17.ilook(im2, i), NS2)
  +b = M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg)
  +T1 = F22.hktu(hl, im2, ns, NS2)
  +T2 = F22.hksu(hl, ns, us, gs, eu, eg)
  +e1 = Equal.trans(Fs.EKind, a, M.ekind(F17.nd(M.nget(NS2, L))), b,
    Equal.cong(Maybe<&2, Nat>, Fs.EKind, z => F21A.hk1(z, NS2), F17.ilook(im2, i), Some{L}, hL),
    Equal.trans(Fs.EKind, M.ekind(F17.nd(M.nget(NS2, L))), M.ekind(F17.nd(N)), b,
      Equal.cong(Fs.Node, Fs.EKind, z => M.ekind(F17.nd(z)), M.nget(NS2, L), N, hN),
      Equal.trans(Fs.EKind, M.ekind(F17.nd(N)), M.ekind(N), b, Equal.cong(Fs.Node, Fs.EKind, z => M.ekind(z), F17.nd(N), N, F31.NDN(N, hd)), hk)))
  +emid = Equal.trans(LK, a <> T1, b <> T1, b <> T2, Equal.cong(Fs.EKind, LK, z => z <> T1, a, b, e1),
    Equal.cong(LK, LK, z => b <> z, T1, T2, Equal.trans(LK, T1, F22.hktu(hl, im, ns, NS), T2, ht, h)))
  Equal.trans(LK, Bool.pick(LK, D, T1, a <> T1), a <> T1, Bool.pick(LK, D, T2, b <> T2),
    Equal.cong(Bool, LK, z => Bool.pick(LK, z, T1, a <> T1), D, False{}, hv),
    Equal.trans(LK, a <> T1, b <> T2, Bool.pick(LK, D, T2, b <> T2), emid,
      Equal.cong(Bool, LK, z => Bool.pick(LK, z, T2, b <> T2), False{}, D, Equal.sym(Bool, D, False{}, hv))))

# a device's first visit: skipped on both sides
def HKU_DEV(+hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +i: Nat, +p: String, +l: Nat, +hv: {F22.is_dev(M.nget(ns, i)) == True{} : Bool},
    +h: {F22.hktu(hl, im, ns, NS) == F22.hksu(hl, ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {F22.hktu(M.Hl{i, p, l} <> hl, im, ns, NS) == F22.hksu(M.Hl{i, p, l} <> hl, ns, us, gs, eu, eg) : List<&2, Fs.EKind>}:
  -LK = List<&2, Fs.EKind>
  +D = F22.is_dev(M.nget(ns, i))
  +a = F21A.hk1(F17.ilook(im, i), NS)
  +b = M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg)
  +T1 = F22.hktu(hl, im, ns, NS)
  +T2 = F22.hksu(hl, ns, us, gs, eu, eg)
  Equal.trans(LK, Bool.pick(LK, D, T1, a <> T1), T1, Bool.pick(LK, D, T2, b <> T2),
    Equal.cong(Bool, LK, z => Bool.pick(LK, z, T1, a <> T1), D, True{}, hv),
    Equal.trans(LK, T1, T2, Bool.pick(LK, D, T2, b <> T2), h,
      Equal.cong(Bool, LK, z => Bool.pick(LK, z, T2, b <> T2), True{}, D, Equal.sym(Bool, D, True{}, hv))))

# The deferred pass, not as root
# ------------------------------

def FD.hu(+m: Fs.Meta, +un: String, +gn: String, +j: Nat, +i: Nat, +q: String, +NS: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +u: U32, +g: U32, +k: U32, +t: U64.U64, +ns: List<&2, Fs.Node>,
    +ehd: {M.Df{[], m, un, gn} == M.Df{[], F21A.dkx(M.meta_of(M.nget(ns, i)), q, us, gs), M.acct_name(us, M.m_uid(M.meta_of(M.nget(ns, i)))), M.acct_name(gs, M.m_gid(M.meta_of(M.nget(ns, i))))} : M.Df},
    +hm: {M.meta_ok(M.meta_of(M.nget(ns, i))) == True{} : Bool}, +hr: {U32.is_eq(u, 0) == False{} : Bool},
    +ho: {own(M.meta_of(M.nget(NS, j)), u, g) == True{} : Bool})
    -> {F4.xm(Fs.World{NS, rt, c, us, gs, u, g, k, t}, m, un, gn, True{}, M.meta_of(M.nget(NS, j))) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), q, us, gs), u, g) : Fs.Meta}:
  +W = {Fs.World{NS, rt, c, us, gs, u, g, k, t} : Fs.World}
  +b = M.meta_of(M.nget(NS, j))
  +Mi = M.meta_of(M.nget(ns, i))
  +kp = M.ns_keep(String.append(q, "/"), 53, Mi, M.acct_name(us, M.m_uid(Mi)), M.acct_name(gs, M.m_gid(Mi)), "", 0, 0)
  +Mx = F21A.dkx(Mi, q, us, gs)
  +em = Equal.cong(M.Df, Fs.Meta, z => F25.df_m(z), M.Df{[], m, un, gn}, M.Df{[], Mx, M.acct_name(us, M.m_uid(Mi)), M.acct_name(gs, M.m_gid(Mi))}, ehd)
  +eu = Nt.ueq(M.m_uid(b), u, F1.andl(U32.is_eq(M.m_uid(b), u), U32.is_eq(M.m_gid(b), g), ho))
  +eg = Nt.ueq(M.m_gid(b), g, F1.andr(U32.is_eq(M.m_uid(b), u), U32.is_eq(M.m_gid(b), g), ho))
  Equal.trans(Fs.Meta, F4.xm(W, m, un, gn, True{}, b), F4.xm(W, Mx, un, gn, True{}, b), M.m_own(Mx, u, g),
    Equal.cong(Fs.Meta, Fs.Meta, z => F4.xm(W, z, un, gn, True{}, b), m, Mx, em),
    Equal.trans(Fs.Meta, F4.xm(W, Mx, un, gn, True{}, b), M.m_own(Mx, M.m_uid(b), M.m_gid(b)), M.m_own(Mx, u, g),
      F15.XM_U(W, Mx, un, gn, b, hr, F29.ZNS_OK(Mi, kp, hm)),
      Equal.trans(Fs.Meta, M.m_own(Mx, M.m_uid(b), M.m_gid(b)), M.m_own(Mx, u, M.m_gid(b)), M.m_own(Mx, u, g),
        Equal.cong(U32, Fs.Meta, z => M.m_own(Mx, z, M.m_gid(b)), M.m_uid(b), u, eu),
        Equal.cong(U32, Fs.Meta, z => M.m_own(Mx, u, z), M.m_gid(b), g, eg))))

# FINW_DMKU: after the pass (not as root), each directory pair's target has
# its source's entry metadata at the pair's path, owned by the runner
def FINW_DMKU(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, dp: List<&2, F13.Ip>, dpp: List<&2, String>, +NS: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +u: U32, +g: U32, +k: U32, +t: U64.U64, +ns: List<&2, Fs.Node>,
    +hd: {F25.dja(dfs, ans, dp) == True{} : Bool}, +he: {F25.dfx(dfs) == F25.dfy(dp, dpp, ns, us, gs) : List<&2, M.Df>}, +hT: {F19.tdist(ans) == True{} : Bool},
    +hA: {F24.adir(ans, NS) == True{} : Bool}, +hm: {F25.mok(dp, ns) == True{} : Bool}, +hr: {U32.is_eq(u, 0) == False{} : Bool},
    +hO: {aown(ans, NS, u, g) == True{} : Bool})
    -> {F20.dmk(dp, Fs.nodes(F13.finw(dfs, ans, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F22.dmxu(dp, dpp, ns, us, gs, u, g) : List<&2, Fs.Meta>}:
  match dfs, ans, dp, dpp:
    case Nil{}, Nil{}, Nil{}, dpp:
      {==}
    case Nil{}, Nil{}, Con{x, q}, dpp:
      Arr.C1.Bool.clash.ft({F20.dmk(Con{x, q}, Fs.nodes(F13.finw(Nil{}, Nil{}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F22.dmxu(Con{x, q}, dpp, ns, us, gs, u, g) : List<&2, Fs.Meta>}, hd)
    case Nil{}, Con{a, r}, dp, dpp:
      Arr.C1.Bool.clash.ft({F20.dmk(dp, Fs.nodes(F13.finw(Nil{}, Con{a, r}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F22.dmxu(dp, dpp, ns, us, gs, u, g) : List<&2, Fs.Meta>}, hd)
    case Con{d, r0}, Nil{}, dp, dpp:
      Arr.C1.Bool.clash.ft({F20.dmk(dp, Fs.nodes(F13.finw(Con{d, r0}, Nil{}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F22.dmxu(dp, dpp, ns, us, gs, u, g) : List<&2, Fs.Meta>}, hd)
    case Con{d, r0}, Con{a, r}, Nil{}, dpp:
      {==}
    case Con{+d, +r0}, Con{a, r}, Con{+x, +q}, Nil{}:
      Arr.C1.Bool.clash.ft({F20.dmk(Con{x, q}, Fs.nodes(F13.finw(Con{d, r0}, Con{a, r}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F22.dmxu(Con{x, q}, Nil{}, ns, us, gs, u, g) : List<&2, Fs.Meta>},
        Equal.cong(List<&2, M.Df>, Bool, z => F25.dnil(z), F25.dfx(Con{d, r0}), F25.dfy(Con{x, q}, Nil{}, ns, us, gs), he))
    case Con{M.Df{+cs, +m, +un, +gn}, +r0}, Con{F13.Ip{+p, +j}, +r}, Con{F13.Ip{+i, +j2}, +q}, Con{+pq, +rq}:
      -LM = List<&2, Fs.Meta>
      -LD = List<&2, M.Df>
      +W = {Fs.World{NS, rt, c, us, gs, u, g, k, t} : Fs.World}
      +n = {Fs.NDir{F4.xm(W, m, un, gn, True{}, M.meta_of(M.nget(NS, j))), M.kids_of(M.nget(NS, j))} : Fs.Node}
      +NS1 = M.nset(NS, j, n)
      +W1 = {Fs.World{NS1, rt, c, us, gs, u, g, k, t} : Fs.World}
      +NSF = Fs.nodes(F13.finw(r0, r, W1))
      +Mi = M.meta_of(M.nget(ns, i))
      +Mx = M.m_own(F21A.dkx(Mi, pq, us, gs), u, g)
      +D = M.is_dir(M.nget(NS, j))
      +hD = F1.andl(D, F24.adir(r, NS), hA)
      +O = own(M.meta_of(M.nget(NS, j)), u, g)
      +ej = Equal.sym(Nat, j, j2, F11.NEQ_S(j, j2, F1.andl(Nat.is_eq(j, j2), F25.dja(r0, r, q), hd)))
      +es = F24.SH_SET(NS, j, n, F24.SH_DK(M.nget(NS, j), F4.xm(W, m, un, gn, True{}, M.meta_of(M.nget(NS, j))), hD))
      +ehd = Equal.cong(LD, M.Df, z => F25.dfhd(z), F25.dfx(Con{M.Df{cs, m, un, gn}, r0}), F25.dfy(Con{F13.Ip{i, j2}, q}, Con{pq, rq}, ns, us, gs), he)
      +etl = Equal.cong(LD, LD, z => F25.dftl(z), F25.dfx(Con{M.Df{cs, m, un, gn}, r0}), F25.dfy(Con{F13.Ip{i, j2}, q}, Con{pq, rq}, ns, us, gs), he)
      +hTf = F1.andl(F19.tfresh(r, j), F19.tdist(r), hT)
      +h1 = Equal.trans(Fs.Node, M.nget(NSF, j2), M.nget(NSF, j), M.nget(NS1, j),
        Equal.cong(Nat, Fs.Node, z => M.nget(NSF, z), j2, j, ej),
        F25.FINW_OTHER(r0, r, W1, j, hTf))
      +h2 = Equal.trans(Fs.Node, M.nget(NSF, j2), M.nget(NS1, j), n, h1, F1.ngs_eq(NS, j, n, F4.ND_LT(NS, j, hD)))
      +eh = Equal.trans(Fs.Meta, M.meta_of(M.nget(NSF, j2)), M.meta_of(n), Mx,
        Equal.cong(Fs.Node, Fs.Meta, z => M.meta_of(z), M.nget(NSF, j2), n, h2),
        FD.hu(m, un, gn, j, i, pq, NS, rt, c, us, gs, u, g, k, t, ns, ehd, F1.andl(M.meta_ok(Mi), F25.mok(q, ns), hm), hr, F1.andl(O, aown(r, NS, u, g), hO)))
      +ih = FINW_DMKU(r0, r, q, rq, NS1, rt, c, us, gs, u, g, k, t, ns, F1.andr(Nat.is_eq(j, j2), F25.dja(r0, r, q), hd), etl, F1.andr(F19.tfresh(r, j), F19.tdist(r), hT),
        F24.ADIR_SH(r, NS1, NS, es, F1.andr(D, F24.adir(r, NS), hA)), F1.andr(M.meta_ok(Mi), F25.mok(q, ns), hm), hr,
        AOWN_SET(r, NS, j, n, u, g, hTf, F1.andr(O, aown(r, NS, u, g), hO)))
      Equal.trans(LM, M.meta_of(M.nget(NSF, j2)) <> F20.dmk(q, NSF), Mx <> F20.dmk(q, NSF), Mx <> F22.dmxu(q, rq, ns, us, gs, u, g),
        Equal.cong(Fs.Meta, LM, z => z <> F20.dmk(q, NSF), M.meta_of(M.nget(NSF, j2)), Mx, eh),
        Equal.cong(LM, LM, z => Mx <> z, F20.dmk(q, NSF), F22.dmxu(q, rq, ns, us, gs, u, g), ih))

# The steps, not as root
# ----------------------

def MSU(m: Fs.Meta, b: Fs.Meta, +X: U32, +Y: U32)
    -> {M.m_sym(M.meta_set(b, False{}, False{}, X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))) == M.m_own(M.m_sym(m), M.m_uid(b), M.m_gid(b)) : Fs.Meta}:
  match m:
    case Fs.Meta{+md, +t, +x, u, g}:
      match b:
        case Fs.Meta{bm, bt, bx, +bu, +bg}:
          {==}

# not as root, a symlink's metadata is its entry's, owned by the runner
def XMS_U(+W: Fs.World, +m: Fs.Meta, +un: String, +gn: String, +b: Fs.Meta, +hr: {M.is_root(W) == False{} : Bool})
    -> {M.m_sym(F4.xm(W, m, un, gn, False{}, b)) == M.m_own(M.m_sym(m), M.m_uid(b), M.m_gid(b)) : Fs.Meta}:
  +X = M.x_uid(W, un, m)
  +Y = M.x_gid(W, gn, m)
  Equal.trans(Fs.Meta, M.m_sym(M.meta_set(b, M.is_root(W), M.is_root(W), X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))),
    M.m_sym(M.meta_set(b, False{}, False{}, X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))), M.m_own(M.m_sym(m), M.m_uid(b), M.m_gid(b)),
    Equal.cong(Bool, Fs.Meta, z => M.m_sym(M.meta_set(b, z, z, X, Y, False{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m))), M.is_root(W), False{}, hr),
    MSU(m, b, X, Y))

# a non-device's first visit, not as root: its node shows its entry's kind owned by the runner
def STEP_NDU.k(o: Fs.Node, +w: Fs.World, +i: Nat, +p: String, +cs: List<&2, String>, +n: String,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +dfs: List<&2, M.Df>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hv: {F22.is_dev(o) == False{} : Bool}, +hm: {M.meta_ok(M.meta_of(o)) == True{} : Bool},
    +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(M.sapp(cs, [n])), NS, c0, td),
    +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, M.slast(M.sapp(cs, [n]))) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(M.sapp(cs, [n]))) == True{} : Bool},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs))
    -> F30.NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, o, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, n, dfs,
         M.k_own(M.kx(M.ekind(o), p, M.acct_name(Fs.users(w), M.m_uid(M.meta_of(o))), M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(o)))), eu, eg)):
  match o:
    case Fs.NDir{m, ks}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      F30.NDK(F30.NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hl}))), X0), W, td, n, dfs, M.k_own(M.kx(Fs.EDir{m}, p, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))), eu, eg)), hd)
    case Fs.NFree{}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      F30.NDK(F30.NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NFree{}, i, p, w, M.Va{xs, hl}))), X0), W, td, n, dfs, M.k_own(M.kx(Fs.ELink{""}, p, M.acct_name(Fs.users(w), M.m_uid(M.meta_of(Fs.NFree{}))), M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(Fs.NFree{})))), eu, eg)), hfr)
    case Fs.NDev{m, bk, x, y}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      F30.NDK(F30.NDR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NDev{m, bk, x, y}, i, p, w, M.Va{xs, hl}))), X0), W, td, n, dfs, M.k_own(M.kx(Fs.EDev{m, bk, x, y}, p, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))), eu, eg)), hv)
    case Fs.NReg{+m, +d}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +kp = M.ns_keep(p, 48, m, un, gn, "", 0, 0)
      +Mz = M.zns(m, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.EReg{Mz, d}}, un, gn} : Fs.Xe}
      +b = M.new_meta(W, 384)
      +N = {Fs.NReg{F4.xm(W, Mz, un, gn, True{}, b), d} : Fs.Node}
      +V = M.vemit(False{}, Fs.NReg{m, d}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.EReg{m, d}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +em = F15.XM_U(W, Mz, un, gn, b, hr, F29.ZNS_OK(m, kp, hm))
      (N, (F30.NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_REG(p, Mz, d, un, gn, W, F, dfs, cs2, td, dm, K, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EReg{z, d}, F4.xm(W, Mz, un, gn, True{}, b), M.m_own(Mz, eu, eg), em), {==})))
    case Fs.NSym{+m, +tg}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +ms = M.m_sym(m)
      +kp = M.ns_keep(p, 50, ms, un, gn, tg, 0, 0)
      +Mz = M.zns(ms, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.ESym{Mz, tg}}, un, gn} : Fs.Xe}
      +b = M.meta_of(F5.sym_node(W, tg))
      +N = F5.lmn(W, F5.sym_node(W, tg), False{}, Mz, un, gn)
      +V = M.vemit(False{}, Fs.NSym{m, tg}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.ESym{ms, tg}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +em = Equal.trans(Fs.Meta, M.m_sym(F4.xm(W, Mz, un, gn, False{}, b)), M.m_own(M.m_sym(Mz), eu, eg), M.m_own(Mz, eu, eg),
        XMS_U(W, Mz, un, gn, b, hr),
        Equal.cong(Fs.Meta, Fs.Meta, z => M.m_own(z, eu, eg), M.m_sym(Mz), Mz, F29.MSYM_ZNS(m, kp)))
      (N, (F30.NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_SYM(p, Mz, tg, un, gn, W, F, dfs, cs2, td, dm, K, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.ESym{z, tg}, M.m_sym(F4.xm(W, Mz, un, gn, False{}, b)), M.m_own(Mz, eu, eg), em), {==})))
    case Fs.NFifo{+m}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +F = M.ps_fds(F6.xps(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +kp = M.ns_keep(p, 54, m, un, gn, "", 0, 0)
      +Mz = M.zns(m, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.EFifo{Mz}}, un, gn} : Fs.Xe}
      +b = M.new_meta(W, 384)
      +N = F5.lmn(W, Fs.NFifo{b}, True{}, Mz, un, gn)
      +V = M.vemit(False{}, Fs.NFifo{m}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.EFifo{m}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      +em = F15.XM_U(W, Mz, un, gn, b, hr, F29.ZNS_OK(m, kp, hm))
      (N, (F30.NDFIN(V, X, xs, X0, W, dfs, td, cs, n, N, ev, hs, F6.ENT_FIFO(p, Mz, un, gn, W, F, dfs, cs2, td, dm, K, hp, hc, htd, hk, hcn)),
        (Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EFifo{z}, F4.xm(W, Mz, un, gn, True{}, b), M.m_own(Mz, eu, eg), em), {==})))

# a device's first visit, not as root: no node is made
def STEP_DEVU(o: Fs.Node, +w: Fs.World, +i: Nat, +p: String, +cs: List<&2, String>, +n: String,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +dfs: List<&2, M.Df>, +td: Nat,
    +hv: {F22.is_dev(o) == True{} : Bool}, +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>}, +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(M.sapp(cs, [n])), NS, c0, td),
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs))
    -> F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, o, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs):
  match o:
    case Fs.NDev{+m, +bk, +x, +y}:
      +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
      +cs2 = M.sapp(cs, [n])
      +xx = M.x_all(List.reverse(&2, Fs.Xe, xs), X0)
      +F = M.ps_fds(F6.xps(xx))
      +un = M.acct_name(Fs.users(w), M.m_uid(m))
      +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
      +kp = M.ns_keep(p, Bool.pick(U32, bk, 52, 51), m, un, gn, "", x, y)
      +Mz = M.zns(m, kp)
      +X = {Fs.Xe{Fs.Ent{p, Fs.EDev{Mz, bk, x, y}}, un, gn} : Fs.Xe}
      +S = {M.Xs{M.Ps{W, F}, dfs} : M.Xs}
      +V = M.vemit(False{}, Fs.NDev{m, bk, x, y}, i, p, w, M.Va{xs, hl})
      +ev = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, Fs.EDev{m, bk, x, y}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), None{}, hf)
      F6.XR_EQ(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_ent(X, S), W, dfs,
        Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0), M.x_ent(X, S), ev, F30.XR_SNOC(X, xs, X0, W, dfs, hs)),
        F6.ENT_DEV_U(p, Mz, bk, x, y, un, gn, W, F, dfs, cs2, td, hr, hp, hc))
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft(F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NReg{m, d}, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs), hv)
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft(F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs), hv)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft(F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NSym{m, t}, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs), hv)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft(F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NFifo{m}, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs), hv)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, Fs.NFree{}, i, p, w, M.Va{xs, hl}))), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs), hv)

# a link to a device's path: that path is not the new entry's (the frame keeps n missing there)
def LNEU.c(c: Bool, +tcs: List<&2, String>, +cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +c0: Nat, +td: Nat, +tq: Nat, +r: List<&2, Fs.Kid>,
    +hc: {M.seq(tcs, M.sapp(cs, [n])) == c : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htq: {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>},
    +hfo: {Bool.or(Bool.not(Nat.is_eq(td, tq)), Bool.and(Bool.not(String.eq(n, M.slast(tcs))), M.kfresh(r, M.slast(tcs)))) == True{} : Bool})
    -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      -L = List<&2, String>
      -MN = Maybe<&2, Nat>
      +cs2 = M.sapp(cs, [n])
      +e = F30.SEQL(tcs, cs2, hc)
      +e1 = Equal.trans(MN, F16.tres(cs, NS, c0), F16.tres(M.sinit(cs2), NS, c0), Some{tq},
        Equal.cong(L, MN, z => F16.tres(z, NS, c0), cs, M.sinit(cs2), Equal.sym(L, M.sinit(cs2), cs, F7.SINIT_SNOC(cs, n))),
        Equal.trans(MN, F16.tres(M.sinit(cs2), NS, c0), F16.tres(M.sinit(tcs), NS, c0), Some{tq},
          Equal.cong(L, MN, z => F16.tres(M.sinit(z), NS, c0), cs2, tcs, Equal.sym(L, tcs, cs2, e)), htq))
      +et = F16.SOME_INJ(td, tq, Equal.trans(MN, Some{td}, F16.tres(cs, NS, c0), Some{tq}, Equal.sym(MN, F16.tres(cs, NS, c0), Some{td}, htr), e1))
      +en = Equal.trans(String, n, M.slast(cs2), M.slast(tcs), Equal.sym(String, M.slast(cs2), n, F7.SLAST_SNOC(cs, n)), Equal.cong(L, String, z => M.slast(z), cs2, tcs, Equal.sym(L, tcs, cs2, e)))
      +Y = Bool.and(Bool.not(String.eq(n, M.slast(tcs))), M.kfresh(r, M.slast(tcs)))
      +h1 = Equal.trans(Bool, Bool.or(Bool.not(Nat.is_eq(td, td)), Y), Bool.or(Bool.not(Nat.is_eq(td, tq)), Y), True{},
        Equal.cong(Nat, Bool, z => Bool.or(Bool.not(Nat.is_eq(td, z)), Y), td, tq, et), hfo)
      +hy = ONT(Nat.is_eq(td, td), Y, h1, F11.NEQ_R(td))
      +hn = F1.nott(String.eq(n, M.slast(tcs)), F1.andl(Bool.not(String.eq(n, M.slast(tcs))), M.kfresh(r, M.slast(tcs)), hy))
      Equal.trans(Bool, True{}, String.eq(n, n), False{}, Equal.sym(Bool, String.eq(n, n), True{}, F1.seq(n)),
        Equal.trans(Bool, String.eq(n, n), String.eq(n, M.slast(tcs)), False{}, Equal.cong(String, Bool, z => String.eq(n, z), n, M.slast(tcs), en), hn))

def STEP_LINKU_M(+o: Fs.Node, +w: Fs.World, +i: Nat, +q: String, +pre: String, +cs: List<&2, String>, +n: String,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +dfs: List<&2, M.Df>, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +tcs: List<&2, String>, +tq: Nat, +rk: List<&2, Fs.Kid>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>},
    +hvp: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps},
    +hac: {F7.all_cn(cs) == True{} : Bool}, +hcn: {M.cname_ok(n) == True{} : Bool},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hto: {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    +htq: {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>}, +hdq: {M.is_dir(M.nget(NS, tq)) == True{} : Bool},
    +hkq: {M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)) == None{} : Maybe<&2, Nat>},
    +hfo: {Bool.or(Bool.not(Nat.is_eq(td, tq)), Bool.and(Bool.not(String.eq(n, M.slast(tcs))), M.kfresh(rk, M.slast(tcs)))) == True{} : Bool},
    hs: F6.XR(M.x_all(List.reverse(&2, Fs.Xe, xs), X0), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs))
    -> F6.XR(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vemit(False{}, o, i, String.append(pre, n), w, M.Va{xs, hl}))), X0),
         Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, dfs):
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +p = String.append(pre, n)
  +cs2 = M.sapp(cs, [n])
  +un = M.acct_name(Fs.users(w), M.m_uid(M.meta_of(o)))
  +gn = M.acct_name(Fs.groups(w), M.m_gid(M.meta_of(o)))
  +X = {Fs.Xe{Fs.Ent{p, Fs.ELink{q}}, un, gn} : Fs.Xe}
  +x = M.x_all(List.reverse(&2, Fs.Xe, xs), X0)
  +S = {M.Xs{M.Ps{W, M.ps_fds(F6.xps(x))}, dfs} : M.Xs}
  +V = M.vemit(False{}, o, i, p, w, M.Va{xs, hl})
  +V1 = M.v_nd(False{}, w, M.ekind(o), M.meta_of(o), i, p, M.Va{xs, hl})
  +ea = Equal.cong(M.Va, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(z)), X0), V, V1, F20.VEMIT_ND(False{}, o, i, p, w, M.Va{xs, hl}, hd, hfr))
  +eb = Equal.cong(Maybe<&2, String>, M.Xs, z => M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(M.v_seen(z, False{}, w, M.ekind(o), M.meta_of(o), i, p, M.nlink(Fs.nodes(w), i), xs, hl))), X0), M.hfind(hl, i), Some{q}, hf)
  +ev = Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V1)), X0), M.x_ent(X, S), ea,
    Equal.trans(M.Xs, M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V1)), X0), M.x_all(List.reverse(&2, Fs.Xe, X <> xs), X0), M.x_ent(X, S), eb, F30.XR_SNOC(X, xs, X0, W, dfs, hs)))
  +hne = LNEU.c(M.seq(tcs, cs2), tcs, cs, n, NS, c0, td, tq, rk, {==}, htr, htq, hfo)
  hpt = F11.CPB_CP(M.sinit(tcs), NS, c0, tq, F16.TRES_CPB(M.sinit(tcs), NS, c0, tq, htq))
  F6.XR_EQ(M.x_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), M.x_ent(X, S), W, dfs, ev,
    F6.ENT_LINK_M(p, q, un, gn, W, M.ps_fds(F6.xps(x)), dfs, cs2, td, dm, K, tcs, tq, M.meta_of(M.nget(NS, tq)), M.kids_of(M.nget(NS, tq)),
      F30.KCL(pre, cs, n, hvp, hac, hcn), F30.KCP(cs, n, NS, c0, td, htr), htd, F30.KSL_KF(cs, n, K, hk), F30.KSL_CN(cs, n, hcn), hto, hne, F30.DIRE(M.nget(NS, tq), hdq), hkq, htc, hpt))

# Sorted name lists: byte order is transitive
# -------------------------------------------

def ULT_TR(+x: U32, +y: U32, +z: U32, +h1: {U32.is_lt(x, y) == True{} : Bool}, +h2: {U32.is_lt(y, z) == True{} : Bool}) -> {U32.is_lt(x, z) == True{} : Bool}:
  +X = U32.to_nat(x)
  +Y = U32.to_nat(y)
  +Z = U32.to_nat(z)
  Equal.trans(Bool, U32.is_lt(x, z), Nat.is_lt(X, Z), True{}, Arr.AR.u32.lt(x, z),
    F3.LT_TR(X, Y, Z, Nt.u.lt(x, y, h1), S.LT_NLT(Y, Z, Nt.u.lt(y, z, h2))))

def SLE_C(c1: Bool, c2: Bool, +x: U32, +y: U32, +z: U32, +t1: String, +t2: String, +t3: String,
    +hc1: {U32.is_lt(x, y) == c1 : Bool}, +hc2: {U32.is_lt(y, z) == c2 : Bool},
    +h1: {Bool.or(c1, Bool.and(U32.is_eq(x, y), M.sle(t1, t2))) == True{} : Bool},
    +h2: {Bool.or(c2, Bool.and(U32.is_eq(y, z), M.sle(t2, t3))) == True{} : Bool},
    ih: @+e1: {M.sle(t1, t2) == True{} : Bool} -> @+e2: {M.sle(t2, t3) == True{} : Bool} -> {M.sle(t1, t3) == True{} : Bool})
    -> {Bool.or(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3))) == True{} : Bool}:
  match c1, c2:
    case True{}, True{}:
      F18.ORT(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), ULT_TR(x, y, z, hc1, hc2))
    case True{}, False{}:
      +ez = Nt.ueq(y, z, F1.andl(U32.is_eq(y, z), M.sle(t2, t3), h2))
      F18.ORT(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), Equal.trans(Bool, U32.is_lt(x, z), U32.is_lt(x, y), True{}, Equal.cong(U32, Bool, v => U32.is_lt(x, v), z, y, Equal.sym(U32, y, z, ez)), hc1))
    case False{}, True{}:
      +ex = Nt.ueq(x, y, F1.andl(U32.is_eq(x, y), M.sle(t1, t2), h1))
      F18.ORT(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), Equal.trans(Bool, U32.is_lt(x, z), U32.is_lt(y, z), True{}, Equal.cong(U32, Bool, v => U32.is_lt(v, z), x, y, ex), hc2))
    case False{}, False{}:
      +ex = Nt.ueq(x, y, F1.andl(U32.is_eq(x, y), M.sle(t1, t2), h1))
      +ez = Nt.ueq(y, z, F1.andl(U32.is_eq(y, z), M.sle(t2, t3), h2))
      +exz = Equal.trans(U32, x, y, z, ex, ez)
      F18.ORT2(U32.is_lt(x, z), Bool.and(U32.is_eq(x, z), M.sle(t1, t3)), F11.ANDT(U32.is_eq(x, z), M.sle(t1, t3),
        Equal.trans(Bool, U32.is_eq(x, z), U32.is_eq(z, z), True{}, Equal.cong(U32, Bool, v => U32.is_eq(v, z), x, z, exz), Nt.ueqr(z)),
        ih(F1.andr(U32.is_eq(x, y), M.sle(t1, t2), h1), F1.andr(U32.is_eq(y, z), M.sle(t2, t3), h2))))

def SLE_TR(a: String, b: String, c: String, +h1: {M.sle(a, b) == True{} : Bool}, +h2: {M.sle(b, c) == True{} : Bool}) -> {M.sle(a, c) == True{} : Bool}:
  match a, b, c:
    case SNil{}, b, c:
      {==}
    case SCon{h, t}, SNil{}, c:
      Arr.C1.Bool.clash.ft({M.sle(SCon{h, t}, c) == True{} : Bool}, h1)
    case SCon{h, t}, SCon{k, t2}, SNil{}:
      Arr.C1.Bool.clash.ft({M.sle(SCon{h, t}, SNil{}) == True{} : Bool}, h2)
    case SCon{Chr{+x}, +t1}, SCon{Chr{+y}, +t2}, SCon{Chr{+z}, +t3}:
      SLE_C(U32.is_lt(x, y), U32.is_lt(y, z), x, y, z, t1, t2, t3, {==}, {==}, h1, h2, +e1 => +e2 => SLE_TR(t1, t2, t3, e1, e2))

# x is below every name of xs
def lb(xs: List<&2, String>, +x: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+y, t}:
      Bool.and(M.sle(x, y), lb(t, x))

def srt(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      Bool.and(lb(t, h), srt(t))

def LB_TR(xs: List<&2, String>, +a: String, +b: String, +h: {lb(xs, a) == True{} : Bool}, +hb: {M.sle(b, a) == True{} : Bool}) -> {lb(xs, b) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      F11.ANDT(M.sle(b, y), lb(t, b), SLE_TR(b, a, y, hb, F1.andl(M.sle(a, y), lb(t, a), h)), LB_TR(t, a, b, F1.andr(M.sle(a, y), lb(t, a), h), hb))

def SN_LB(t: List<&2, String>, +h: String, +hs: {F24.sn_hd(t, h) == True{} : Bool}) -> {lb(t, h) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      +e = F1.andl(M.sle(h, a), F24.sn_hd(r, a), hs)
      F11.ANDT(M.sle(h, a), lb(r, h), e, LB_TR(r, a, h, SN_LB(r, a, F1.andr(M.sle(h, a), F24.sn_hd(r, a), hs)), e))

def SS_TL(t: List<&2, String>, +h: String, +hs: {F24.sn_hd(t, h) == True{} : Bool}) -> {F24.ssorted(t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      F1.andr(M.sle(h, a), F24.sn_hd(r, a), hs)

def SRT_OF(xs: List<&2, String>, +h: {F24.ssorted(xs) == True{} : Bool}) -> {srt(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      F11.ANDT(lb(t, x), srt(t), SN_LB(t, x, h), SRT_OF(t, SS_TL(t, x, h)))

def SRT_SN(t: List<&2, String>, +h: String, +hl: {lb(t, h) == True{} : Bool}, +hs: {srt(t) == True{} : Bool}) -> {F24.sn_hd(t, h) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      F11.ANDT(M.sle(h, a), F24.sn_hd(r, a), F1.andl(M.sle(h, a), lb(r, h), hl),
        SRT_SN(r, a, F1.andl(lb(r, a), srt(r), hs), F1.andr(lb(r, a), srt(r), hs)))

def SRT_SS(xs: List<&2, String>, +h: {srt(xs) == True{} : Bool}) -> {F24.ssorted(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      SRT_SN(t, x, F1.andl(lb(t, x), srt(t), h), F1.andr(lb(t, x), srt(t), h))

# The certificate rows, not as root
# ---------------------------------

def PKE(c: Bool, +a: Bool, +b: Bool, +hv: {c == False{} : Bool}, +h: {Bool.pick(Bool, c, a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match c:
    case False{}:
      h
    case True{}:
      Arr.C1.Bool.clash.tf({b == True{} : Bool}, hv)

def PKI(c: Bool, +a: Bool, +b: Bool, +hv: {c == False{} : Bool}, +h: {b == True{} : Bool}) -> {Bool.pick(Bool, c, a, b) == True{} : Bool}:
  match c:
    case False{}:
      h
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.pick(Bool, True{}, a, b) == True{} : Bool}, hv)

def PKT(c: Bool, +a: Bool, +b: Bool, +hv: {c == True{} : Bool}, +h: {a == True{} : Bool}) -> {Bool.pick(Bool, c, a, b) == True{} : Bool}:
  match c:
    case True{}:
      h
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.pick(Bool, False{}, a, b) == True{} : Bool}, hv)

def OIMP(b: Bool, +X: Bool, f: @+e: {b == True{} : Bool} -> {X == True{} : Bool}) -> {Bool.or(Bool.not(b), X) == True{} : Bool}:
  match b:
    case True{}:
      F18.ORT2(False{}, X, f({==}))
    case False{}:
      {==}

def ROWU_ND(+g: Nat, +n: String, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hv: {F22.is_dev(M.nget(ns, i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(ns, i)) == False{} : Bool}, +hfr: {M.is_free(M.nget(ns, i)) == False{} : Bool}, +hl: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>})
    -> {F22.krelu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], ns, NS, im, dp, A, B) == True{} : Bool}:
  +X = Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B))
  +kn = F18.knd(i, j, ns, im)
  +hk = F11.ANDT(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j), F14.NOTF(M.is_free(M.nget(ns, i)), hfr),
    Equal.trans(Bool, F13.meq(F17.ilook(im, i), j), F13.meq(Some{j}, j), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im, i), Some{j}, hl), F11.NEQ_R(j)))
  PKI(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, [], [Fs.Kid{n, j}], ns, NS, im, dp, A, B), Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, M.is_dir(M.nget(ns, i)), X, kn)), True{}), hv,
    Equal.trans(Bool, Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, M.is_dir(M.nget(ns, i)), X, kn)), True{}), Bool.and(Bool.and(String.eq(n, n), kn), True{}), True{},
      Equal.cong(Bool, Bool, z => Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, z, X, kn)), True{}), M.is_dir(M.nget(ns, i)), False{}, hd),
      F11.ANDT(Bool.and(String.eq(n, n), kn), True{}, F11.ANDT(String.eq(n, n), kn, F1.seq(n), hk), {==})))

def ROWDU_ND(+g: Nat, +n: String, +i: Nat, +j: Nat, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>,
    +hv: {F22.is_dev(M.nget(ns, i)) == False{} : Bool}, +hd: {M.is_dir(M.nget(ns, i)) == False{} : Bool})
    -> {F22.kdpu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, ns, NS, dp, dpp) == True{} : Bool}:
  +p = String.append(pre, n)
  +Y = Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp))
  PKI(F22.is_dev(M.nget(ns, i)), F22.kdpu(1n+g, [], [Fs.Kid{n, j}], pre, ns, NS, dp, dpp), Bool.and(Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Y, True{}), True{}), hv,
    Equal.cong(Bool, Bool, z => Bool.and(Bool.pick(Bool, z, Y, True{}), True{}), M.is_dir(M.nget(ns, i)), False{}, hd))

def ROWU_D(+g: Nat, +n: String, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hv: {F22.is_dev(M.nget(ns, i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(ns, i)) == True{} : Bool}, +hk0: {F18.kd0(j, NS, A, B, dp, i) == True{} : Bool},
    +hkr: {F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B) == True{} : Bool})
    -> {F22.krelu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], ns, NS, im, dp, A, B) == True{} : Bool}:
  +X = Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B))
  +kn = F18.knd(i, j, ns, im)
  PKI(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, [], [Fs.Kid{n, j}], ns, NS, im, dp, A, B), Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, M.is_dir(M.nget(ns, i)), X, kn)), True{}), hv,
    Equal.trans(Bool, Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, M.is_dir(M.nget(ns, i)), X, kn)), True{}), Bool.and(Bool.and(String.eq(n, n), X), True{}), True{},
      Equal.cong(Bool, Bool, z => Bool.and(Bool.and(String.eq(n, n), Bool.pick(Bool, z, X, kn)), True{}), M.is_dir(M.nget(ns, i)), True{}, hd),
      F11.ANDT(Bool.and(String.eq(n, n), X), True{}, F11.ANDT(String.eq(n, n), X, F1.seq(n), F11.ANDT(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B), hk0, hkr)), {==})))

def ROWDU_D(+g: Nat, +n: String, +i: Nat, +j: Nat, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>,
    +hv: {F22.is_dev(M.nget(ns, i)) == False{} : Bool},
    +hd: {M.is_dir(M.nget(ns, i)) == True{} : Bool}, +hpp: {F21A.ppm(dp, dpp, i, j, String.append(pre, n)) == True{} : Bool},
    +hkd: {F22.kdpu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(String.append(pre, n), "/"), ns, NS, dp, dpp) == True{} : Bool})
    -> {F22.kdpu(1n+g, [Fs.Kid{n, i}], [Fs.Kid{n, j}], pre, ns, NS, dp, dpp) == True{} : Bool}:
  +p = String.append(pre, n)
  +Y = Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp))
  PKI(F22.is_dev(M.nget(ns, i)), F22.kdpu(1n+g, [], [Fs.Kid{n, j}], pre, ns, NS, dp, dpp), Bool.and(Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Y, True{}), True{}), hv,
    Equal.trans(Bool, Bool.and(Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Y, True{}), True{}), Bool.and(Y, True{}), True{},
      Equal.cong(Bool, Bool, z => Bool.and(Bool.pick(Bool, z, Y, True{}), True{}), M.is_dir(M.nget(ns, i)), True{}, hd),
      F11.ANDT(Y, True{}, F11.ANDT(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp), hpp, hkd), {==})))

# a device kid is skipped
def KRU_DEV(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hv: {F22.is_dev(M.nget(ns, i)) == True{} : Bool}, +h: {F22.krelu(1n+g, r, kt, ns, NS, im, dp, A, B) == True{} : Bool})
    -> {F22.krelu(1n+g, Fs.Kid{n, i} <> r, kt, ns, NS, im, dp, A, B) == True{} : Bool}:
  match kt:
    case Nil{}:
      PKT(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, r, [], ns, NS, im, dp, A, B), False{}, hv, h)
    case Con{Fs.Kid{+n2, +j}, +r2}:
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      PKT(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, r, Fs.Kid{n2, j} <> r2, ns, NS, im, dp, A, B), Bool.and(Bool.and(String.eq(n, n2), P), F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B)), hv, h)

def KDU_DEV(+g: Nat, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>,
    +hv: {F22.is_dev(M.nget(ns, i)) == True{} : Bool}, +h: {F22.kdpu(1n+g, r, kt, pre, ns, NS, dp, dpp) == True{} : Bool})
    -> {F22.kdpu(1n+g, Fs.Kid{n, i} <> r, kt, pre, ns, NS, dp, dpp) == True{} : Bool}:
  match kt:
    case Nil{}:
      PKT(F22.is_dev(M.nget(ns, i)), F22.kdpu(1n+g, r, [], pre, ns, NS, dp, dpp), True{}, hv, h)
    case Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp)), True{})
      PKT(F22.is_dev(M.nget(ns, i)), F22.kdpu(1n+g, r, Fs.Kid{n2, j} <> r2, pre, ns, NS, dp, dpp), Bool.and(P, F22.kdpu(1n+g, r, r2, pre, ns, NS, dp, dpp)), hv, h)

# the names krelu keeps stay above a bound of the source names
def LBK.c(c: Bool, +n: String, +n2: String, +r: List<&2, Fs.Kid>, +r2: List<&2, Fs.Kid>, +x: String, +KA: Bool, +P: Bool, +KB: Bool,
    +h: {Bool.pick(Bool, c, KA, Bool.and(Bool.and(String.eq(n, n2), P), KB)) == True{} : Bool},
    +hl: {Bool.and(M.sle(x, n), lb(F24.knm(r), x)) == True{} : Bool},
    ih1: @+e: {KA == True{} : Bool} -> @+e2: {lb(F24.knm(r), x) == True{} : Bool} -> {lb(n2 <> F24.knm(r2), x) == True{} : Bool},
    ih2: @+e: {KB == True{} : Bool} -> @+e2: {lb(F24.knm(r), x) == True{} : Bool} -> {lb(F24.knm(r2), x) == True{} : Bool})
    -> {lb(n2 <> F24.knm(r2), x) == True{} : Bool}:
  match c:
    case True{}:
      ih1(h, F1.andr(M.sle(x, n), lb(F24.knm(r), x), hl))
    case False{}:
      +A = Bool.and(String.eq(n, n2), P)
      +en = F1.seqs(n, n2, F1.andl(String.eq(n, n2), P, F1.andl(A, KB, h)))
      F11.ANDT(M.sle(x, n2), lb(F24.knm(r2), x),
        Equal.trans(Bool, M.sle(x, n2), M.sle(x, n), True{}, Equal.cong(String, Bool, z => M.sle(x, z), n2, n, Equal.sym(String, n, n2, en)), F1.andl(M.sle(x, n), lb(F24.knm(r), x), hl)),
        ih2(F1.andr(A, KB, h), F1.andr(M.sle(x, n), lb(F24.knm(r), x), hl)))

def LB_KRELU(+g: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +x: String,
    +h: {F22.krelu(1n+g, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}, +hl: {lb(F24.knm(ks), x) == True{} : Bool}) -> {lb(F24.knm(kt), x) == True{} : Bool}:
  match ks, kt:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({lb(F24.knm(Con{y, r2}), x) == True{} : Bool}, h)
    case Con{k, r}, Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      LBK.c(F22.is_dev(M.nget(ns, i)), n, n2, r, r2, x, F22.krelu(1n+g, r, Fs.Kid{n2, j} <> r2, ns, NS, im, dp, A, B), P, F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B), h, hl,
        +e => +e2 => LB_KRELU(g, r, Fs.Kid{n2, j} <> r2, ns, NS, im, dp, A, B, x, e, e2),
        +e => +e2 => LB_KRELU(g, r, r2, ns, NS, im, dp, A, B, x, e, e2))

# the sortedness clause after a non-device kid, and after a device
def SR_ND(+g: Nat, +n: String, +r: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hk: {F22.krelu(1n+g, r, kt, ns, NS, im, dp, A, B) == True{} : Bool},
    +h: {Bool.or(Bool.not(srt(F24.knm(r))), srt(F24.knm(kt))) == True{} : Bool})
    -> {Bool.or(Bool.not(srt(n <> F24.knm(r))), srt(n <> F24.knm(kt))) == True{} : Bool}:
  +R = F24.knm(r)
  +T = F24.knm(kt)
  OIMP(srt(n <> R), srt(n <> T), +e => F11.ANDT(lb(T, n), srt(T),
    LB_KRELU(g, r, kt, ns, NS, im, dp, A, B, n, hk, F1.andl(lb(R, n), srt(R), e)),
    S.ORNT(srt(R), srt(T), h, F1.andr(lb(R, n), srt(R), e))))

def SR_DEV(+n: String, +r: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>,
    +h: {Bool.or(Bool.not(srt(F24.knm(r))), srt(F24.knm(kt))) == True{} : Bool})
    -> {Bool.or(Bool.not(srt(n <> F24.knm(r))), srt(F24.knm(kt))) == True{} : Bool}:
  +R = F24.knm(r)
  OIMP(srt(n <> R), srt(F24.knm(kt)), +e => S.ORNT(srt(R), srt(F24.knm(kt)), h, F1.andr(lb(R, n), srt(R), e)))

# A link to a device's path: its facts from the device's memory entry
# -------------------------------------------------------------------

def LKDU(+q: String, +NS: List<&2, Fs.Node>, +c0: Nat, +F: List<&2, Fr>, +tcs: List<&2, String>, +tq: Nat) -> Type:
  Sigma<&1, &1, {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, a =>
  Sigma<&1, &1, {M.cname_ok(M.slast(tcs)) == True{} : Bool}, c =>
  Sigma<&1, &1, {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>}, d =>
  Sigma<&1, &1, {M.is_dir(M.nget(NS, tq)) == True{} : Bool}, e =>
  Sigma<&1, &1, {M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)) == None{} : Maybe<&2, Nat>}, f =>
  {frok(F, tq, M.slast(tcs)) == True{} : Bool}>>>>>

def LKSU(+q: String, +NS: List<&2, Fs.Node>, +c0: Nat, +F: List<&2, Fr>) -> Type:
  Sigma<&1, &1, List<&2, String>, tcs => Sigma<&1, &1, Nat, tq => LKDU(q, NS, c0, F, tcs, tq)>>

def LKU.b(mt: Maybe<&2, Nat>, +q: String, +NS: List<&2, Fs.Node>, +c0: Nat, +F: List<&2, Fr>, +tcs: List<&2, String>,
    +ec: {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    +et: {F16.tres(M.sinit(tcs), NS, c0) == mt : Maybe<&2, Nat>}, +h2: {hdv2(mt, M.slast(tcs), NS, F) == True{} : Bool}) -> LKSU(q, NS, c0, F):
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft(LKSU(q, NS, c0, F), h2)
    case Some{+tq}:
      +a1 = M.is_dir(M.nget(NS, tq))
      +a2 = Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)))
      +a3 = frok(F, tq, M.slast(tcs))
      +r1 = F1.andr(a1, Bool.and(a2, a3), h2)
      (tcs, (tq, (ec, (hc, (et, (F1.andl(a1, Bool.and(a2, a3), h2),
        (F26.NONE_OF(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), F1.andl(a2, a3, r1)), F1.andr(a2, a3, r1))))))))

def LKU.a(mc: Maybe<&2, List<&2, String>>, +q: String, +NS: List<&2, Fs.Node>, +c0: Nat, +F: List<&2, Fr>,
    +ec: {M.clean(q) == mc : Maybe<&2, List<&2, String>>}, +h: {hdv(mc, NS, c0, F) == True{} : Bool}) -> LKSU(q, NS, c0, F):
  match mc:
    case Some{+tcs}:
      +A = M.cname_ok(M.slast(tcs))
      +B = hdv2(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), NS, F)
      LKU.b(F16.tres(M.sinit(tcs), NS, c0), q, NS, c0, F, tcs, ec, F1.andl(A, B, h), {==}, F1.andr(A, B, h))
    case None{}:
      Arr.C1.Bool.clash.ft(LKSU(q, NS, c0, F), h)
