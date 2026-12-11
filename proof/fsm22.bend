# The final comparison, not as root: LSU walks a source directory's kids
# and a target directory's kids in lockstep under krelu (krel skipping
# source devices, which an unprivileged extraction does not create). The
# target's entries are unpriv_ents's output on the source's so far
# (uout/udrop: its step on a newest-first list), the dropped paths are
# the device paths of the source's hard-link memory (hdevp), and the
# memories are related skipping device entries (hrelu). A link to a
# device is dropped and a link to anything else kept because the
# memory's paths are distinct (hdist, a source-only hypothesis on the
# whole walk). LSU_VIEW: unpriv_ents of the source view is the target's.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21.bend as F21
import ../../bend2-libs/proof-kit/array.bend as Arr

def is_dev(n: Fs.Node) -> Bool:
  match n:
    case Fs.NDev{m, b, x, y}:
      True{}
    case _:
      False{}

# krel skipping source devices
def krelu(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat) -> Bool:
  match f, ks, kt:
    case 0n, ks, kt:
      True{}
    case 1n+g, Nil{}, Nil{}:
      True{}
    case 1n+g, Nil{}, Con{y, r2}:
      False{}
    case 1n+g, Con{Fs.Kid{n, +i}, +r}, Nil{}:
      Bool.pick(Bool, is_dev(M.nget(ns, i)), krelu(1n+g, r, [], ns, NS, im, dp, A, B), False{})
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F18.kd0(j, NS, A, B, dp, i), krelu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      Bool.pick(Bool, is_dev(M.nget(ns, i)), krelu(1n+g, r, Con{Fs.Kid{n2, j}, r2}, ns, NS, im, dp, A, B), Bool.and(Bool.and(String.eq(n, n2), P), krelu(1n+g, r, r2, ns, NS, im, dp, A, B)))

# contents, not as root: owned by (eu, eg)
def imku(im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32) -> List<&2, Fs.EKind>:
  match im:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.k_own(M.ekind(M.nget(ns, s)), eu, eg) <> imku(r, ns, eu, eg)

def dmu(dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32) -> List<&2, Fs.Meta>:
  match dp:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.m_own(M.meta_of(M.nget(ns, s)), eu, eg) <> dmu(r, ns, eu, eg)

# hard-link memories: paths distinct, device paths, related skipping devices
def hfresh(hs: List<&2, M.Hl>, +p: String) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{M.Hl{i, q, l}, t}:
      Bool.and(Bool.not(String.eq(q, p)), hfresh(t, p))

def hdist(hs: List<&2, M.Hl>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{M.Hl{i, +p, l}, +t}:
      Bool.and(hfresh(t, p), hdist(t))

def hdevp(hs: List<&2, M.Hl>, +ns: List<&2, Fs.Node>) -> List<&2, String>:
  match hs:
    case Nil{}:
      []
    case Con{M.Hl{+i, +p, l}, +t}:
      Bool.pick(List<&2, String>, is_dev(M.nget(ns, i)), p <> hdevp(t, ns), hdevp(t, ns))

def hrelu(hs: List<&2, M.Hl>, ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>) -> Bool:
  match hs, ht:
    case Nil{}, Nil{}:
      True{}
    case Nil{}, Con{y, u}:
      False{}
    case Con{M.Hl{+i, p, l}, +t}, Nil{}:
      Bool.pick(Bool, is_dev(M.nget(ns, i)), hrelu(t, [], im, ns), False{})
    case Con{M.Hl{+i, +p, l}, +t}, Con{M.Hl{+j, +q, +l2}, +u}:
      Bool.pick(Bool, is_dev(M.nget(ns, i)), hrelu(t, Con{M.Hl{j, q, l2}, u}, im, ns), Bool.and(Bool.and(String.eq(p, q), F13.meq(F17.ilook(im, i), j)), hrelu(t, u, im, ns)))

# unpriv_ents's step on a newest-first entry list
def udrop(es: List<&2, Fs.Ent>) -> List<&2, String>:
  match es:
    case Nil{}:
      []
    case Con{Fs.Ent{+p, +k}, +t}:
      M.k_drop(k, p, udrop(t))

def uout(es: List<&2, Fs.Ent>, +eu: U32, +eg: U32) -> List<&2, Fs.Ent>:
  match es:
    case Nil{}:
      []
    case Con{Fs.Ent{+p, +k}, +t}:
      Bool.pick(List<&2, Fs.Ent>, M.k_keep(k, udrop(t)), Fs.Ent{p, M.k_own(k, eu, eg)} <> uout(t, eu, eg), uout(t, eu, eg))

def RRU(A: M.Va, T: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32) -> Type:
  Sigma<&1, &1, {F21.xents(M.va_xs(T)) == uout(F21.xents(M.va_xs(A)), eu, eg) : List<&2, Fs.Ent>}, e1 =>
    Sigma<&1, &1, {udrop(F21.xents(M.va_xs(A))) == hdevp(F21.va_hl(A), ns) : List<&2, String>}, e2 =>
      {hrelu(F21.va_hl(A), F21.va_hl(T), im, ns) == True{} : Bool}>>

def RRU0(+im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32) -> RRU(M.Va{[], []}, M.Va{[], []}, im, ns, eu, eg):
  ({==}, ({==}, {==}))

def RRU_RW(+A1: M.Va, +T1: M.Va, +T2: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +e: {T2 == T1 : M.Va}, r: RRU(A1, T1, im, ns, eu, eg)) -> RRU(A1, T2, im, ns, eu, eg):
  match r:
    case (+e1, r2):
      match r2:
        case (+e2, +h3):
          -L = List<&2, Fs.Ent>
          (Equal.trans(L, F21.xents(M.va_xs(T2)), F21.xents(M.va_xs(T1)), uout(F21.xents(M.va_xs(A1)), eu, eg), Equal.cong(M.Va, L, z => F21.xents(M.va_xs(z)), T2, T1, e), e1),
           (e2,
            Equal.trans(Bool, hrelu(F21.va_hl(A1), F21.va_hl(T2), im, ns), hrelu(F21.va_hl(A1), F21.va_hl(T1), im, ns), True{}, Equal.cong(M.Va, Bool, z => hrelu(F21.va_hl(A1), F21.va_hl(z), im, ns), T2, T1, e), h3)))

def RRU_RWS(+A1: M.Va, +A2: M.Va, +T1: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +e: {A2 == A1 : M.Va}, r: RRU(A1, T1, im, ns, eu, eg)) -> RRU(A2, T1, im, ns, eu, eg):
  match r:
    case (+e1, r2):
      match r2:
        case (+e2, +h3):
          -L = List<&2, Fs.Ent>
          -LS = List<&2, String>
          (Equal.trans(L, F21.xents(M.va_xs(T1)), uout(F21.xents(M.va_xs(A1)), eu, eg), uout(F21.xents(M.va_xs(A2)), eu, eg), e1,
             Equal.cong(M.Va, L, z => uout(F21.xents(M.va_xs(z)), eu, eg), A1, A2, Equal.sym(M.Va, A2, A1, e))),
           (Equal.trans(LS, udrop(F21.xents(M.va_xs(A2))), udrop(F21.xents(M.va_xs(A1))), hdevp(F21.va_hl(A2), ns),
              Equal.cong(M.Va, LS, z => udrop(F21.xents(M.va_xs(z))), A2, A1, e),
              Equal.trans(LS, udrop(F21.xents(M.va_xs(A1))), hdevp(F21.va_hl(A1), ns), hdevp(F21.va_hl(A2), ns), e2,
                Equal.cong(M.Va, LS, z => hdevp(F21.va_hl(z), ns), A1, A2, Equal.sym(M.Va, A2, A1, e)))),
            Equal.trans(Bool, hrelu(F21.va_hl(A2), F21.va_hl(T1), im, ns), hrelu(F21.va_hl(A1), F21.va_hl(T1), im, ns), True{}, Equal.cong(M.Va, Bool, z => hrelu(F21.va_hl(z), F21.va_hl(T1), im, ns), A2, A1, e), h3)))

# Kinds
# -----

def DEV_ND(a: Fs.Node, +hv: {is_dev(a) == True{} : Bool}) -> {M.is_dir(a) == False{} : Bool}:
  match a:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({M.is_dir(Fs.NDir{m, ks}) == False{} : Bool}, hv)
    case Fs.NFree{}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}

def DEV_NF(a: Fs.Node, +hv: {is_dev(a) == True{} : Bool}) -> {M.is_free(a) == False{} : Bool}:
  match a:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NFree{}) == False{} : Bool}, hv)
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}

def KK_D(a: Fs.Node, +hv: {is_dev(a) == True{} : Bool}, +D: List<&2, String>) -> {M.k_keep(M.ekind(a), D) == False{} : Bool}:
  match a:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({M.k_keep(M.ekind(Fs.NDir{m, ks}), D) == False{} : Bool}, hv)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.k_keep(M.ekind(Fs.NFree{}), D) == False{} : Bool}, hv)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.k_keep(M.ekind(Fs.NReg{m, d}), D) == False{} : Bool}, hv)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.k_keep(M.ekind(Fs.NSym{m, t}), D) == False{} : Bool}, hv)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.k_keep(M.ekind(Fs.NFifo{m}), D) == False{} : Bool}, hv)

def KD_D(a: Fs.Node, +hv: {is_dev(a) == True{} : Bool}, +p: String, +D: List<&2, String>) -> {M.k_drop(M.ekind(a), p, D) == p <> D : List<&2, String>}:
  match a:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({M.k_drop(M.ekind(Fs.NDir{m, ks}), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.k_drop(M.ekind(Fs.NFree{}), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.k_drop(M.ekind(Fs.NReg{m, d}), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.k_drop(M.ekind(Fs.NSym{m, t}), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.k_drop(M.ekind(Fs.NFifo{m}), p, D) == p <> D : List<&2, String>}, hv)

def KK_N(a: Fs.Node, +hd: {M.is_dir(a) == False{} : Bool}, +hf: {M.is_free(a) == False{} : Bool}, +hv: {is_dev(a) == False{} : Bool}, +D: List<&2, String>)
    -> {M.k_keep(M.ekind(a), D) == True{} : Bool}:
  match a:
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.tf({M.k_keep(M.ekind(Fs.NDev{m, b, x, y}), D) == True{} : Bool}, hv)
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({M.k_keep(M.ekind(Fs.NDir{m, ks}), D) == True{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({M.k_keep(M.ekind(Fs.NFree{}), D) == True{} : Bool}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}

def KD_N(a: Fs.Node, +hv: {is_dev(a) == False{} : Bool}, +hd: {M.is_dir(a) == False{} : Bool}, +hf: {M.is_free(a) == False{} : Bool}, +p: String, +D: List<&2, String>)
    -> {M.k_drop(M.ekind(a), p, D) == D : List<&2, String>}:
  match a:
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.tf({M.k_drop(M.ekind(Fs.NDev{m, b, x, y}), p, D) == D : List<&2, String>}, hv)
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({M.k_drop(M.ekind(Fs.NFree{}), p, D) == D : List<&2, String>}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}

def LNK_NU(n: Fs.Node, +eu: U32, +eg: U32, +hd: {M.is_dir(n) == False{} : Bool}, +hf: {M.is_free(n) == False{} : Bool}) -> {F21.elnk(M.k_own(M.ekind(n), eu, eg)) == False{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({F21.elnk(M.k_own(M.ekind(Fs.NDir{m, ks}), eu, eg)) == False{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({F21.elnk(M.k_own(M.ekind(Fs.NFree{}), eu, eg)) == False{} : Bool}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

def NDKU_BAD(-T: Type, +a: Fs.Node, +eu: U32, +eg: U32, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +e: {Fs.ELink{""} == M.k_own(M.ekind(a), eu, eg) : Fs.EKind}) -> T:
  Arr.C1.Bool.clash.tf(T, Equal.trans(Bool, True{}, F21.elnk(M.k_own(M.ekind(a), eu, eg)), False{}, Equal.cong(Fs.EKind, Bool, z => F21.elnk(z), Fs.ELink{""}, M.k_own(M.ekind(a), eu, eg), e), LNK_NU(a, eu, eg, hda, hfa)))

def NDKU_D(b: Fs.Node, +a: Fs.Node, +eu: U32, +eg: U32, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.k_own(M.ekind(a), eu, eg) : Fs.EKind}) -> {M.is_dir(b) == False{} : Bool}:
  match b:
    case Fs.NDir{m, ks}:
      NDKU_BAD({M.is_dir(Fs.NDir{m, ks}) == False{} : Bool}, a, eu, eg, hda, hfa, ek)
    case Fs.NFree{}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, x, y, z}:
      {==}

def NDKU_F(b: Fs.Node, +a: Fs.Node, +eu: U32, +eg: U32, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.k_own(M.ekind(a), eu, eg) : Fs.EKind}) -> {M.is_free(b) == False{} : Bool}:
  match b:
    case Fs.NFree{}:
      NDKU_BAD({M.is_free(Fs.NFree{}) == False{} : Bool}, a, eu, eg, hda, hfa, ek)
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, x, y, z}:
      {==}

def NDKU_E(b: Fs.Node, +a: Fs.Node, +eu: U32, +eg: U32, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.k_own(M.ekind(a), eu, eg) : Fs.EKind})
    -> {M.ekind(b) == M.k_own(M.ekind(a), eu, eg) : Fs.EKind}:
  match b:
    case Fs.NFree{}:
      NDKU_BAD({M.ekind(Fs.NFree{}) == M.k_own(M.ekind(a), eu, eg) : Fs.EKind}, a, eu, eg, hda, hfa, ek)
    case Fs.NDir{m, ks}:
      NDKU_BAD({M.ekind(Fs.NDir{m, ks}) == M.k_own(M.ekind(a), eu, eg) : Fs.EKind}, a, eu, eg, hda, hfa, ek)
    case Fs.NReg{m, d}:
      ek
    case Fs.NSym{m, t}:
      ek
    case Fs.NFifo{m}:
      ek
    case Fs.NDev{m, x, y, z}:
      ek

# Content equations, not as root
# ------------------------------

def IKU.c(c: Bool, +s: Nat, +t: Nat, +r: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +i: Nat, +j: Nat,
    +hc: {Nat.is_eq(s, i) == c : Bool}, +eh: {M.ekind(F17.nd(M.nget(NS, t))) == M.k_own(M.ekind(M.nget(ns, s)), eu, eg) : Fs.EKind},
    +hm: {Bool.pick(Maybe<&2, Nat>, c, Some{t}, F17.ilook(r, i)) == Some{j} : Maybe<&2, Nat>},
    ih: @+h2: {F17.ilook(r, i) == Some{j} : Maybe<&2, Nat>} -> {M.ekind(F17.nd(M.nget(NS, j))) == M.k_own(M.ekind(M.nget(ns, i)), eu, eg) : Fs.EKind})
    -> {M.ekind(F17.nd(M.nget(NS, j))) == M.k_own(M.ekind(M.nget(ns, i)), eu, eg) : Fs.EKind}:
  match c:
    case True{}:
      +etj = F16.SOME_INJ(t, j, hm)
      +esi = F11.NEQ_S(s, i, hc)
      Equal.trans(Fs.EKind, M.ekind(F17.nd(M.nget(NS, j))), M.ekind(F17.nd(M.nget(NS, t))), M.k_own(M.ekind(M.nget(ns, i)), eu, eg),
        Equal.cong(Nat, Fs.EKind, z => M.ekind(F17.nd(M.nget(NS, z))), j, t, Equal.sym(Nat, t, j, etj)),
        Equal.trans(Fs.EKind, M.ekind(F17.nd(M.nget(NS, t))), M.k_own(M.ekind(M.nget(ns, s)), eu, eg), M.k_own(M.ekind(M.nget(ns, i)), eu, eg), eh,
          Equal.cong(Nat, Fs.EKind, z => M.k_own(M.ekind(M.nget(ns, z)), eu, eg), s, i, esi)))
    case False{}:
      ih(hm)

# IMK_EQU: a pair's target kind (directories blanked) is its source's, owned by (eu, eg)
def IMK_EQU(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +i: Nat, +j: Nat,
    +he: {F20.imk(im, NS) == imku(im, ns, eu, eg) : List<&2, Fs.EKind>}, +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>})
    -> {M.ekind(F17.nd(M.nget(NS, j))) == M.k_own(M.ekind(M.nget(ns, i)), eu, eg) : Fs.EKind}:
  match im:
    case Nil{}:
      F11.MCL({M.ekind(F17.nd(M.nget(NS, j))) == M.k_own(M.ekind(M.nget(ns, i)), eu, eg) : Fs.EKind}, j, hm)
    case Con{F13.Ip{+s, +t}, +r}:
      -L = List<&2, Fs.EKind>
      +eh = Equal.cong(L, Fs.EKind, z => F20.ehd(z), F20.imk(Con{F13.Ip{s, t}, r}, NS), imku(Con{F13.Ip{s, t}, r}, ns, eu, eg), he)
      +et = Equal.cong(L, L, z => F20.etl(z), F20.imk(Con{F13.Ip{s, t}, r}, NS), imku(Con{F13.Ip{s, t}, r}, ns, eu, eg), he)
      IKU.c(Nat.is_eq(s, i), s, t, r, NS, ns, eu, eg, i, j, {==}, eh, hm, +h2 => IMK_EQU(r, NS, ns, eu, eg, i, j, et, h2))

def PMU.c(c: Bool, +s: Nat, +t: Nat, +r: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +i: Nat, +j: Nat,
    +hc: {F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}) == c : Bool}, +eh: {M.meta_of(M.nget(NS, t)) == M.m_own(M.meta_of(M.nget(ns, s)), eu, eg) : Fs.Meta},
    +hp: {Bool.or(c, F18.pmem(r, i, j)) == True{} : Bool},
    ih: @+h2: {F18.pmem(r, i, j) == True{} : Bool} -> {M.meta_of(M.nget(NS, j)) == M.m_own(M.meta_of(M.nget(ns, i)), eu, eg) : Fs.Meta})
    -> {M.meta_of(M.nget(NS, j)) == M.m_own(M.meta_of(M.nget(ns, i)), eu, eg) : Fs.Meta}:
  match c:
    case True{}:
      +esi = F11.NEQ_S(s, i, F1.andl(Nat.is_eq(s, i), Nat.is_eq(t, j), hc))
      +etj = F11.NEQ_S(t, j, F1.andr(Nat.is_eq(s, i), Nat.is_eq(t, j), hc))
      Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, j)), M.meta_of(M.nget(NS, t)), M.m_own(M.meta_of(M.nget(ns, i)), eu, eg),
        Equal.cong(Nat, Fs.Meta, z => M.meta_of(M.nget(NS, z)), j, t, Equal.sym(Nat, t, j, etj)),
        Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, t)), M.m_own(M.meta_of(M.nget(ns, s)), eu, eg), M.m_own(M.meta_of(M.nget(ns, i)), eu, eg), eh,
          Equal.cong(Nat, Fs.Meta, z => M.m_own(M.meta_of(M.nget(ns, z)), eu, eg), s, i, esi)))
    case False{}:
      ih(hp)

# PMEM_EQU: a directory pair's target metadata is its source's, owned by (eu, eg)
def PMEM_EQU(dp: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +i: Nat, +j: Nat,
    +he: {F20.dmk(dp, NS) == dmu(dp, ns, eu, eg) : List<&2, Fs.Meta>}, +hp: {F18.pmem(dp, i, j) == True{} : Bool})
    -> {M.meta_of(M.nget(NS, j)) == M.m_own(M.meta_of(M.nget(ns, i)), eu, eg) : Fs.Meta}:
  match dp:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.meta_of(M.nget(NS, j)) == M.m_own(M.meta_of(M.nget(ns, i)), eu, eg) : Fs.Meta}, hp)
    case Con{F13.Ip{+s, +t}, +r}:
      -L = List<&2, Fs.Meta>
      +eh = Equal.cong(L, Fs.Meta, z => F20.mhd(z), F20.dmk(Con{F13.Ip{s, t}, r}, NS), dmu(Con{F13.Ip{s, t}, r}, ns, eu, eg), he)
      +et = Equal.cong(L, L, z => F20.mtl(z), F20.dmk(Con{F13.Ip{s, t}, r}, NS), dmu(Con{F13.Ip{s, t}, r}, ns, eu, eg), he)
      PMU.c(F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}), s, t, r, NS, ns, eu, eg, i, j, {==}, eh, hp, +h2 => PMEM_EQU(r, NS, ns, eu, eg, i, j, et, h2))

# Memories
# --------

def MCLS(-T: Type, +q: String, +h: {None{} == Some{q} : Maybe<&2, String>}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.cong(Maybe<&2, String>, Bool, x => Maybe.is_some(&2, String, x), None{}, Some{q}, h))

def sdef(m: Maybe<&2, String>, +d: String) -> String:
  match m:
    case None{}:
      d
    case Some{v}:
      v

def SOME_INJS(+a: String, +b: String, +h: {Some{a} == Some{b} : Maybe<&2, String>}) -> {a == b : String}:
  Equal.cong(Maybe<&2, String>, String, z => sdef(z, ""), Some{a}, Some{b}, h)

# a device entry's inode is not a non-device's
def DEVNE.c(c: Bool, +ns: List<&2, Fs.Node>, +i0: Nat, +i: Nat, +hc: {Nat.is_eq(i0, i) == c : Bool},
    +hd0: {is_dev(M.nget(ns, i0)) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      +e = F11.NEQ_S(i0, i, hc)
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool},
        Equal.trans(Bool, True{}, is_dev(M.nget(ns, i)), False{},
          Equal.trans(Bool, True{}, is_dev(M.nget(ns, i0)), is_dev(M.nget(ns, i)), Equal.sym(Bool, is_dev(M.nget(ns, i0)), True{}, hd0),
            Equal.cong(Nat, Bool, z => is_dev(M.nget(ns, z)), i0, i, e)), hv))
    case False{}:
      {==}

def DEVNE(+ns: List<&2, Fs.Node>, +i0: Nat, +i: Nat, +hd0: {is_dev(M.nget(ns, i0)) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool}) -> {Nat.is_eq(i0, i) == False{} : Bool}:
  DEVNE.c(Nat.is_eq(i0, i), ns, i0, i, {==}, hd0, hv)

# a fresh path is not a device path
def HF_SF.d(d: Bool, +q1: String, +X: List<&2, String>, +p: String, +h1: {Bool.not(String.eq(q1, p)) == True{} : Bool}, +ih: {M.sfresh(X, p) == True{} : Bool})
    -> {M.sfresh(Bool.pick(List<&2, String>, d, q1 <> X, X), p) == True{} : Bool}:
  match d:
    case True{}:
      F11.ANDT(Bool.not(String.eq(q1, p)), M.sfresh(X, p), h1, ih)
    case False{}:
      ih

def HF_SF(t: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +p: String, +h: {hfresh(t, p) == True{} : Bool}) -> {M.sfresh(hdevp(t, ns), p) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{M.Hl{+i1, +q1, l}, +t1}:
      HF_SF.d(is_dev(M.nget(ns, i1)), q1, hdevp(t1, ns), p, F1.andl(Bool.not(String.eq(q1, p)), hfresh(t1, p), h),
        HF_SF(t1, ns, p, F1.andr(Bool.not(String.eq(q1, p)), hfresh(t1, p), h)))

# a path the memory finds is not a fresh one
def HFN.c(c: Bool, +q1: String, +t1: List<&2, M.Hl>, +i: Nat, +q: String, +p0: String,
    +hf: {Bool.pick(Maybe<&2, String>, c, Some{q1}, M.hfind(t1, i)) == Some{q} : Maybe<&2, String>},
    +h: {Bool.and(Bool.not(String.eq(q1, p0)), hfresh(t1, p0)) == True{} : Bool},
    ih: @+h2: {M.hfind(t1, i) == Some{q} : Maybe<&2, String>} -> @+h3: {hfresh(t1, p0) == True{} : Bool} -> {String.eq(q, p0) == False{} : Bool})
    -> {String.eq(q, p0) == False{} : Bool}:
  match c:
    case True{}:
      +e = SOME_INJS(q1, q, hf)
      Equal.trans(Bool, String.eq(q, p0), String.eq(q1, p0), False{}, Equal.cong(String, Bool, z => String.eq(z, p0), q, q1, Equal.sym(String, q1, q, e)),
        F1.nott(String.eq(q1, p0), F1.andl(Bool.not(String.eq(q1, p0)), hfresh(t1, p0), h)))
    case False{}:
      ih(hf, F1.andr(Bool.not(String.eq(q1, p0)), hfresh(t1, p0), h))

def HF_NE(t: List<&2, M.Hl>, +i: Nat, +q: String, +p0: String, +hf: {M.hfind(t, i) == Some{q} : Maybe<&2, String>}, +h: {hfresh(t, p0) == True{} : Bool})
    -> {String.eq(q, p0) == False{} : Bool}:
  match t:
    case Nil{}:
      MCLS({String.eq(q, p0) == False{} : Bool}, q, hf)
    case Con{M.Hl{+i1, +q1, l}, +t1}:
      HFN.c(Nat.is_eq(i1, i), q1, t1, i, q, p0, hf, h, +h2 => +h3 => HF_NE(t1, i, q, p0, h2, h3))

def HDA.d(d: Bool, +p0: String, +X: List<&2, String>, +hX: {M.sfresh(X, p0) == True{} : Bool})
    -> {M.smem(Bool.pick(List<&2, String>, d, p0 <> X, X), p0) == d : Bool}:
  match d:
    case True{}:
      Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.not(z), M.sfresh(X, p0))), String.eq(p0, p0), True{}, F1.seq(p0))
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), M.sfresh(X, p0), True{}, hX)

def HDB.d(d: Bool, +p0: String, +X: List<&2, String>, +q: String, +hne: {String.eq(p0, q) == False{} : Bool})
    -> {M.smem(Bool.pick(List<&2, String>, d, p0 <> X, X), q) == M.smem(X, q) : Bool}:
  match d:
    case True{}:
      Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.not(z), M.sfresh(X, q))), String.eq(p0, q), False{}, hne)
    case False{}:
      {==}

def HD.c(c: Bool, +i0: Nat, +p0: String, +t: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +i: Nat, +q: String,
    +hc: {Nat.is_eq(i0, i) == c : Bool},
    +hf: {Bool.pick(Maybe<&2, String>, c, Some{p0}, M.hfind(t, i)) == Some{q} : Maybe<&2, String>},
    +hd: {Bool.and(hfresh(t, p0), hdist(t)) == True{} : Bool},
    ih: @+h2: {M.hfind(t, i) == Some{q} : Maybe<&2, String>} -> @+h3: {hdist(t) == True{} : Bool} -> {M.smem(hdevp(t, ns), q) == is_dev(M.nget(ns, i)) : Bool})
    -> {M.smem(Bool.pick(List<&2, String>, is_dev(M.nget(ns, i0)), p0 <> hdevp(t, ns), hdevp(t, ns)), q) == is_dev(M.nget(ns, i)) : Bool}:
  match c:
    case True{}:
      +X = hdevp(t, ns)
      +hfr = F1.andl(hfresh(t, p0), hdist(t), hd)
      +ei = F11.NEQ_S(i0, i, hc)
      +eq = SOME_INJS(p0, q, hf)
      Equal.trans(Bool, M.smem(Bool.pick(List<&2, String>, is_dev(M.nget(ns, i0)), p0 <> X, X), q), M.smem(Bool.pick(List<&2, String>, is_dev(M.nget(ns, i0)), p0 <> X, X), p0), is_dev(M.nget(ns, i)),
        Equal.cong(String, Bool, z => M.smem(Bool.pick(List<&2, String>, is_dev(M.nget(ns, i0)), p0 <> X, X), z), q, p0, Equal.sym(String, p0, q, eq)),
        Equal.trans(Bool, M.smem(Bool.pick(List<&2, String>, is_dev(M.nget(ns, i0)), p0 <> X, X), p0), is_dev(M.nget(ns, i0)), is_dev(M.nget(ns, i)),
          HDA.d(is_dev(M.nget(ns, i0)), p0, X, HF_SF(t, ns, p0, hfr)),
          Equal.cong(Nat, Bool, z => is_dev(M.nget(ns, z)), i0, i, ei)))
    case False{}:
      +X = hdevp(t, ns)
      +hfr = F1.andl(hfresh(t, p0), hdist(t), hd)
      +hdt = F1.andr(hfresh(t, p0), hdist(t), hd)
      +hne = F14.SEQ_SYM(q, p0, HF_NE(t, i, q, p0, hf, hfr))
      Equal.trans(Bool, M.smem(Bool.pick(List<&2, String>, is_dev(M.nget(ns, i0)), p0 <> X, X), q), M.smem(X, q), is_dev(M.nget(ns, i)),
        HDB.d(is_dev(M.nget(ns, i0)), p0, X, q, hne), ih(hf, hdt))

# HF_DP: a path the memory finds for i is a device path exactly when i is a device
def HF_DP(hs: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +i: Nat, +q: String, +hf: {M.hfind(hs, i) == Some{q} : Maybe<&2, String>}, +hd: {hdist(hs) == True{} : Bool})
    -> {M.smem(hdevp(hs, ns), q) == is_dev(M.nget(ns, i)) : Bool}:
  match hs:
    case Nil{}:
      MCLS({M.smem(hdevp(Nil{}, ns), q) == is_dev(M.nget(ns, i)) : Bool}, q, hf)
    case Con{M.Hl{+i0, +p0, l}, +t}:
      HD.c(Nat.is_eq(i0, i), i0, p0, t, ns, i, q, {==}, hf, hd, +h2 => +h3 => HF_DP(t, ns, i, q, h2, h3))

def HU.n(c: Bool, +i0: Nat, +p: String, +t: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +hc: {is_dev(M.nget(ns, i0)) == c : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool},
    +hr: {Bool.pick(Bool, c, hrelu(t, [], im, ns), False{}) == True{} : Bool},
    ih: @+h2: {hrelu(t, [], im, ns) == True{} : Bool} -> {M.hfind([], j) == M.hfind(t, i) : Maybe<&2, String>})
    -> {M.hfind([], j) == Bool.pick(Maybe<&2, String>, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)) : Maybe<&2, String>}:
  match c:
    case True{}:
      -MS = Maybe<&2, String>
      +ene = DEVNE(ns, i0, i, hc, hv)
      Equal.trans(MS, M.hfind([], j), M.hfind(t, i), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)), ih(hr),
        Equal.cong(Bool, MS, z => Bool.pick(MS, z, Some{p}, M.hfind(t, i)), False{}, Nat.is_eq(i0, i), Equal.sym(Bool, Nat.is_eq(i0, i), False{}, ene)))
    case False{}:
      Arr.C1.Bool.clash.ft({M.hfind([], j) == Bool.pick(Maybe<&2, String>, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)) : Maybe<&2, String>}, hr)

def HU.c(c: Bool, +i0: Nat, +p: String, +t: List<&2, M.Hl>, +j0: Nat, +q: String, +l2: Nat, +u: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +hc: {is_dev(M.nget(ns, i0)) == c : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool},
    +hr: {Bool.pick(Bool, c, hrelu(t, Con{M.Hl{j0, q, l2}, u}, im, ns), Bool.and(Bool.and(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0)), hrelu(t, u, im, ns))) == True{} : Bool},
    ihd: @+h2: {hrelu(t, Con{M.Hl{j0, q, l2}, u}, im, ns) == True{} : Bool} -> {M.hfind(Con{M.Hl{j0, q, l2}, u}, j) == M.hfind(t, i) : Maybe<&2, String>},
    ihp: @+h2: {hrelu(t, u, im, ns) == True{} : Bool} -> {M.hfind(u, j) == M.hfind(t, i) : Maybe<&2, String>})
    -> {M.hfind(Con{M.Hl{j0, q, l2}, u}, j) == Bool.pick(Maybe<&2, String>, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)) : Maybe<&2, String>}:
  match c:
    case True{}:
      -MS = Maybe<&2, String>
      +ene = DEVNE(ns, i0, i, hc, hv)
      Equal.trans(MS, M.hfind(Con{M.Hl{j0, q, l2}, u}, j), M.hfind(t, i), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)), ihd(hr),
        Equal.cong(Bool, MS, z => Bool.pick(MS, z, Some{p}, M.hfind(t, i)), False{}, Nat.is_eq(i0, i), Equal.sym(Bool, Nat.is_eq(i0, i), False{}, ene)))
    case False{}:
      -MS = Maybe<&2, String>
      +A0 = Bool.and(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0))
      +ha = F1.andl(A0, hrelu(t, u, im, ns), hr)
      +epq = F1.seqs(p, q, F1.andl(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0), ha))
      +hm0 = F13.MEQ_S(F17.ilook(im, i0), j0, F1.andr(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0), ha))
      +eij = F19.INJ_EQ(im, i0, i, j0, j, hm0, hm, hT)
      +ih = ihp(F1.andr(A0, hrelu(t, u, im, ns), hr))
      Equal.trans(MS, Bool.pick(MS, Nat.is_eq(j0, j), Some{q}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{q}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)),
        Equal.cong(Bool, MS, z => Bool.pick(MS, z, Some{q}, M.hfind(u, j)), Nat.is_eq(j0, j), Nat.is_eq(i0, i), eij),
        Equal.trans(MS, Bool.pick(MS, Nat.is_eq(i0, i), Some{q}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)),
          Equal.cong(String, MS, z => Bool.pick(MS, Nat.is_eq(i0, i), Some{z}, M.hfind(u, j)), q, p, Equal.sym(String, p, q, epq)),
          Equal.cong(MS, MS, z => Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, z), M.hfind(u, j), M.hfind(t, i), ih)))

# HFU_REL: for a non-device, the target memory finds j as the source memory finds i
def HFU_REL(hs: List<&2, M.Hl>, ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat, +hr: {hrelu(hs, ht, im, ns) == True{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool})
    -> {M.hfind(ht, j) == M.hfind(hs, i) : Maybe<&2, String>}:
  match hs, ht:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{y, u}:
      Arr.C1.Bool.clash.ft({M.hfind(Con{y, u}, j) == M.hfind(Nil{}, i) : Maybe<&2, String>}, hr)
    case Con{M.Hl{+i0, +p, l}, +t}, Nil{}:
      HU.n(is_dev(M.nget(ns, i0)), i0, p, t, im, ns, i, j, {==}, hv, hr, +h2 => HFU_REL(t, [], im, ns, i, j, h2, hm, hT, hv))
    case Con{M.Hl{+i0, +p, l}, +t}, Con{M.Hl{+j0, +q, +l2}, +u}:
      HU.c(is_dev(M.nget(ns, i0)), i0, p, t, j0, q, l2, u, im, ns, i, j, {==}, hv, hm, hT, hr,
        +h2 => HFU_REL(t, Con{M.Hl{j0, q, l2}, u}, im, ns, i, j, h2, hm, hT, hv),
        +h2 => HFU_REL(t, u, im, ns, i, j, h2, hm, hT, hv))

# a device entry is skipped by hrelu
def HRU_DEV(+i: Nat, +p: String, +l: Nat, +hs: List<&2, M.Hl>, ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>,
    +hv: {is_dev(M.nget(ns, i)) == True{} : Bool}, +h: {hrelu(hs, ht, im, ns) == True{} : Bool}) -> {hrelu(Con{M.Hl{i, p, l}, hs}, ht, im, ns) == True{} : Bool}:
  match ht:
    case Nil{}:
      Equal.trans(Bool, Bool.pick(Bool, is_dev(M.nget(ns, i)), hrelu(hs, [], im, ns), False{}), hrelu(hs, [], im, ns), True{},
        Equal.cong(Bool, Bool, c => Bool.pick(Bool, c, hrelu(hs, [], im, ns), False{}), is_dev(M.nget(ns, i)), True{}, hv), h)
    case Con{M.Hl{+j, +q, +l2}, +u}:
      +Z = Bool.and(Bool.and(String.eq(p, q), F13.meq(F17.ilook(im, i), j)), hrelu(hs, u, im, ns))
      Equal.trans(Bool, Bool.pick(Bool, is_dev(M.nget(ns, i)), hrelu(hs, Con{M.Hl{j, q, l2}, u}, im, ns), Z), hrelu(hs, Con{M.Hl{j, q, l2}, u}, im, ns), True{},
        Equal.cong(Bool, Bool, c => Bool.pick(Bool, c, hrelu(hs, Con{M.Hl{j, q, l2}, u}, im, ns), Z), is_dev(M.nget(ns, i)), True{}, hv), h)

# the walks only push onto the memory: distinct paths at the end are distinct before
def HDS(mo: Maybe<&2, String>, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +h: {hdist(F21.va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hl))) == True{} : Bool}) -> {hdist(hl) == True{} : Bool}:
  match mo:
    case None{}:
      F1.andr(hfresh(hl, p), hdist(hl), h)
    case Some{q}:
      h

def HD_EMIT(n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va, +h: {hdist(F21.va_hl(M.vemit(False{}, n, i, p, w, acc))) == True{} : Bool}) -> {hdist(F21.va_hl(acc)) == True{} : Bool}:
  match n, acc:
    case Fs.NDir{m, ks}, M.Va{xs, hl}:
      h
    case Fs.NFree{}, a:
      h
    case Fs.NReg{+m, +d}, M.Va{+xs, +hl}:
      HDS(M.hfind(hl, i), M.ekind(Fs.NReg{m, d}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, h)
    case Fs.NSym{+m, +t}, M.Va{+xs, +hl}:
      HDS(M.hfind(hl, i), M.ekind(Fs.NSym{m, t}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, h)
    case Fs.NFifo{+m}, M.Va{+xs, +hl}:
      HDS(M.hfind(hl, i), M.ekind(Fs.NFifo{m}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, h)
    case Fs.NDev{+m, +b, +x, +y}, M.Va{+xs, +hl}:
      HDS(M.hfind(hl, i), M.ekind(Fs.NDev{m, b, x, y}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, h)

def HD_VW(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +acc: M.Va, +h: {hdist(F21.va_hl(M.vw(f, ks, False{}, w, pre, acc))) == True{} : Bool}) -> {hdist(F21.va_hl(acc)) == True{} : Bool}:
  match f, ks:
    case 0n, Nil{}:
      h
    case 0n, Con{k, r}:
      h
    case 1n+g, Nil{}:
      h
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}:
      +p = String.append(pre, n)
      +nn = M.nget(Fs.nodes(w), i)
      +E = M.vemit(False{}, nn, i, p, w, acc)
      +X = M.vw(g, M.subkids(nn), False{}, w, String.append(p, "/"), E)
      HD_EMIT(nn, i, p, w, acc, HD_VW(g, M.subkids(nn), w, String.append(p, "/"), E, HD_VW(1n+g, r, w, pre, X, h)))

# One entry
# ---------

def VSEENU(mo: Maybe<&2, String>, +k: Fs.EKind, +ma: Fs.Meta, +mb: Fs.Meta, +i: Nat, +j: Nat, +p: String, +nl: Nat, +nl2: Nat,
    +xs: List<&2, Fs.Xe>, +xt: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +ht: List<&2, M.Hl>, +w: Fs.World, +W: Fs.World, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32,
    +hq: {M.hfind(hs, i) == mo : Maybe<&2, String>}, +hd: {hdist(hs) == True{} : Bool},
    +hm: {F13.meq(F17.ilook(im, i), j) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool},
    +hkk: {M.k_keep(k, udrop(F21.xents(xs))) == True{} : Bool}, +hkd: {M.k_drop(k, p, udrop(F21.xents(xs))) == udrop(F21.xents(xs)) : List<&2, String>},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.v_seen(mo, False{}, w, k, ma, i, p, nl, xs, hs), M.v_seen(mo, False{}, W, M.k_own(k, eu, eg), mb, j, p, nl2, xt, ht), im, ns, eu, eg):
  match mo:
    case None{}:
      -L = List<&2, Fs.Ent>
      -LS = List<&2, String>
      +E = F21.xents(xs)
      +D = udrop(E)
      +K = {Fs.Ent{p, M.k_own(k, eu, eg)} : Fs.Ent}
      +HS = hdevp(hs, ns)
      +ht2 = {Con{M.Hl{j, p, Nat.sub(nl2, 1n)}, ht} : List<&2, M.Hl>}
      +Z = Bool.and(Bool.and(String.eq(p, p), F13.meq(F17.ilook(im, i), j)), hrelu(hs, ht, im, ns))
      (Equal.trans(L, K <> F21.xents(xt), K <> uout(E, eu, eg), Bool.pick(L, M.k_keep(k, D), K <> uout(E, eu, eg), uout(E, eu, eg)),
         Equal.cong(L, L, z => K <> z, F21.xents(xt), uout(E, eu, eg), e1),
         Equal.cong(Bool, L, c => Bool.pick(L, c, K <> uout(E, eu, eg), uout(E, eu, eg)), True{}, M.k_keep(k, D), Equal.sym(Bool, M.k_keep(k, D), True{}, hkk))),
       (Equal.trans(LS, M.k_drop(k, p, D), D, Bool.pick(LS, is_dev(M.nget(ns, i)), p <> HS, HS), hkd,
          Equal.trans(LS, D, HS, Bool.pick(LS, is_dev(M.nget(ns, i)), p <> HS, HS), e2,
            Equal.cong(Bool, LS, c => Bool.pick(LS, c, p <> HS, HS), False{}, is_dev(M.nget(ns, i)), Equal.sym(Bool, is_dev(M.nget(ns, i)), False{}, hv)))),
        Equal.trans(Bool, Bool.pick(Bool, is_dev(M.nget(ns, i)), hrelu(hs, ht2, im, ns), Z), Z, True{},
          Equal.cong(Bool, Bool, c => Bool.pick(Bool, c, hrelu(hs, ht2, im, ns), Z), is_dev(M.nget(ns, i)), False{}, hv),
          F11.ANDT(Bool.and(String.eq(p, p), F13.meq(F17.ilook(im, i), j)), hrelu(hs, ht, im, ns), F11.ANDT(String.eq(p, p), F13.meq(F17.ilook(im, i), j), F1.seq(p), hm), h3))))
    case Some{+q}:
      -L = List<&2, Fs.Ent>
      -LS = List<&2, String>
      +E = F21.xents(xs)
      +D = udrop(E)
      +K = {Fs.Ent{p, Fs.ELink{q}} : Fs.Ent}
      +hsm = Equal.trans(Bool, M.smem(D, q), M.smem(hdevp(hs, ns), q), False{}, Equal.cong(LS, Bool, z => M.smem(z, q), D, hdevp(hs, ns), e2),
        Equal.trans(Bool, M.smem(hdevp(hs, ns), q), is_dev(M.nget(ns, i)), False{}, HF_DP(hs, ns, i, q, hq, hd), hv))
      (Equal.trans(L, K <> F21.xents(xt), K <> uout(E, eu, eg), Bool.pick(L, Bool.not(M.smem(D, q)), K <> uout(E, eu, eg), uout(E, eu, eg)),
         Equal.cong(L, L, z => K <> z, F21.xents(xt), uout(E, eu, eg), e1),
         Equal.cong(Bool, L, c => Bool.pick(L, Bool.not(c), K <> uout(E, eu, eg), uout(E, eu, eg)), False{}, M.smem(D, q), Equal.sym(Bool, M.smem(D, q), False{}, hsm))),
       (e2, h3))

# a source device: the target does not move
def VSEEND(mo: Maybe<&2, String>, +k: Fs.EKind, +ma: Fs.Meta, +i: Nat, +p: String, +nl: Nat,
    +xs: List<&2, Fs.Xe>, +xt: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +ht: List<&2, M.Hl>, +w: Fs.World, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32,
    +hq: {M.hfind(hs, i) == mo : Maybe<&2, String>}, +hd: {hdist(hs) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == True{} : Bool},
    +hkk: {M.k_keep(k, udrop(F21.xents(xs))) == False{} : Bool}, +hkd: {M.k_drop(k, p, udrop(F21.xents(xs))) == p <> udrop(F21.xents(xs)) : List<&2, String>},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.v_seen(mo, False{}, w, k, ma, i, p, nl, xs, hs), M.Va{xt, ht}, im, ns, eu, eg):
  match mo:
    case None{}:
      -L = List<&2, Fs.Ent>
      -LS = List<&2, String>
      +E = F21.xents(xs)
      +D = udrop(E)
      +K = {Fs.Ent{p, M.k_own(k, eu, eg)} : Fs.Ent}
      +HS = hdevp(hs, ns)
      (Equal.trans(L, F21.xents(xt), uout(E, eu, eg), Bool.pick(L, M.k_keep(k, D), K <> uout(E, eu, eg), uout(E, eu, eg)), e1,
         Equal.cong(Bool, L, c => Bool.pick(L, c, K <> uout(E, eu, eg), uout(E, eu, eg)), False{}, M.k_keep(k, D), Equal.sym(Bool, M.k_keep(k, D), False{}, hkk))),
       (Equal.trans(LS, M.k_drop(k, p, D), p <> D, Bool.pick(LS, is_dev(M.nget(ns, i)), p <> HS, HS), hkd,
          Equal.trans(LS, p <> D, p <> HS, Bool.pick(LS, is_dev(M.nget(ns, i)), p <> HS, HS), Equal.cong(LS, LS, z => p <> z, D, HS, e2),
            Equal.cong(Bool, LS, c => Bool.pick(LS, c, p <> HS, HS), True{}, is_dev(M.nget(ns, i)), Equal.sym(Bool, is_dev(M.nget(ns, i)), True{}, hv)))),
        HRU_DEV(i, p, Nat.sub(nl, 1n), hs, ht, im, ns, hv, h3)))
    case Some{+q}:
      -L = List<&2, Fs.Ent>
      -LS = List<&2, String>
      +E = F21.xents(xs)
      +D = udrop(E)
      +K = {Fs.Ent{p, Fs.ELink{q}} : Fs.Ent}
      +hsm = Equal.trans(Bool, M.smem(D, q), M.smem(hdevp(hs, ns), q), True{}, Equal.cong(LS, Bool, z => M.smem(z, q), D, hdevp(hs, ns), e2),
        Equal.trans(Bool, M.smem(hdevp(hs, ns), q), is_dev(M.nget(ns, i)), True{}, HF_DP(hs, ns, i, q, hq, hd), hv))
      (Equal.trans(L, F21.xents(xt), uout(E, eu, eg), Bool.pick(L, Bool.not(M.smem(D, q)), K <> uout(E, eu, eg), uout(E, eu, eg)), e1,
         Equal.cong(Bool, L, c => Bool.pick(L, Bool.not(c), K <> uout(E, eu, eg), uout(E, eu, eg)), True{}, M.smem(D, q), Equal.sym(Bool, M.smem(D, q), True{}, hsm))),
       (e2, h3))

def VNDU(+i: Nat, +j: Nat, +p: String, +mb: Fs.Meta, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32,
    +hda: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfa: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hv: {is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg))
    -> RRU(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As), M.v_nd(False{}, W, M.k_own(M.ekind(M.nget(Fs.nodes(w), i)), eu, eg), mb, j, p, At), im, Fs.nodes(w), eu, eg):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, +h3):
              -MS = Maybe<&2, String>
              +ns = Fs.nodes(w)
              +a = M.nget(ns, i)
              +k = M.ekind(a)
              +ko = M.k_own(k, eu, eg)
              +D = udrop(F21.xents(xs))
              +ef = HFU_REL(hs, ht, im, ns, i, j, h3, hm, hT, hv)
              +hmq = Equal.trans(Bool, F13.meq(F17.ilook(im, i), j), F13.meq(Some{j}, j), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im, i), Some{j}, hm), F11.NEQ_R(j))
              +nl = M.nlink(ns, i)
              +nl2 = M.nlink(Fs.nodes(W), j)
              +S = M.v_seen(M.hfind(hs, i), False{}, w, k, M.meta_of(a), i, p, nl, xs, hs)
              +T1 = M.v_seen(M.hfind(hs, i), False{}, W, ko, mb, j, p, nl2, xt, ht)
              +T2 = M.v_seen(M.hfind(ht, j), False{}, W, ko, mb, j, p, nl2, xt, ht)
              RRU_RW(S, T1, T2, im, ns, eu, eg, Equal.cong(MS, M.Va, z => M.v_seen(z, False{}, W, ko, mb, j, p, nl2, xt, ht), M.hfind(ht, j), M.hfind(hs, i), ef),
                VSEENU(M.hfind(hs, i), k, M.meta_of(a), mb, i, j, p, nl, nl2, xs, xt, hs, ht, w, W, im, ns, eu, eg, {==}, hH, hmq, hv,
                  KK_N(a, hda, hfa, hv, D), KD_N(a, hv, hda, hfa, p, D), e1, e2, h3))

def VNDD(+i: Nat, +p: String, +w: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32,
    +hv: {is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool}, r: RRU(As, At, im, Fs.nodes(w), eu, eg))
    -> RRU(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As), At, im, Fs.nodes(w), eu, eg):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, +h3):
              +ns = Fs.nodes(w)
              +a = M.nget(ns, i)
              +D = udrop(F21.xents(xs))
              VSEEND(M.hfind(hs, i), M.ekind(a), M.meta_of(a), i, p, M.nlink(ns, i), xs, xt, hs, ht, w, im, ns, eu, eg, {==}, hH, hv,
                KK_D(a, hv, D), KD_D(a, hv, p, D), e1, e2, h3)

# a non-directory, non-device pair
def EMITU_N(+i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, +As: M.Va, +At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32,
    +hda: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfa: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hv: {is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +ek: {M.ekind(F17.nd(M.nget(Fs.nodes(W), j))) == M.k_own(M.ekind(M.nget(Fs.nodes(w), i)), eu, eg) : Fs.EKind},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg))
    -> RRU(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At), im, Fs.nodes(w), eu, eg):
  +ns = Fs.nodes(w)
  +a = M.nget(ns, i)
  +b = M.nget(Fs.nodes(W), j)
  +hdb = NDKU_D(b, a, eu, eg, hda, hfa, ek)
  +hfb = NDKU_F(b, a, eu, eg, hda, hfa, ek)
  +ekb = NDKU_E(b, a, eu, eg, hda, hfa, ek)
  +S1 = M.v_nd(False{}, w, M.ekind(a), M.meta_of(a), i, p, As)
  +T1 = M.v_nd(False{}, W, M.k_own(M.ekind(a), eu, eg), M.meta_of(b), j, p, At)
  r1 = VNDU(i, j, p, M.meta_of(b), w, W, As, At, im, eu, eg, hda, hfa, hv, hm, hT, hH, r)
  +eT = Equal.trans(M.Va, M.vemit(False{}, b, j, p, W, At), M.v_nd(False{}, W, M.ekind(b), M.meta_of(b), j, p, At), T1,
    F20.VEMIT_ND(False{}, b, j, p, W, At, hdb, hfb),
    Equal.cong(Fs.EKind, M.Va, z => M.v_nd(False{}, W, z, M.meta_of(b), j, p, At), M.ekind(b), M.k_own(M.ekind(a), eu, eg), ekb))
  RRU_RWS(S1, M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im, ns, eu, eg, F20.VEMIT_ND(False{}, a, i, p, w, As, hda, hfa),
    RRU_RW(S1, T1, M.vemit(False{}, b, j, p, W, At), im, ns, eu, eg, eT, r1))

# a directory pair
def EDU.b(+m: Fs.Meta, ks: List<&2, Fs.Kid>, b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32,
    +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.m_own(m, eu, eg) : Fs.Meta},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg):
  match b:
    case Fs.NDir{+m2, kt}:
      -L = List<&2, Fs.Ent>
      +mo = M.m_own(m, eu, eg)
      (Equal.trans(L, Fs.Ent{p, Fs.EDir{m2}} <> F21.xents(xt), Fs.Ent{p, Fs.EDir{mo}} <> F21.xents(xt), Fs.Ent{p, Fs.EDir{mo}} <> uout(F21.xents(xs), eu, eg),
         Equal.cong(Fs.Meta, L, z => Fs.Ent{p, Fs.EDir{z}} <> F21.xents(xt), m2, mo, hm),
         Equal.cong(L, L, z => Fs.Ent{p, Fs.EDir{mo}} <> z, F21.xents(xt), uout(F21.xents(xs), eu, eg), e1)),
       (e2, h3))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NFree{}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hdb)
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NReg{x, d}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hdb)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NSym{x, t}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hdb)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NFifo{x}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hdb)
    case Fs.NDev{x, y, z, u}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NDev{x, y, z, u}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hdb)

def EDU.a(a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32,
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.m_own(M.meta_of(a), eu, eg) : Fs.Meta},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.vemit(False{}, a, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg):
  match a:
    case Fs.NDir{+m, +ks}:
      EDU.b(m, ks, b, i, j, p, w, W, xs, hs, xt, ht, im, ns, eu, eg, hdb, hm, e1, e2, h3)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NFree{}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hda)
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NReg{x, d}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hda)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NSym{x, t}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hda)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NFifo{x}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hda)
    case Fs.NDev{x, y, z, u}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDev{x, y, z, u}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg), hda)

def EMITU_D(+a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32,
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.m_own(M.meta_of(a), eu, eg) : Fs.Meta}, r: RRU(As, At, im, ns, eu, eg))
    -> RRU(M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im, ns, eu, eg):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, +h3):
              EDU.a(a, b, i, j, p, w, W, xs, hs, xt, ht, im, ns, eu, eg, hda, hdb, hm, e1, e2, h3)

# a source device and its (empty) subtree: only the source moves
def DEVSTEP(+g: Nat, +i: Nat, +p: String, +w: Fs.World, +As: M.Va, +At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32,
    +hv: {is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool}, r: RRU(As, At, im, Fs.nodes(w), eu, eg))
    -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)), At, im, Fs.nodes(w), eu, eg):
  +a = M.nget(Fs.nodes(w), i)
  +hda = DEV_ND(a, hv)
  +hfa = DEV_NF(a, hv)
  +E = M.vemit(False{}, a, i, p, w, As)
  +V = M.v_nd(False{}, w, M.ekind(a), M.meta_of(a), i, p, As)
  +e = Equal.trans(M.Va, M.vw(g, M.subkids(a), False{}, w, String.append(p, "/"), E), E, V,
    F21.VW0(g, M.subkids(a), False{}, w, String.append(p, "/"), E, F20.KO_ND(a, hda)), F20.VEMIT_ND(False{}, a, i, p, w, As, hda, hfa))
  RRU_RWS(V, M.vw(g, M.subkids(a), False{}, w, String.append(p, "/"), E), At, im, Fs.nodes(w), eu, eg, e, VNDD(i, p, w, As, At, im, eu, eg, hv, hH, r))

# The lockstep walk, not as root
# ------------------------------

def LSU.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +w: Fs.World, +W: Fs.World, +p: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +eu: U32, +eg: U32,
    +hK: {F20.imk(im, Fs.nodes(W)) == imku(im, Fs.nodes(w), eu, eg) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmu(dp, Fs.nodes(w), eu, eg) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hb: {M.is_dir(M.nget(Fs.nodes(w), i)) == b : Bool},
    +hv: {is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(F18.kd0(j, Fs.nodes(W), A, B, dp, i), krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), Fs.nodes(w), Fs.nodes(W), im, dp, A, B)), F18.knd(i, j, Fs.nodes(w), im)) == True{} : Bool},
    +hA: {hdist(F21.va_hl(As)) == True{} : Bool},
    +hX: {hdist(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)))) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg),
    ih: @+kt: List<&2, Fs.Kid> -> @+hr: {krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool} -> @+X: M.Va -> @+Y: M.Va
      -> @+hx: {hdist(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X))) == True{} : Bool} -> @rx: RRU(X, Y, im, Fs.nodes(w), eu, eg)
      -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X), M.vw(g, kt, False{}, W, String.append(p, "/"), Y), im, Fs.nodes(w), eu, eg))
    -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)),
          M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im, Fs.nodes(w), eu, eg):
  match b:
    case True{}:
      +ns = Fs.nodes(w)
      +NS = Fs.nodes(W)
      +a = M.nget(ns, i)
      +bn = M.nget(NS, j)
      +q = String.append(p, "/")
      +X = M.vemit(False{}, a, i, p, w, As)
      +Y = M.vemit(False{}, bn, j, p, W, At)
      +K0 = F18.kd0(j, NS, A, B, dp, i)
      +KR = krelu(g, M.subkids(a), M.kids_of(bn), ns, NS, im, dp, A, B)
      +h0 = F1.andl(K0, KR, h)
      +hr = F1.andr(K0, KR, h)
      +h01 = F1.andl(Bool.and(M.is_dir(bn), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn))), h0)
      +h02 = F1.andr(Bool.and(M.is_dir(bn), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn))), h0)
      +hdb = F1.andl(M.is_dir(bn), F18.inr(j, A, B), h01)
      +hpm = F1.andl(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn)), h02)
      +hso = F1.andr(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn)), h02)
      +hm = PMEM_EQU(dp, NS, ns, eu, eg, i, j, hD, hpm)
      r1 = EMITU_D(a, bn, i, j, p, w, W, As, At, im, ns, eu, eg, hb, hdb, hm, r)
      r2 = ih(M.kids_of(bn), hr, X, Y, hX, r1)
      +S2 = M.vw(g, M.subkids(a), False{}, w, q, X)
      RRU_RW(S2, M.vw(g, M.kids_of(bn), False{}, W, q, Y), M.vw(g, M.subkids(bn), False{}, W, q, Y), im, ns, eu, eg,
        Equal.cong(List<&2, Fs.Kid>, M.Va, z => M.vw(g, z, False{}, W, q, Y), M.subkids(bn), M.kids_of(bn), F9.KSORT_ID(M.kids_of(bn), hso)), r2)
    case False{}:
      +ns = Fs.nodes(w)
      +NS = Fs.nodes(W)
      +a = M.nget(ns, i)
      +bn = M.nget(NS, j)
      +q = String.append(p, "/")
      +X = M.vemit(False{}, a, i, p, w, As)
      +Y = M.vemit(False{}, bn, j, p, W, At)
      +hfa = F1.nott(M.is_free(a), F1.andl(Bool.not(M.is_free(a)), F13.meq(F17.ilook(im, i), j), h))
      +hm = F13.MEQ_S(F17.ilook(im, i), j, F1.andr(Bool.not(M.is_free(a)), F13.meq(F17.ilook(im, i), j), h))
      +ek = IMK_EQU(im, NS, ns, eu, eg, i, j, hK, hm)
      +hdb = NDKU_D(bn, a, eu, eg, hb, hfa, ek)
      r1 = EMITU_N(i, j, p, w, W, As, At, im, eu, eg, hb, hfa, hv, ek, hm, hT, hA, r)
      RRU_RWS(X, M.vw(g, M.subkids(a), False{}, w, q, X), M.vw(g, M.subkids(bn), False{}, W, q, Y), im, ns, eu, eg,
        F21.VW0(g, M.subkids(a), False{}, w, q, X, F20.KO_ND(a, hb)),
        RRU_RW(X, Y, M.vw(g, M.subkids(bn), False{}, W, q, Y), im, ns, eu, eg, F21.VW0(g, M.subkids(bn), False{}, W, q, Y, F20.KO_ND(bn, hdb)), r1))

# source kid i against an empty target list: i must be a device
def LSU.n(c: Bool, +g: Nat, +n: String, +i: Nat, +rs: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +eu: U32, +eg: U32,
    +hc: {is_dev(M.nget(Fs.nodes(w), i)) == c : Bool},
    +hk: {Bool.pick(Bool, c, krelu(1n+g, rs, [], Fs.nodes(w), Fs.nodes(W), im, dp, A, B), False{}) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As))) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg),
    ih: @+X: M.Va -> @rx: RRU(X, At, im, Fs.nodes(w), eu, eg) -> @+hx: {hdist(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X))) == True{} : Bool}
      -> @+hk2: {krelu(1n+g, rs, [], Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool} -> RRU(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, [], False{}, W, pre, At), im, Fs.nodes(w), eu, eg))
    -> RRU(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As), M.vw(1n+g, [], False{}, W, pre, At), im, Fs.nodes(w), eu, eg):
  match c:
    case True{}:
      +a = M.nget(Fs.nodes(w), i)
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +E = M.vemit(False{}, a, i, p, w, As)
      +X = M.vw(g, M.subkids(a), False{}, w, q, E)
      +hX = HD_VW(1n+g, rs, w, pre, X, hH)
      +hA = HD_EMIT(a, i, p, w, As, HD_VW(g, M.subkids(a), w, q, E, hX))
      ih(X, DEVSTEP(g, i, p, w, As, At, im, eu, eg, hc, hA, r), hH, hk)
    case False{}:
      Arr.C1.Bool.clash.ft(RRU(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As), M.vw(1n+g, [], False{}, W, pre, At), im, Fs.nodes(w), eu, eg), hk)

# source kid i against target kid j: skip i if a device, else a pair
def LSU.c(c: Bool, +g: Nat, +n: String, +i: Nat, +rs: List<&2, Fs.Kid>, +n2: String, +j: Nat, +rt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +eu: U32, +eg: U32,
    +hK: {F20.imk(im, Fs.nodes(W)) == imku(im, Fs.nodes(w), eu, eg) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmu(dp, Fs.nodes(w), eu, eg) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hc: {is_dev(M.nget(Fs.nodes(w), i)) == c : Bool},
    +hk: {Bool.pick(Bool, c, krelu(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, Fs.nodes(w), Fs.nodes(W), im, dp, A, B),
      Bool.and(Bool.and(String.eq(n, n2), Bool.pick(Bool, M.is_dir(M.nget(Fs.nodes(w), i)), Bool.and(F18.kd0(j, Fs.nodes(W), A, B, dp, i), krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), Fs.nodes(w), Fs.nodes(W), im, dp, A, B)), F18.knd(i, j, Fs.nodes(w), im))),
        krelu(1n+g, rs, rt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B))) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As))) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg),
    ihd: @+X: M.Va -> @rx: RRU(X, At, im, Fs.nodes(w), eu, eg) -> @+hx: {hdist(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X))) == True{} : Bool}
      -> @+hk2: {krelu(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> RRU(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im, Fs.nodes(w), eu, eg),
    ihi: @+kt: List<&2, Fs.Kid> -> @+hr: {krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool} -> @+X: M.Va -> @+Y: M.Va
      -> @+hx: {hdist(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), X))) == True{} : Bool} -> @rx: RRU(X, Y, im, Fs.nodes(w), eu, eg)
      -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), X), M.vw(g, kt, False{}, W, String.append(String.append(pre, n), "/"), Y), im, Fs.nodes(w), eu, eg),
    ihr: @+X: M.Va -> @+Y: M.Va -> @rx: RRU(X, Y, im, Fs.nodes(w), eu, eg) -> @+hx: {hdist(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X))) == True{} : Bool}
      -> @+hk2: {krelu(1n+g, rs, rt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> RRU(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, rt, False{}, W, pre, Y), im, Fs.nodes(w), eu, eg))
    -> RRU(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im, Fs.nodes(w), eu, eg):
  match c:
    case True{}:
      +a = M.nget(Fs.nodes(w), i)
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +E = M.vemit(False{}, a, i, p, w, As)
      +X = M.vw(g, M.subkids(a), False{}, w, q, E)
      +hX = HD_VW(1n+g, rs, w, pre, X, hH)
      +hA = HD_EMIT(a, i, p, w, As, HD_VW(g, M.subkids(a), w, q, E, hX))
      ihd(X, DEVSTEP(g, i, p, w, As, At, im, eu, eg, hc, hA, r), hH, hk)
    case False{}:
      +ns = Fs.nodes(w)
      +NS = Fs.nodes(W)
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +P = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P), krelu(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P), krelu(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +en = F1.seqs(n, n2, F1.andl(String.eq(n, n2), P, ha))
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +E = M.vemit(False{}, M.nget(ns, i), i, p, w, As)
      +X = M.vw(g, S, False{}, w, q, E)
      +Y = M.vw(g, M.subkids(M.nget(NS, j)), False{}, W, q, M.vemit(False{}, M.nget(NS, j), j, p, W, At))
      +hX = HD_VW(1n+g, rs, w, pre, X, hH)
      +hA = HD_EMIT(M.nget(ns, i), i, p, w, As, HD_VW(g, S, w, q, E, hX))
      r1 = LSU.k(D, g, i, j, w, W, p, As, At, im, dp, A, B, eu, eg, hK, hD, hT, {==}, hc, F1.andr(String.eq(n, n2), P, ha), hA, hX, r, ihi)
      r3 = ihr(X, Y, r1, hH, hb)
      RRU_RW(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, rt, False{}, W, pre, Y), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im, ns, eu, eg,
        Equal.cong(String, M.Va, z => M.vw(1n+g, Con{Fs.Kid{z, j}, rt}, False{}, W, pre, At), n2, n, Equal.sym(String, n, n2, en)), r3)

# LSU: under krelu (the content equations owned by (eu, eg), image targets
# distinct) and distinct paths in the source walk's memory, the target walk
# stays unpriv_ents's output on the source walk
def LSU(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +eu: U32, +eg: U32,
    +hk: {krelu(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hK: {F20.imk(im, Fs.nodes(W)) == imku(im, Fs.nodes(w), eu, eg) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmu(dp, Fs.nodes(w), eu, eg) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(f, ks, False{}, w, pre, As))) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg))
    -> RRU(M.vw(f, ks, False{}, w, pre, As), M.vw(f, kt, False{}, W, pre, At), im, Fs.nodes(w), eu, eg):
  match f, ks, kt:
    case 0n, Nil{}, Nil{}:
      r
    case 0n, Nil{}, Con{y, r2}:
      r
    case 0n, Con{x, r1}, Nil{}:
      r
    case 0n, Con{x, r1}, Con{y, r2}:
      r
    case 1n+g, Nil{}, Nil{}:
      r
    case 1n+g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft(RRU(M.vw(1n+g, Nil{}, False{}, w, pre, As), M.vw(1n+g, Con{y, r2}, False{}, W, pre, At), im, Fs.nodes(w), eu, eg), hk)
    case 1n+g, Con{Fs.Kid{+n, +i}, +rs}, Nil{}:
      LSU.n(is_dev(M.nget(Fs.nodes(w), i)), g, n, i, rs, w, W, pre, As, At, im, dp, A, B, eu, eg, {==}, hk, hH, r,
        +X => rx => +hx => +hk2 => LSU(1n+g, rs, [], w, W, pre, X, At, im, dp, A, B, eu, eg, hk2, hK, hD, hT, hx, rx))
    case 1n+g, Con{Fs.Kid{+n, +i}, +rs}, Con{Fs.Kid{+n2, +j}, +rt}:
      LSU.c(is_dev(M.nget(Fs.nodes(w), i)), g, n, i, rs, n2, j, rt, w, W, pre, As, At, im, dp, A, B, eu, eg, hK, hD, hT, {==}, hk, hH, r,
        +X => rx => +hx => +hk2 => LSU(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, w, W, pre, X, At, im, dp, A, B, eu, eg, hk2, hK, hD, hT, hx, rx),
        +kt2 => +hr => +X2 => +Y2 => +hx => rx => LSU(g, M.subkids(M.nget(Fs.nodes(w), i)), kt2, w, W, String.append(String.append(pre, n), "/"), X2, Y2, im, dp, A, B, eu, eg, hr, hK, hD, hT, hx, rx),
        +X => +Y => rx => +hx => +hk2 => LSU(1n+g, rs, rt, w, W, pre, X, Y, im, dp, A, B, eu, eg, hk2, hK, hD, hT, hx, rx))

# The views
# ---------

def UPC(c: Bool, +U: List<&2, Fs.Ent>, +E: Fs.Ent, +Z: List<&2, Fs.Ent>)
    -> {F21.erev(U, M.eapp(Bool.pick(List<&2, Fs.Ent>, c, [E], []), Z)) == F21.erev(Bool.pick(List<&2, Fs.Ent>, c, E <> U, U), Z) : List<&2, Fs.Ent>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# unpriv_ents on a reversed list: uout's output, reversed
def UP_EREV(L: List<&2, Fs.Ent>, +acc: List<&2, Fs.Ent>, +eu: U32, +eg: U32)
    -> {M.unpriv_ents(F21.erev(L, acc), eu, eg, []) == F21.erev(uout(L, eu, eg), M.unpriv_ents(acc, eu, eg, udrop(L))) : List<&2, Fs.Ent>}:
  match L:
    case Nil{}:
      {==}
    case Con{Fs.Ent{+p, +k}, +t}:
      -LE = List<&2, Fs.Ent>
      +D = udrop(t)
      Equal.trans(LE, M.unpriv_ents(F21.erev(t, Fs.Ent{p, k} <> acc), eu, eg, []), F21.erev(uout(t, eu, eg), M.unpriv_ents(Fs.Ent{p, k} <> acc, eu, eg, D)),
        F21.erev(Bool.pick(LE, M.k_keep(k, D), Fs.Ent{p, M.k_own(k, eu, eg)} <> uout(t, eu, eg), uout(t, eu, eg)), M.unpriv_ents(acc, eu, eg, M.k_drop(k, p, D))),
        UP_EREV(t, Fs.Ent{p, k} <> acc, eu, eg),
        UPC(M.k_keep(k, D), uout(t, eu, eg), Fs.Ent{p, M.k_own(k, eu, eg)}, M.unpriv_ents(acc, eu, eg, M.k_drop(k, p, D))))

def LSUV.r(+A1: M.Va, +T1: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, r: RRU(A1, T1, im, ns, eu, eg))
    -> {M.unpriv_ents(M.ents(M.va_xs(A1), []), eu, eg, []) == M.ents(M.va_xs(T1), []) : List<&2, Fs.Ent>}:
  match r:
    case (+e1, r2):
      -L = List<&2, Fs.Ent>
      +xs = M.va_xs(A1)
      +xt = M.va_xs(T1)
      Equal.trans(L, M.unpriv_ents(M.ents(xs, []), eu, eg, []), M.unpriv_ents(F21.erev(F21.xents(xs), []), eu, eg, []), M.ents(xt, []),
        Equal.cong(L, L, z => M.unpriv_ents(z, eu, eg, []), M.ents(xs, []), F21.erev(F21.xents(xs), []), F21.ENTS_XE(xs, [])),
        Equal.trans(L, M.unpriv_ents(F21.erev(F21.xents(xs), []), eu, eg, []), F21.erev(uout(F21.xents(xs), eu, eg), []), M.ents(xt, []),
          UP_EREV(F21.xents(xs), [], eu, eg),
          Equal.trans(L, F21.erev(uout(F21.xents(xs), eu, eg), []), F21.erev(F21.xents(xt), []), M.ents(xt, []),
            Equal.cong(L, L, z => F21.erev(z, []), uout(F21.xents(xs), eu, eg), F21.xents(xt), Equal.sym(L, F21.xents(xt), uout(F21.xents(xs), eu, eg), e1)),
            Equal.sym(L, M.ents(xt, []), F21.erev(F21.xents(xt), []), F21.ENTS_XE(xt, [])))))

# LSU_VIEW: from empty walks, unpriv_ents of the source view is the target view
def LSU_VIEW(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +eu: U32, +eg: U32,
    +hk: {krelu(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hK: {F20.imk(im, Fs.nodes(W)) == imku(im, Fs.nodes(w), eu, eg) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmu(dp, Fs.nodes(w), eu, eg) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(f, ks, False{}, w, "", M.Va{[], []}))) == True{} : Bool})
    -> {M.unpriv_ents(M.ents(M.va_xs(M.vw(f, ks, False{}, w, "", M.Va{[], []})), []), eu, eg, []) == M.ents(M.va_xs(M.vw(f, kt, False{}, W, "", M.Va{[], []})), []) : List<&2, Fs.Ent>}:
  LSUV.r(M.vw(f, ks, False{}, w, "", M.Va{[], []}), M.vw(f, kt, False{}, W, "", M.Va{[], []}), im, Fs.nodes(w), eu, eg,
    LSU(f, ks, kt, w, W, "", M.Va{[], []}, M.Va{[], []}, im, dp, A, B, eu, eg, hk, hK, hD, hT, hH, RRU0(im, Fs.nodes(w), eu, eg)))
