# The final comparison, not as root: LSU walks a source directory's kids
# and a target directory's kids in lockstep under krelu (krel skipping
# source devices, which an unprivileged extraction does not create). The
# target's entries are unpriv_ents's output on the source's so far,
# re-shown through kx with the runner's names (uout/udrop: its step on a
# newest-first list; the target node is owned by (eu, eg), so the target
# walk decides ns again with those ids and names), the dropped paths are
# the device paths of the source's hard-link memory (hdevp), and the
# memories are related skipping device entries (hrelu). Kinds come as in
# fsm21 (paths of directory pairs: kdpu; non-directories: hktu == hksu over
# the source walk's final memory, devices skipped). A link to a device is
# dropped and a link to anything else kept because the memory's paths are
# distinct (hdist). LSU_VIEW: ekx(unpriv_ents of the source view, runner's
# names) is the target's.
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
import ./fsm21a.bend as F21A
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

# the directory pairs' paths, skipping source devices as krelu does
def kdpu(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>) -> Bool:
  match f, ks, kt:
    case 0n, ks, kt:
      True{}
    case 1n+g, Nil{}, Nil{}:
      True{}
    case 1n+g, Nil{}, Con{y, r2}:
      True{}
    case 1n+g, Con{Fs.Kid{n, +i}, +r}, Nil{}:
      Bool.pick(Bool, is_dev(M.nget(ns, i)), kdpu(1n+g, r, [], pre, ns, NS, dp, dpp), True{})
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(F21A.ppm(dp, dpp, i, j, p), kdpu(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp)), True{})
      Bool.pick(Bool, is_dev(M.nget(ns, i)), kdpu(1n+g, r, Con{Fs.Kid{n2, j}, r2}, pre, ns, NS, dp, dpp), Bool.and(P, kdpu(1n+g, r, r2, pre, ns, NS, dp, dpp)))

# the memory equation, not as root: device entries skipped; the source's
# shown kind owned by (eu, eg)
def hktu(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>) -> List<&2, Fs.EKind>:
  match hl:
    case Nil{}:
      []
    case Con{M.Hl{+i, q, l}, +t}:
      Bool.pick(List<&2, Fs.EKind>, is_dev(M.nget(ns, i)), hktu(t, im, ns, NS), F21A.hk1(F17.ilook(im, i), NS) <> hktu(t, im, ns, NS))

def hksu(hl: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32) -> List<&2, Fs.EKind>:
  match hl:
    case Nil{}:
      []
    case Con{M.Hl{+i, +q, l}, +t}:
      Bool.pick(List<&2, Fs.EKind>, is_dev(M.nget(ns, i)), hksu(t, ns, us, gs, eu, eg), M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg) <> hksu(t, ns, us, gs, eu, eg))

def dmxu(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32) -> List<&2, Fs.Meta>:
  match dp, dpp:
    case Con{F13.Ip{s, t}, r}, Con{q, rq}:
      M.m_own(F21A.dkx(M.meta_of(M.nget(ns, s)), q, us, gs), eu, eg) <> dmxu(r, rq, ns, us, gs, eu, eg)
    case Nil{}, ys:
      []
    case Con{x, r}, Nil{}:
      []

# kx again, with the runner's names
def ekx(es: List<&2, Fs.Ent>, +un: String, +gn: String) -> List<&2, Fs.Ent>:
  match es:
    case Nil{}:
      []
    case Con{Fs.Ent{+p, k}, t}:
      Fs.Ent{p, M.kx(k, p, un, gn)} <> ekx(t, un, gn)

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

def uout(es: List<&2, Fs.Ent>, +eu: U32, +eg: U32, +un: String, +gn: String) -> List<&2, Fs.Ent>:
  match es:
    case Nil{}:
      []
    case Con{Fs.Ent{+p, +k}, +t}:
      Bool.pick(List<&2, Fs.Ent>, M.k_keep(k, udrop(t)), Fs.Ent{p, M.kx(M.k_own(k, eu, eg), p, un, gn)} <> uout(t, eu, eg, un, gn), uout(t, eu, eg, un, gn))

def RRU(A: M.Va, T: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String) -> Type:
  Sigma<&1, &1, {F21.xents(M.va_xs(T)) == uout(F21.xents(M.va_xs(A)), eu, eg, un, gn) : List<&2, Fs.Ent>}, e1 =>
    Sigma<&1, &1, {udrop(F21.xents(M.va_xs(A))) == hdevp(F21.va_hl(A), ns) : List<&2, String>}, e2 =>
      {hrelu(F21.va_hl(A), F21.va_hl(T), im, ns) == True{} : Bool}>>

def RRU0(+im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String) -> RRU(M.Va{[], []}, M.Va{[], []}, im, ns, eu, eg, un, gn):
  ({==}, ({==}, {==}))

def RRU_RW(+A1: M.Va, +T1: M.Va, +T2: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String, +e: {T2 == T1 : M.Va}, r: RRU(A1, T1, im, ns, eu, eg, un, gn)) -> RRU(A1, T2, im, ns, eu, eg, un, gn):
  match r:
    case (+e1, r2):
      match r2:
        case (+e2, +h3):
          -L = List<&2, Fs.Ent>
          (Equal.trans(L, F21.xents(M.va_xs(T2)), F21.xents(M.va_xs(T1)), uout(F21.xents(M.va_xs(A1)), eu, eg, un, gn), Equal.cong(M.Va, L, z => F21.xents(M.va_xs(z)), T2, T1, e), e1),
           (e2,
            Equal.trans(Bool, hrelu(F21.va_hl(A1), F21.va_hl(T2), im, ns), hrelu(F21.va_hl(A1), F21.va_hl(T1), im, ns), True{}, Equal.cong(M.Va, Bool, z => hrelu(F21.va_hl(A1), F21.va_hl(z), im, ns), T2, T1, e), h3)))

def RRU_RWS(+A1: M.Va, +A2: M.Va, +T1: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String, +e: {A2 == A1 : M.Va}, r: RRU(A1, T1, im, ns, eu, eg, un, gn)) -> RRU(A2, T1, im, ns, eu, eg, un, gn):
  match r:
    case (+e1, r2):
      match r2:
        case (+e2, +h3):
          -L = List<&2, Fs.Ent>
          -LS = List<&2, String>
          (Equal.trans(L, F21.xents(M.va_xs(T1)), uout(F21.xents(M.va_xs(A1)), eu, eg, un, gn), uout(F21.xents(M.va_xs(A2)), eu, eg, un, gn), e1,
             Equal.cong(M.Va, L, z => uout(F21.xents(M.va_xs(z)), eu, eg, un, gn), A1, A2, Equal.sym(M.Va, A2, A1, e))),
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

def KK_D(a: Fs.Node, +hv: {is_dev(a) == True{} : Bool}, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +D: List<&2, String>) -> {M.k_keep(F21A.xk(M.ekind(a), M.meta_of(a), p, us, gs), D) == False{} : Bool}:
  match a:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({M.k_keep(F21A.xk(M.ekind(Fs.NDir{m, ks}), M.meta_of(Fs.NDir{m, ks}), p, us, gs), D) == False{} : Bool}, hv)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.k_keep(F21A.xk(M.ekind(Fs.NFree{}), M.meta_of(Fs.NFree{}), p, us, gs), D) == False{} : Bool}, hv)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.k_keep(F21A.xk(M.ekind(Fs.NReg{m, d}), M.meta_of(Fs.NReg{m, d}), p, us, gs), D) == False{} : Bool}, hv)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.k_keep(F21A.xk(M.ekind(Fs.NSym{m, t}), M.meta_of(Fs.NSym{m, t}), p, us, gs), D) == False{} : Bool}, hv)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.k_keep(F21A.xk(M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), p, us, gs), D) == False{} : Bool}, hv)

def KD_D(a: Fs.Node, +hv: {is_dev(a) == True{} : Bool}, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +D: List<&2, String>) -> {M.k_drop(F21A.xk(M.ekind(a), M.meta_of(a), p, us, gs), p, D) == p <> D : List<&2, String>}:
  match a:
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({M.k_drop(F21A.xk(M.ekind(Fs.NDir{m, ks}), M.meta_of(Fs.NDir{m, ks}), p, us, gs), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.k_drop(F21A.xk(M.ekind(Fs.NFree{}), M.meta_of(Fs.NFree{}), p, us, gs), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.k_drop(F21A.xk(M.ekind(Fs.NReg{m, d}), M.meta_of(Fs.NReg{m, d}), p, us, gs), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({M.k_drop(F21A.xk(M.ekind(Fs.NSym{m, t}), M.meta_of(Fs.NSym{m, t}), p, us, gs), p, D) == p <> D : List<&2, String>}, hv)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.k_drop(F21A.xk(M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), p, us, gs), p, D) == p <> D : List<&2, String>}, hv)

def KK_N(a: Fs.Node, +hd: {M.is_dir(a) == False{} : Bool}, +hf: {M.is_free(a) == False{} : Bool}, +hv: {is_dev(a) == False{} : Bool}, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +D: List<&2, String>)
    -> {M.k_keep(F21A.xk(M.ekind(a), M.meta_of(a), p, us, gs), D) == True{} : Bool}:
  match a:
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.tf({M.k_keep(F21A.xk(M.ekind(Fs.NDev{m, b, x, y}), M.meta_of(Fs.NDev{m, b, x, y}), p, us, gs), D) == True{} : Bool}, hv)
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({M.k_keep(F21A.xk(M.ekind(Fs.NDir{m, ks}), M.meta_of(Fs.NDir{m, ks}), p, us, gs), D) == True{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({M.k_keep(F21A.xk(M.ekind(Fs.NFree{}), M.meta_of(Fs.NFree{}), p, us, gs), D) == True{} : Bool}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}

def KD_N(a: Fs.Node, +hv: {is_dev(a) == False{} : Bool}, +hd: {M.is_dir(a) == False{} : Bool}, +hf: {M.is_free(a) == False{} : Bool}, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +D: List<&2, String>)
    -> {M.k_drop(F21A.xk(M.ekind(a), M.meta_of(a), p, us, gs), p, D) == D : List<&2, String>}:
  match a:
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.tf({M.k_drop(F21A.xk(M.ekind(Fs.NDev{m, b, x, y}), M.meta_of(Fs.NDev{m, b, x, y}), p, us, gs), p, D) == D : List<&2, String>}, hv)
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({M.k_drop(F21A.xk(M.ekind(Fs.NFree{}), M.meta_of(Fs.NFree{}), p, us, gs), p, D) == D : List<&2, String>}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}

# Owned kinds
# -----------

def ELO(K: Fs.EKind, +eu: U32, +eg: U32) -> {F21A.elnk(M.k_own(K, eu, eg)) == F21A.elnk(K) : Bool}:
  match K:
    case Fs.EReg{m, d}:
      {==}
    case Fs.EDir{m}:
      {==}
    case Fs.ESym{m, t}:
      {==}
    case Fs.EFifo{m}:
      {==}
    case Fs.EDev{m, b, x, y}:
      {==}
    case Fs.ELink{t}:
      {==}

def UOWN(m: Fs.Meta, +eu: U32, +eg: U32) -> {M.m_uid(M.m_own(m, eu, eg)) == eu : U32}:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      {==}

def GOWN(m: Fs.Meta, +eu: U32, +eg: U32) -> {M.m_gid(M.m_own(m, eu, eg)) == eg : U32}:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      {==}

def EKU_OWN(K: Fs.EKind, +eu: U32, +eg: U32, +hK: {F21A.elnk(K) == False{} : Bool}) -> {F21A.ek_uid(M.k_own(K, eu, eg)) == eu : U32}:
  match K:
    case Fs.EReg{+m, d}:
      UOWN(m, eu, eg)
    case Fs.EDir{+m}:
      UOWN(m, eu, eg)
    case Fs.ESym{+m, t}:
      UOWN(m, eu, eg)
    case Fs.EFifo{+m}:
      UOWN(m, eu, eg)
    case Fs.EDev{+m, b, x, y}:
      UOWN(m, eu, eg)
    case Fs.ELink{t}:
      Arr.C1.Bool.clash.tf({F21A.ek_uid(M.k_own(Fs.ELink{t}, eu, eg)) == eu : U32}, hK)

def EKG_OWN(K: Fs.EKind, +eu: U32, +eg: U32, +hK: {F21A.elnk(K) == False{} : Bool}) -> {F21A.ek_gid(M.k_own(K, eu, eg)) == eg : U32}:
  match K:
    case Fs.EReg{+m, d}:
      GOWN(m, eu, eg)
    case Fs.EDir{+m}:
      GOWN(m, eu, eg)
    case Fs.ESym{+m, t}:
      GOWN(m, eu, eg)
    case Fs.EFifo{+m}:
      GOWN(m, eu, eg)
    case Fs.EDev{+m, b, x, y}:
      GOWN(m, eu, eg)
    case Fs.ELink{t}:
      Arr.C1.Bool.clash.tf({F21A.ek_gid(M.k_own(Fs.ELink{t}, eu, eg)) == eg : U32}, hK)

# a target node holding an owned shown kind shows it again with the runner's names
def OWN_ENT(+b: Fs.Node, +K: Fs.EKind, +q: String, +eu: U32, +eg: U32, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +uT: List<&2, Fs.Acct>, +gT: List<&2, Fs.Acct>,
    +hfb: {M.is_free(b) == False{} : Bool}, +hK: {F21A.elnk(K) == False{} : Bool}, +ek: {M.ekind(b) == M.k_own(K, eu, eg) : Fs.EKind},
    +hU: {uT == us : List<&2, Fs.Acct>}, +hG: {gT == gs : List<&2, Fs.Acct>})
    -> {F21A.xk(M.ekind(b), M.meta_of(b), q, uT, gT) == M.kx(M.k_own(K, eu, eg), q, M.acct_name(us, eu), M.acct_name(gs, eg)) : Fs.EKind}:
  +KO = M.k_own(K, eu, eg)
  +ub = M.m_uid(M.meta_of(b))
  +gb = M.m_gid(M.meta_of(b))
  +un = M.acct_name(us, eu)
  +gn = M.acct_name(gs, eg)
  +eub = Equal.trans(U32, ub, F21A.ek_uid(M.ekind(b)), eu, Equal.sym(U32, F21A.ek_uid(M.ekind(b)), ub, F21A.EKU(b, hfb)),
    Equal.trans(U32, F21A.ek_uid(M.ekind(b)), F21A.ek_uid(KO), eu, Equal.cong(Fs.EKind, U32, z => F21A.ek_uid(z), M.ekind(b), KO, ek), EKU_OWN(K, eu, eg, hK)))
  +egb = Equal.trans(U32, gb, F21A.ek_gid(M.ekind(b)), eg, Equal.sym(U32, F21A.ek_gid(M.ekind(b)), gb, F21A.EKG(b, hfb)),
    Equal.trans(U32, F21A.ek_gid(M.ekind(b)), F21A.ek_gid(KO), eg, Equal.cong(Fs.EKind, U32, z => F21A.ek_gid(z), M.ekind(b), KO, ek), EKG_OWN(K, eu, eg, hK)))
  Equal.trans(Fs.EKind, M.kx(M.ekind(b), q, M.acct_name(uT, ub), M.acct_name(gT, gb)), M.kx(M.ekind(b), q, un, gn), M.kx(KO, q, un, gn),
    F21A.KXC(M.ekind(b), q, M.acct_name(uT, ub), un, M.acct_name(gT, gb), gn, F21A.ANE(uT, us, ub, eu, hU, eub), F21A.ANE(gT, gs, gb, eg, hG, egb)),
    Equal.cong(Fs.EKind, Fs.EKind, z => M.kx(z, q, un, gn), M.ekind(b), KO, ek))

def DIRU_ENT(+m: Fs.Meta, +mb: Fs.Meta, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +uT: List<&2, Fs.Acct>, +gT: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +hm: {mb == M.m_own(F21A.dkx(m, p, us, gs), eu, eg) : Fs.Meta}, +hU: {uT == us : List<&2, Fs.Acct>}, +hG: {gT == gs : List<&2, Fs.Acct>})
    -> {F21A.xk(Fs.EDir{mb}, mb, p, uT, gT) == M.kx(M.k_own(F21A.xk(Fs.EDir{m}, m, p, us, gs), eu, eg), p, M.acct_name(us, eu), M.acct_name(gs, eg)) : Fs.EKind}:
  +D = M.m_own(F21A.dkx(m, p, us, gs), eu, eg)
  +un = M.acct_name(us, eu)
  +gn = M.acct_name(gs, eg)
  +eub = Equal.trans(U32, M.m_uid(mb), M.m_uid(D), eu, Equal.cong(Fs.Meta, U32, z => M.m_uid(z), mb, D, hm), UOWN(F21A.dkx(m, p, us, gs), eu, eg))
  +egb = Equal.trans(U32, M.m_gid(mb), M.m_gid(D), eg, Equal.cong(Fs.Meta, U32, z => M.m_gid(z), mb, D, hm), GOWN(F21A.dkx(m, p, us, gs), eu, eg))
  Equal.trans(Fs.EKind, M.kx(Fs.EDir{mb}, p, M.acct_name(uT, M.m_uid(mb)), M.acct_name(gT, M.m_gid(mb))), M.kx(Fs.EDir{mb}, p, un, gn), M.kx(Fs.EDir{D}, p, un, gn),
    F21A.KXC(Fs.EDir{mb}, p, M.acct_name(uT, M.m_uid(mb)), un, M.acct_name(gT, M.m_gid(mb)), gn, F21A.ANE(uT, us, M.m_uid(mb), eu, hU, eub), F21A.ANE(gT, gs, M.m_gid(mb), eg, hG, egb)),
    Equal.cong(Fs.Meta, Fs.EKind, z => M.kx(Fs.EDir{z}, p, un, gn), mb, D, hm))

# Directory pairs, not as root
# ----------------------------

def PXU.c(c: Bool, +s: Nat, +t: Nat, +q: String, +r: List<&2, F13.Ip>, +rq: List<&2, String>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>,
    +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +i: Nat, +j: Nat, +p: String,
    +hc: {Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)) == c : Bool},
    +eh: {M.meta_of(M.nget(NS, t)) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, s)), q, us, gs), eu, eg) : Fs.Meta},
    +hp: {Bool.or(c, F21A.ppm(r, rq, i, j, p)) == True{} : Bool},
    ih: @+h2: {F21A.ppm(r, rq, i, j, p) == True{} : Bool} -> {M.meta_of(M.nget(NS, j)) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg) : Fs.Meta})
    -> {M.meta_of(M.nget(NS, j)) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg) : Fs.Meta}:
  match c:
    case True{}:
      +h1 = F1.andl(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc)
      +esi = F11.NEQ_S(s, i, F1.andl(Nat.is_eq(s, i), Nat.is_eq(t, j), h1))
      +etj = F11.NEQ_S(t, j, F1.andr(Nat.is_eq(s, i), Nat.is_eq(t, j), h1))
      +eqp = F1.seqs(q, p, F1.andr(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc))
      Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, j)), M.meta_of(M.nget(NS, t)), M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg),
        Equal.cong(Nat, Fs.Meta, z => M.meta_of(M.nget(NS, z)), j, t, Equal.sym(Nat, t, j, etj)),
        Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, t)), M.m_own(F21A.dkx(M.meta_of(M.nget(ns, s)), q, us, gs), eu, eg), M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg), eh,
          Equal.trans(Fs.Meta, M.m_own(F21A.dkx(M.meta_of(M.nget(ns, s)), q, us, gs), eu, eg), M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg), M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg),
            Equal.cong(Nat, Fs.Meta, z => M.m_own(F21A.dkx(M.meta_of(M.nget(ns, z)), q, us, gs), eu, eg), s, i, esi),
            Equal.cong(String, Fs.Meta, z => M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), z, us, gs), eu, eg), q, p, eqp))))
    case False{}:
      ih(hp)

# PPMU_EQ: a directory pair's target metadata is its source's as shown at the pair's path, owned by (eu, eg)
def PPMU_EQ(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +i: Nat, +j: Nat, +p: String,
    +he: {F20.dmk(dp, NS) == dmxu(dp, dpp, ns, us, gs, eu, eg) : List<&2, Fs.Meta>}, +hp: {F21A.ppm(dp, dpp, i, j, p) == True{} : Bool})
    -> {M.meta_of(M.nget(NS, j)) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg) : Fs.Meta}:
  match dp, dpp:
    case Con{F13.Ip{+s, +t}, +r}, Con{+q, +rq}:
      -L = List<&2, Fs.Meta>
      +eh = Equal.cong(L, Fs.Meta, z => F20.mhd(z), F20.dmk(Con{F13.Ip{s, t}, r}, NS), dmxu(Con{F13.Ip{s, t}, r}, Con{q, rq}, ns, us, gs, eu, eg), he)
      +et = Equal.cong(L, L, z => F20.mtl(z), F20.dmk(Con{F13.Ip{s, t}, r}, NS), dmxu(Con{F13.Ip{s, t}, r}, Con{q, rq}, ns, us, gs, eu, eg), he)
      PXU.c(Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)), s, t, q, r, rq, NS, ns, us, gs, eu, eg, i, j, p, {==}, eh, hp,
        +h2 => PPMU_EQ(r, rq, NS, ns, us, gs, eu, eg, i, j, p, et, h2))
    case Nil{}, ys:
      Arr.C1.Bool.clash.ft({M.meta_of(M.nget(NS, j)) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg) : Fs.Meta}, hp)
    case Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({M.meta_of(M.nget(NS, j)) == M.m_own(F21A.dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg) : Fs.Meta}, hp)

# The memory equation, not as root
# --------------------------------

def HKU.t(c: Bool, +X1: List<&2, Fs.EKind>, +X2: List<&2, Fs.EKind>, +H1: Fs.EKind, +H2: Fs.EKind,
    +h: {Bool.pick(List<&2, Fs.EKind>, c, X1, H1 <> X1) == Bool.pick(List<&2, Fs.EKind>, c, X2, H2 <> X2) : List<&2, Fs.EKind>}) -> {X1 == X2 : List<&2, Fs.EKind>}:
  match c:
    case True{}:
      h
    case False{}:
      Equal.cong(List<&2, Fs.EKind>, List<&2, Fs.EKind>, z => F20.etl(z), H1 <> X1, H2 <> X2, h)

def HD1(c: Bool, +X1: List<&2, Fs.EKind>, +X2: List<&2, Fs.EKind>, +H1: Fs.EKind, +H2: Fs.EKind, +hc: {c == False{} : Bool},
    +h: {Bool.pick(List<&2, Fs.EKind>, c, X1, H1 <> X1) == Bool.pick(List<&2, Fs.EKind>, c, X2, H2 <> X2) : List<&2, Fs.EKind>}) -> {H1 == H2 : Fs.EKind}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf({H1 == H2 : Fs.EKind}, hc)
    case False{}:
      Equal.cong(List<&2, Fs.EKind>, Fs.EKind, z => F20.ehd(z), H1 <> X1, H2 <> X2, h)

def HKUS(mo: Maybe<&2, String>, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +h: {hktu(F21.va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hl)), im, ns, NS) == hksu(F21.va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hl)), ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {hktu(hl, im, ns, NS) == hksu(hl, ns, us, gs, eu, eg) : List<&2, Fs.EKind>}:
  match mo:
    case None{}:
      HKU.t(is_dev(M.nget(ns, i)), hktu(hl, im, ns, NS), hksu(hl, ns, us, gs, eu, eg), F21A.hk1(F17.ilook(im, i), NS),
        M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg), h)
    case Some{q}:
      h

def HKU_EMIT(n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +h: {hktu(F21.va_hl(M.vemit(False{}, n, i, p, w, acc)), im, ns, NS) == hksu(F21.va_hl(M.vemit(False{}, n, i, p, w, acc)), ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {hktu(F21.va_hl(acc), im, ns, NS) == hksu(F21.va_hl(acc), ns, us, gs, eu, eg) : List<&2, Fs.EKind>}:
  match n, acc:
    case Fs.NDir{m, ks}, M.Va{xs, hl}:
      h
    case Fs.NFree{}, a:
      h
    case Fs.NReg{+m, +d}, M.Va{+xs, +hl}:
      HKUS(M.hfind(hl, i), M.ekind(Fs.NReg{m, d}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, eu, eg, h)
    case Fs.NSym{+m, +t}, M.Va{+xs, +hl}:
      HKUS(M.hfind(hl, i), M.ekind(Fs.NSym{m, t}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, eu, eg, h)
    case Fs.NFifo{+m}, M.Va{+xs, +hl}:
      HKUS(M.hfind(hl, i), M.ekind(Fs.NFifo{m}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, eu, eg, h)
    case Fs.NDev{+m, +b, +x, +y}, M.Va{+xs, +hl}:
      HKUS(M.hfind(hl, i), M.ekind(Fs.NDev{m, b, x, y}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, eu, eg, h)

def HKU_VW(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +acc: M.Va,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +h: {hktu(F21.va_hl(M.vw(f, ks, False{}, w, pre, acc)), im, ns, NS) == hksu(F21.va_hl(M.vw(f, ks, False{}, w, pre, acc)), ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {hktu(F21.va_hl(acc), im, ns, NS) == hksu(F21.va_hl(acc), ns, us, gs, eu, eg) : List<&2, Fs.EKind>}:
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
      HKU_EMIT(nn, i, p, w, acc, im, NS, ns, us, gs, eu, eg, HKU_VW(g, M.subkids(nn), w, String.append(p, "/"), E, im, NS, ns, us, gs, eu, eg, HKU_VW(1n+g, r, w, pre, X, im, NS, ns, us, gs, eu, eg, h)))

def HKFU.c(c: Bool, d: Bool, +i0: Nat, +q0: String, +t: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>,
    +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +i: Nat, +q: String,
    +hv: {is_dev(M.nget(ns, i)) == False{} : Bool}, +hc: {Nat.is_eq(i0, i) == c : Bool}, +hd: {is_dev(M.nget(ns, i0)) == d : Bool},
    +hf: {Bool.pick(Maybe<&2, String>, c, Some{q0}, M.hfind(t, i)) == Some{q} : Maybe<&2, String>},
    +h: {Bool.pick(List<&2, Fs.EKind>, d, hktu(t, im, ns, NS), F21A.hk1(F17.ilook(im, i0), NS) <> hktu(t, im, ns, NS)) == Bool.pick(List<&2, Fs.EKind>, d, hksu(t, ns, us, gs, eu, eg), M.k_own(F21A.xk(M.ekind(M.nget(ns, i0)), M.meta_of(M.nget(ns, i0)), q0, us, gs), eu, eg) <> hksu(t, ns, us, gs, eu, eg)) : List<&2, Fs.EKind>},
    ih: @+h2: {M.hfind(t, i) == Some{q} : Maybe<&2, String>} -> @+h3: {hktu(t, im, ns, NS) == hksu(t, ns, us, gs, eu, eg) : List<&2, Fs.EKind>}
      -> {F21A.hk1(F17.ilook(im, i), NS) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg) : Fs.EKind})
    -> {F21A.hk1(F17.ilook(im, i), NS) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg) : Fs.EKind}:
  match c, d:
    case True{}, True{}:
      +esi = F11.NEQ_S(i0, i, hc)
      +hdi = Equal.trans(Bool, is_dev(M.nget(ns, i)), is_dev(M.nget(ns, i0)), True{}, Equal.cong(Nat, Bool, z => is_dev(M.nget(ns, z)), i, i0, Equal.sym(Nat, i0, i, esi)), hd)
      Arr.C1.Bool.clash.tf({F21A.hk1(F17.ilook(im, i), NS) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg) : Fs.EKind},
        Equal.trans(Bool, True{}, is_dev(M.nget(ns, i)), False{}, Equal.sym(Bool, is_dev(M.nget(ns, i)), True{}, hdi), hv))
    case True{}, False{}:
      -EK = Fs.EKind
      +esi = F11.NEQ_S(i0, i, hc)
      +eq = F21A.SOME_INJS(q0, q, hf)
      +K0 = M.k_own(F21A.xk(M.ekind(M.nget(ns, i0)), M.meta_of(M.nget(ns, i0)), q0, us, gs), eu, eg)
      +K1 = M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q0, us, gs), eu, eg)
      +K2 = M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg)
      +eh = Equal.cong(List<&2, Fs.EKind>, EK, z => F20.ehd(z), F21A.hk1(F17.ilook(im, i0), NS) <> hktu(t, im, ns, NS), K0 <> hksu(t, ns, us, gs, eu, eg), h)
      Equal.trans(EK, F21A.hk1(F17.ilook(im, i), NS), F21A.hk1(F17.ilook(im, i0), NS), K2,
        Equal.cong(Nat, EK, z => F21A.hk1(F17.ilook(im, z), NS), i, i0, Equal.sym(Nat, i0, i, esi)),
        Equal.trans(EK, F21A.hk1(F17.ilook(im, i0), NS), K0, K2, eh,
          Equal.trans(EK, K0, K1, K2,
            Equal.cong(Nat, EK, z => M.k_own(F21A.xk(M.ekind(M.nget(ns, z)), M.meta_of(M.nget(ns, z)), q0, us, gs), eu, eg), i0, i, esi),
            Equal.cong(String, EK, z => M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), z, us, gs), eu, eg), q0, q, eq))))
    case False{}, True{}:
      ih(hf, h)
    case False{}, False{}:
      ih(hf, Equal.cong(List<&2, Fs.EKind>, List<&2, Fs.EKind>, z => F20.etl(z), F21A.hk1(F17.ilook(im, i0), NS) <> hktu(t, im, ns, NS), M.k_own(F21A.xk(M.ekind(M.nget(ns, i0)), M.meta_of(M.nget(ns, i0)), q0, us, gs), eu, eg) <> hksu(t, ns, us, gs, eu, eg), h))

def HKFU(hs: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +i: Nat, +q: String, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool}, +hf: {M.hfind(hs, i) == Some{q} : Maybe<&2, String>},
    +h: {hktu(hs, im, ns, NS) == hksu(hs, ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {F21A.hk1(F17.ilook(im, i), NS) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg) : Fs.EKind}:
  match hs:
    case Nil{}:
      F21A.MCLS({F21A.hk1(F17.ilook(im, i), NS) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eu, eg) : Fs.EKind}, q, hf)
    case Con{M.Hl{+i0, +q0, +l0}, +t}:
      HKFU.c(Nat.is_eq(i0, i), is_dev(M.nget(ns, i0)), i0, q0, t, im, NS, ns, us, gs, eu, eg, i, q, hv, {==}, {==}, hf, h,
        +h2 => +h3 => HKFU(t, im, NS, ns, us, gs, eu, eg, i, q, hv, h2, h3))

# FKU: at a non-device non-directory's visit: its image's kind is the source's as shown at its first path, owned by (eu, eg)
def FKU(mo: Maybe<&2, String>, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32,
    +hv: {is_dev(M.nget(ns, i)) == False{} : Bool}, +hf: {M.hfind(hs, i) == mo : Maybe<&2, String>},
    +h: {hktu(F21.va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hs)), im, ns, NS) == hksu(F21.va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hs)), ns, us, gs, eu, eg) : List<&2, Fs.EKind>})
    -> {F21A.hk1(F17.ilook(im, i), NS) == M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), F21A.fp(mo, p), us, gs), eu, eg) : Fs.EKind}:
  match mo:
    case None{}:
      HD1(is_dev(M.nget(ns, i)), hktu(hs, im, ns, NS), hksu(hs, ns, us, gs, eu, eg), F21A.hk1(F17.ilook(im, i), NS),
        M.k_own(F21A.xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), p, us, gs), eu, eg), hv, h)
    case Some{+q}:
      HKFU(hs, im, NS, ns, us, gs, eu, eg, i, q, hv, hf, h)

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

def VSEENU(mo: Maybe<&2, String>, +k: Fs.EKind, +ma: Fs.Meta, +kb: Fs.EKind, +mb: Fs.Meta, +i: Nat, +j: Nat, +p: String, +nl: Nat, +nl2: Nat,
    +xs: List<&2, Fs.Xe>, +xt: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +ht: List<&2, M.Hl>, +w: Fs.World, +W: Fs.World, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>,
    +eu: U32, +eg: U32, +un: String, +gn: String,
    +hq: {M.hfind(hs, i) == mo : Maybe<&2, String>}, +hd: {hdist(hs) == True{} : Bool},
    +hm: {F13.meq(F17.ilook(im, i), j) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == False{} : Bool},
    +hkk: {M.k_keep(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), udrop(F21.xents(xs))) == True{} : Bool},
    +hkd: {M.k_drop(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), p, udrop(F21.xents(xs))) == udrop(F21.xents(xs)) : List<&2, String>},
    +het: {F21A.xk(kb, mb, F21A.fp(mo, p), Fs.users(W), Fs.groups(W)) == M.kx(M.k_own(F21A.xk(k, ma, F21A.fp(mo, p), Fs.users(w), Fs.groups(w)), eu, eg), F21A.fp(mo, p), un, gn) : Fs.EKind},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg, un, gn) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.v_seen(mo, False{}, w, k, ma, i, p, nl, xs, hs), M.v_seen(mo, False{}, W, kb, mb, j, p, nl2, xt, ht), im, ns, eu, eg, un, gn):
  match mo:
    case None{}:
      -L = List<&2, Fs.Ent>
      -LS = List<&2, String>
      +E = F21.xents(xs)
      +D = udrop(E)
      +KS = F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w))
      +KT = F21A.xk(kb, mb, p, Fs.users(W), Fs.groups(W))
      +KE = M.kx(M.k_own(KS, eu, eg), p, un, gn)
      +HS = hdevp(hs, ns)
      +U = uout(E, eu, eg, un, gn)
      +ht2 = {Con{M.Hl{j, p, Nat.sub(nl2, 1n)}, ht} : List<&2, M.Hl>}
      +Z = Bool.and(Bool.and(String.eq(p, p), F13.meq(F17.ilook(im, i), j)), hrelu(hs, ht, im, ns))
      (Equal.trans(L, Fs.Ent{p, KT} <> F21.xents(xt), Fs.Ent{p, KE} <> F21.xents(xt), Bool.pick(L, M.k_keep(KS, D), Fs.Ent{p, KE} <> U, U),
         Equal.cong(Fs.EKind, L, z => Fs.Ent{p, z} <> F21.xents(xt), KT, KE, het),
         Equal.trans(L, Fs.Ent{p, KE} <> F21.xents(xt), Fs.Ent{p, KE} <> U, Bool.pick(L, M.k_keep(KS, D), Fs.Ent{p, KE} <> U, U),
           Equal.cong(L, L, z => Fs.Ent{p, KE} <> z, F21.xents(xt), U, e1),
           Equal.cong(Bool, L, c => Bool.pick(L, c, Fs.Ent{p, KE} <> U, U), True{}, M.k_keep(KS, D), Equal.sym(Bool, M.k_keep(KS, D), True{}, hkk)))),
       (Equal.trans(LS, M.k_drop(KS, p, D), D, Bool.pick(LS, is_dev(M.nget(ns, i)), p <> HS, HS), hkd,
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
      +U = uout(E, eu, eg, un, gn)
      +hsm = Equal.trans(Bool, M.smem(D, q), M.smem(hdevp(hs, ns), q), False{}, Equal.cong(LS, Bool, z => M.smem(z, q), D, hdevp(hs, ns), e2),
        Equal.trans(Bool, M.smem(hdevp(hs, ns), q), is_dev(M.nget(ns, i)), False{}, HF_DP(hs, ns, i, q, hq, hd), hv))
      (Equal.trans(L, K <> F21.xents(xt), K <> U, Bool.pick(L, Bool.not(M.smem(D, q)), K <> U, U),
         Equal.cong(L, L, z => K <> z, F21.xents(xt), U, e1),
         Equal.cong(Bool, L, c => Bool.pick(L, Bool.not(c), K <> U, U), False{}, M.smem(D, q), Equal.sym(Bool, M.smem(D, q), False{}, hsm))),
       (e2, h3))

# a source device: the target does not move
def VSEEND(mo: Maybe<&2, String>, +k: Fs.EKind, +ma: Fs.Meta, +i: Nat, +p: String, +nl: Nat,
    +xs: List<&2, Fs.Xe>, +xt: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +ht: List<&2, M.Hl>, +w: Fs.World, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hq: {M.hfind(hs, i) == mo : Maybe<&2, String>}, +hd: {hdist(hs) == True{} : Bool}, +hv: {is_dev(M.nget(ns, i)) == True{} : Bool},
    +hkk: {M.k_keep(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), udrop(F21.xents(xs))) == False{} : Bool}, +hkd: {M.k_drop(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), p, udrop(F21.xents(xs))) == p <> udrop(F21.xents(xs)) : List<&2, String>},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg, un, gn) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.v_seen(mo, False{}, w, k, ma, i, p, nl, xs, hs), M.Va{xt, ht}, im, ns, eu, eg, un, gn):
  match mo:
    case None{}:
      -L = List<&2, Fs.Ent>
      -LS = List<&2, String>
      +E = F21.xents(xs)
      +D = udrop(E)
      +KS = F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w))
      +K = {Fs.Ent{p, M.kx(M.k_own(KS, eu, eg), p, un, gn)} : Fs.Ent}
      +HS = hdevp(hs, ns)
      (Equal.trans(L, F21.xents(xt), uout(E, eu, eg, un, gn), Bool.pick(L, M.k_keep(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), D), K <> uout(E, eu, eg, un, gn), uout(E, eu, eg, un, gn)), e1,
         Equal.cong(Bool, L, c => Bool.pick(L, c, K <> uout(E, eu, eg, un, gn), uout(E, eu, eg, un, gn)), False{}, M.k_keep(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), D), Equal.sym(Bool, M.k_keep(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), D), False{}, hkk))),
       (Equal.trans(LS, M.k_drop(F21A.xk(k, ma, p, Fs.users(w), Fs.groups(w)), p, D), p <> D, Bool.pick(LS, is_dev(M.nget(ns, i)), p <> HS, HS), hkd,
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
      (Equal.trans(L, F21.xents(xt), uout(E, eu, eg, un, gn), Bool.pick(L, Bool.not(M.smem(D, q)), K <> uout(E, eu, eg, un, gn), uout(E, eu, eg, un, gn)), e1,
         Equal.cong(Bool, L, c => Bool.pick(L, Bool.not(c), K <> uout(E, eu, eg, un, gn), uout(E, eu, eg, un, gn)), True{}, M.smem(D, q), Equal.sym(Bool, M.smem(D, q), True{}, hsm))),
       (e2, h3))

# a non-directory, non-device pair: the source's step, the target's step and its (empty) kids
def VNDU(+g: Nat, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hda: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfa: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hv: {is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +H: {hktu(F21.va_hl(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As),
           M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im, Fs.nodes(w), eu, eg, un, gn):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, +h3):
              -MS = Maybe<&2, String>
              +ns = Fs.nodes(w)
              +NS = Fs.nodes(W)
              +us = Fs.users(w)
              +gs = Fs.groups(w)
              +a = M.nget(ns, i)
              +b = M.nget(NS, j)
              +mo = M.hfind(hs, i)
              +q1 = F21A.fp(mo, p)
              +nl = M.nlink(ns, i)
              +nl2 = M.nlink(NS, j)
              +D = udrop(F21.xents(xs))
              +KA = F21A.xk(M.ekind(a), M.meta_of(a), q1, us, gs)
              +KO = M.k_own(KA, eu, eg)
              +fk = FKU(mo, M.ekind(a), M.meta_of(a), i, p, nl, w, xs, hs, im, NS, ns, us, gs, eu, eg, hv, {==}, H)
              +ek0 = Equal.trans(Fs.EKind, M.ekind(F17.nd(b)), F21A.hk1(F17.ilook(im, i), NS), KO,
                Equal.cong(Maybe<&2, Nat>, Fs.EKind, z => F21A.hk1(z, NS), Some{j}, F17.ilook(im, i), Equal.sym(Maybe<&2, Nat>, F17.ilook(im, i), Some{j}, hm)), fk)
              +hKA = F21A.LNK_X(a, q1, us, gs, hda, hfa)
              +hKO = Equal.trans(Bool, F21A.elnk(KO), F21A.elnk(KA), False{}, ELO(KA, eu, eg), hKA)
              +hdb = F21A.NDK_D(b, KO, hKO, ek0)
              +hfb = F21A.NDK_F(b, KO, hKO, ek0)
              +ekb = F21A.NDK_E(b, KO, hKO, ek0)
              +het = Equal.trans(Fs.EKind, F21A.xk(M.ekind(b), M.meta_of(b), q1, Fs.users(W), Fs.groups(W)), M.kx(KO, q1, M.acct_name(us, eu), M.acct_name(gs, eg)), M.kx(KO, q1, un, gn),
                OWN_ENT(b, KA, q1, eu, eg, us, gs, Fs.users(W), Fs.groups(W), hfb, hKA, ekb, hU, hG),
                F21A.KXC(KO, q1, M.acct_name(us, eu), un, M.acct_name(gs, eg), gn, hun, hgn))
              +ef = HFU_REL(hs, ht, im, ns, i, j, h3, hm, hT, hv)
              +hmq = Equal.trans(Bool, F13.meq(F17.ilook(im, i), j), F13.meq(Some{j}, j), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im, i), Some{j}, hm), F11.NEQ_R(j))
              +S = M.v_seen(mo, False{}, w, M.ekind(a), M.meta_of(a), i, p, nl, xs, hs)
              +T1 = M.v_seen(mo, False{}, W, M.ekind(b), M.meta_of(b), j, p, nl2, xt, ht)
              +E = M.vemit(False{}, b, j, p, W, M.Va{xt, ht})
              +eE = Equal.trans(M.Va, E, M.v_nd(False{}, W, M.ekind(b), M.meta_of(b), j, p, M.Va{xt, ht}), T1,
                F20.VEMIT_ND(False{}, b, j, p, W, M.Va{xt, ht}, hdb, hfb),
                Equal.cong(MS, M.Va, z => M.v_seen(z, False{}, W, M.ekind(b), M.meta_of(b), j, p, nl2, xt, ht), M.hfind(ht, j), mo, ef))
              r1 = VSEENU(mo, M.ekind(a), M.meta_of(a), M.ekind(b), M.meta_of(b), i, j, p, nl, nl2, xs, xt, hs, ht, w, W, im, ns, eu, eg, un, gn, {==}, hH, hmq, hv,
                KK_N(a, hda, hfa, hv, p, us, gs, D), KD_N(a, hv, hda, hfa, p, us, gs, D), het, e1, e2, h3)
              RRU_RW(S, E, M.vw(g, M.subkids(b), False{}, W, String.append(p, "/"), E), im, ns, eu, eg, un, gn, F21.VW0(g, M.subkids(b), False{}, W, String.append(p, "/"), E, F20.KO_ND(b, hdb)),
                RRU_RW(S, T1, E, im, ns, eu, eg, un, gn, eE, r1))

def VNDD(+i: Nat, +p: String, +w: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hv: {is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool}, r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As), At, im, Fs.nodes(w), eu, eg, un, gn):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, +h3):
              +ns = Fs.nodes(w)
              +a = M.nget(ns, i)
              +D = udrop(F21.xents(xs))
              VSEEND(M.hfind(hs, i), M.ekind(a), M.meta_of(a), i, p, M.nlink(ns, i), xs, xt, hs, ht, w, im, ns, eu, eg, un, gn, {==}, hH, hv,
                KK_D(a, hv, p, Fs.users(w), Fs.groups(w), D), KD_D(a, hv, p, Fs.users(w), Fs.groups(w), D), e1, e2, h3)

# a non-directory, non-device pair
def EMITU_N(+g: Nat, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, +As: M.Va, +At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hda: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfa: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hv: {is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +hE: {hktu(F21.va_hl(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As),
           M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im, Fs.nodes(w), eu, eg, un, gn):
  -L = List<&2, Fs.EKind>
  +ns = Fs.nodes(w)
  +NS = Fs.nodes(W)
  +us = Fs.users(w)
  +gs = Fs.groups(w)
  +a = M.nget(ns, i)
  +V = M.vemit(False{}, a, i, p, w, As)
  +S1 = M.v_nd(False{}, w, M.ekind(a), M.meta_of(a), i, p, As)
  +ea = F20.VEMIT_ND(False{}, a, i, p, w, As, hda, hfa)
  +H = Equal.trans(L, hktu(F21.va_hl(S1), im, ns, NS), hktu(F21.va_hl(V), im, ns, NS), hksu(F21.va_hl(S1), ns, us, gs, eu, eg),
    Equal.cong(M.Va, L, z => hktu(F21.va_hl(z), im, ns, NS), S1, V, Equal.sym(M.Va, V, S1, ea)),
    Equal.trans(L, hktu(F21.va_hl(V), im, ns, NS), hksu(F21.va_hl(V), ns, us, gs, eu, eg), hksu(F21.va_hl(S1), ns, us, gs, eu, eg), hE,
      Equal.cong(M.Va, L, z => hksu(F21.va_hl(z), ns, us, gs, eu, eg), V, S1, ea)))
  r1 = VNDU(g, i, j, p, w, W, As, At, im, eu, eg, un, gn, hda, hfa, hv, hm, hT, hH, hU, hG, hun, hgn, H, r)
  RRU_RWS(S1, V, M.vw(g, M.subkids(M.nget(NS, j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(NS, j), j, p, W, At)), im, ns, eu, eg, un, gn, ea, r1)

# a directory pair
def EDU.b(+m: Fs.Meta, ks: List<&2, Fs.Kid>, b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.m_own(F21A.dkx(m, p, Fs.users(w), Fs.groups(w)), eu, eg) : Fs.Meta},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg, un, gn) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn):
  match b:
    case Fs.NDir{+m2, kt}:
      -L = List<&2, Fs.Ent>
      +us = Fs.users(w)
      +gs = Fs.groups(w)
      +KS = F21A.xk(Fs.EDir{m}, m, p, us, gs)
      +KT = F21A.xk(Fs.EDir{m2}, m2, p, Fs.users(W), Fs.groups(W))
      +KE = M.kx(M.k_own(KS, eu, eg), p, un, gn)
      +e1d = Equal.trans(Fs.EKind, KT, M.kx(M.k_own(KS, eu, eg), p, M.acct_name(us, eu), M.acct_name(gs, eg)), KE,
        DIRU_ENT(m, m2, p, us, gs, Fs.users(W), Fs.groups(W), eu, eg, hm, hU, hG),
        F21A.KXC(M.k_own(KS, eu, eg), p, M.acct_name(us, eu), un, M.acct_name(gs, eg), gn, hun, hgn))
      (Equal.trans(L, Fs.Ent{p, KT} <> F21.xents(xt), Fs.Ent{p, KE} <> F21.xents(xt), Fs.Ent{p, KE} <> uout(F21.xents(xs), eu, eg, un, gn),
         Equal.cong(Fs.EKind, L, z => Fs.Ent{p, z} <> F21.xents(xt), KT, KE, e1d),
         Equal.cong(L, L, z => Fs.Ent{p, KE} <> z, F21.xents(xt), uout(F21.xents(xs), eu, eg, un, gn), e1)),
       (e2, h3))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NFree{}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hdb)
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NReg{x, d}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hdb)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NSym{x, t}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hdb)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NFifo{x}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hdb)
    case Fs.NDev{x, y, z, u}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NDev{x, y, z, u}, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hdb)

def EDU.a(a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.m_own(F21A.dkx(M.meta_of(a), p, Fs.users(w), Fs.groups(w)), eu, eg) : Fs.Meta},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +e1: {F21.xents(xt) == uout(F21.xents(xs), eu, eg, un, gn) : List<&2, Fs.Ent>}, +e2: {udrop(F21.xents(xs)) == hdevp(hs, ns) : List<&2, String>},
    +h3: {hrelu(hs, ht, im, ns) == True{} : Bool})
    -> RRU(M.vemit(False{}, a, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn):
  match a:
    case Fs.NDir{+m, +ks}:
      EDU.b(m, ks, b, i, j, p, w, W, xs, hs, xt, ht, im, ns, eu, eg, un, gn, hdb, hm, hU, hG, hun, hgn, e1, e2, h3)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NFree{}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hda)
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NReg{x, d}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hda)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NSym{x, t}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hda)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NFifo{x}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hda)
    case Fs.NDev{x, y, z, u}:
      Arr.C1.Bool.clash.ft(RRU(M.vemit(False{}, Fs.NDev{x, y, z, u}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im, ns, eu, eg, un, gn), hda)

def EMITU_D(+a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.m_own(F21A.dkx(M.meta_of(a), p, Fs.users(w), Fs.groups(w)), eu, eg) : Fs.Meta},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    r: RRU(As, At, im, ns, eu, eg, un, gn))
    -> RRU(M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im, ns, eu, eg, un, gn):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e1, r2):
          match r2:
            case (+e2, +h3):
              EDU.a(a, b, i, j, p, w, W, xs, hs, xt, ht, im, ns, eu, eg, un, gn, hda, hdb, hm, hU, hG, hun, hgn, e1, e2, h3)

# a source device and its (empty) subtree: only the source moves
def DEVSTEP(+g: Nat, +i: Nat, +p: String, +w: Fs.World, +As: M.Va, +At: M.Va, +im: List<&2, F13.Ip>, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hv: {is_dev(M.nget(Fs.nodes(w), i)) == True{} : Bool}, +hH: {hdist(F21.va_hl(As)) == True{} : Bool}, r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)), At, im, Fs.nodes(w), eu, eg, un, gn):
  +a = M.nget(Fs.nodes(w), i)
  +hda = DEV_ND(a, hv)
  +hfa = DEV_NF(a, hv)
  +E = M.vemit(False{}, a, i, p, w, As)
  +V = M.v_nd(False{}, w, M.ekind(a), M.meta_of(a), i, p, As)
  +e = Equal.trans(M.Va, M.vw(g, M.subkids(a), False{}, w, String.append(p, "/"), E), E, V,
    F21.VW0(g, M.subkids(a), False{}, w, String.append(p, "/"), E, F20.KO_ND(a, hda)), F20.VEMIT_ND(False{}, a, i, p, w, As, hda, hfa))
  RRU_RWS(V, M.vw(g, M.subkids(a), False{}, w, String.append(p, "/"), E), At, im, Fs.nodes(w), eu, eg, un, gn, e, VNDD(i, p, w, As, At, im, eu, eg, un, gn, hv, hH, r))

# The lockstep walk, not as root
# ------------------------------

def LSU.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +w: Fs.World, +W: Fs.World, +p: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmxu(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.Meta>}, +hT: {F19.tdist(im) == True{} : Bool}, +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>}, +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +hb: {M.is_dir(M.nget(Fs.nodes(w), i)) == b : Bool},
    +hv: {is_dev(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(F18.kd0(j, Fs.nodes(W), A, B, dp, i), krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), Fs.nodes(w), Fs.nodes(W), im, dp, A, B)), F18.knd(i, j, Fs.nodes(w), im)) == True{} : Bool},
    +hq: {Bool.pick(Bool, b, Bool.and(F21A.ppm(dp, dpp, i, j, p), kdpu(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), String.append(p, "/"), Fs.nodes(w), Fs.nodes(W), dp, dpp)), True{}) == True{} : Bool},
    +hA: {hdist(F21.va_hl(As)) == True{} : Bool},
    +hX: {hdist(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)))) == True{} : Bool},
    +hXK: {hktu(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As))), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As))), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn),
    ih: @+kt: List<&2, Fs.Kid> -> @+hr: {krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> @+hq2: {kdpu(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, String.append(p, "/"), Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool} -> @+X: M.Va -> @+Y: M.Va
      -> @+hx: {hdist(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X))) == True{} : Bool}
      -> @+hxk: {hktu(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>} -> @rx: RRU(X, Y, im, Fs.nodes(w), eu, eg, un, gn)
      -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X), M.vw(g, kt, False{}, W, String.append(p, "/"), Y), im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)),
          M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im, Fs.nodes(w), eu, eg, un, gn):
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
      +hso = F1.andr(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn)), h02)
      +PP = F21A.ppm(dp, dpp, i, j, p)
      +KP = kdpu(g, M.subkids(a), M.kids_of(bn), q, ns, NS, dp, dpp)
      +hpm = F1.andl(PP, KP, hq)
      +hkp = F1.andr(PP, KP, hq)
      +hm = PPMU_EQ(dp, dpp, NS, ns, Fs.users(w), Fs.groups(w), eu, eg, i, j, p, hD, hpm)
      r1 = EMITU_D(a, bn, i, j, p, w, W, As, At, im, ns, eu, eg, un, gn, hb, hdb, hm, hU, hG, hun, hgn, r)
      r2 = ih(M.kids_of(bn), hr, hkp, X, Y, hX, hXK, r1)
      +S2 = M.vw(g, M.subkids(a), False{}, w, q, X)
      RRU_RW(S2, M.vw(g, M.kids_of(bn), False{}, W, q, Y), M.vw(g, M.subkids(bn), False{}, W, q, Y), im, ns, eu, eg, un, gn,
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
      +hE = HKU_VW(g, M.subkids(a), w, q, X, im, NS, ns, Fs.users(w), Fs.groups(w), eu, eg, hXK)
      r1 = EMITU_N(g, i, j, p, w, W, As, At, im, eu, eg, un, gn, hb, hfa, hv, hm, hT, hA, hU, hG, hun, hgn, hE, r)
      RRU_RWS(X, M.vw(g, M.subkids(a), False{}, w, q, X), M.vw(g, M.subkids(bn), False{}, W, q, Y), im, ns, eu, eg, un, gn,
        F21.VW0(g, M.subkids(a), False{}, w, q, X, F20.KO_ND(a, hb)), r1)

# source kid i against an empty target list: i must be a device
def LSU.n(c: Bool, +g: Nat, +n: String, +i: Nat, +rs: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hc: {is_dev(M.nget(Fs.nodes(w), i)) == c : Bool},
    +hk: {Bool.pick(Bool, c, krelu(1n+g, rs, [], Fs.nodes(w), Fs.nodes(W), im, dp, A, B), False{}) == True{} : Bool},
    +hP: {Bool.pick(Bool, c, kdpu(1n+g, rs, [], pre, Fs.nodes(w), Fs.nodes(W), dp, dpp), True{}) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As))) == True{} : Bool},
    +hK: {hktu(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn),
    ih: @+X: M.Va -> @rx: RRU(X, At, im, Fs.nodes(w), eu, eg, un, gn) -> @+hx: {hdist(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X))) == True{} : Bool}
      -> @+hxk: {hktu(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>}
      -> @+hk2: {krelu(1n+g, rs, [], Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> @+hp2: {kdpu(1n+g, rs, [], pre, Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool}
      -> RRU(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, [], False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As), M.vw(1n+g, [], False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn):
  match c:
    case True{}:
      +a = M.nget(Fs.nodes(w), i)
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +E = M.vemit(False{}, a, i, p, w, As)
      +X = M.vw(g, M.subkids(a), False{}, w, q, E)
      +hX = HD_VW(1n+g, rs, w, pre, X, hH)
      +hA = HD_EMIT(a, i, p, w, As, HD_VW(g, M.subkids(a), w, q, E, hX))
      ih(X, DEVSTEP(g, i, p, w, As, At, im, eu, eg, un, gn, hc, hA, r), hH, hK, hk, hP)
    case False{}:
      Arr.C1.Bool.clash.ft(RRU(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As), M.vw(1n+g, [], False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn), hk)

# source kid i against target kid j: skip i if a device, else a pair
def LSU.c(c: Bool, +g: Nat, +n: String, +i: Nat, +rs: List<&2, Fs.Kid>, +n2: String, +j: Nat, +rt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmxu(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.Meta>}, +hT: {F19.tdist(im) == True{} : Bool}, +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>}, +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +hc: {is_dev(M.nget(Fs.nodes(w), i)) == c : Bool},
    +hk: {Bool.pick(Bool, c, krelu(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, Fs.nodes(w), Fs.nodes(W), im, dp, A, B),
      Bool.and(Bool.and(String.eq(n, n2), Bool.pick(Bool, M.is_dir(M.nget(Fs.nodes(w), i)), Bool.and(F18.kd0(j, Fs.nodes(W), A, B, dp, i), krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), Fs.nodes(w), Fs.nodes(W), im, dp, A, B)), F18.knd(i, j, Fs.nodes(w), im))),
        krelu(1n+g, rs, rt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B))) == True{} : Bool},
    +hP: {Bool.pick(Bool, c, kdpu(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, pre, Fs.nodes(w), Fs.nodes(W), dp, dpp),
      Bool.and(Bool.pick(Bool, M.is_dir(M.nget(Fs.nodes(w), i)), Bool.and(F21A.ppm(dp, dpp, i, j, String.append(pre, n)), kdpu(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), String.append(String.append(pre, n), "/"), Fs.nodes(w), Fs.nodes(W), dp, dpp)), True{}),
        kdpu(1n+g, rs, rt, pre, Fs.nodes(w), Fs.nodes(W), dp, dpp))) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As))) == True{} : Bool},
    +hK: {hktu(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn),
    ihd: @+X: M.Va -> @rx: RRU(X, At, im, Fs.nodes(w), eu, eg, un, gn) -> @+hx: {hdist(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X))) == True{} : Bool}
      -> @+hxk: {hktu(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>}
      -> @+hk2: {krelu(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> @+hp2: {kdpu(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, pre, Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool}
      -> RRU(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn),
    ihi: @+kt: List<&2, Fs.Kid> -> @+hr: {krelu(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> @+hq2: {kdpu(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, String.append(String.append(pre, n), "/"), Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool} -> @+X: M.Va -> @+Y: M.Va
      -> @+hx: {hdist(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), X))) == True{} : Bool}
      -> @+hxk: {hktu(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), X)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), X)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>} -> @rx: RRU(X, Y, im, Fs.nodes(w), eu, eg, un, gn)
      -> RRU(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(String.append(pre, n), "/"), X), M.vw(g, kt, False{}, W, String.append(String.append(pre, n), "/"), Y), im, Fs.nodes(w), eu, eg, un, gn),
    ihr: @+X: M.Va -> @+Y: M.Va -> @rx: RRU(X, Y, im, Fs.nodes(w), eu, eg, un, gn) -> @+hx: {hdist(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X))) == True{} : Bool}
      -> @+hxk: {hktu(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(1n+g, rs, False{}, w, pre, X)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>}
      -> @+hk2: {krelu(1n+g, rs, rt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> @+hp2: {kdpu(1n+g, rs, rt, pre, Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool}
      -> RRU(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, rt, False{}, W, pre, Y), im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.vw(1n+g, Con{Fs.Kid{n, i}, rs}, False{}, w, pre, As), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn):
  match c:
    case True{}:
      +a = M.nget(Fs.nodes(w), i)
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +E = M.vemit(False{}, a, i, p, w, As)
      +X = M.vw(g, M.subkids(a), False{}, w, q, E)
      +hX = HD_VW(1n+g, rs, w, pre, X, hH)
      +hA = HD_EMIT(a, i, p, w, As, HD_VW(g, M.subkids(a), w, q, E, hX))
      ihd(X, DEVSTEP(g, i, p, w, As, At, im, eu, eg, un, gn, hc, hA, r), hH, hK, hk, hP)
    case False{}:
      +ns = Fs.nodes(w)
      +NS = Fs.nodes(W)
      +us = Fs.users(w)
      +gs = Fs.groups(w)
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +P = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P), krelu(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P), krelu(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +en = F1.seqs(n, n2, F1.andl(String.eq(n, n2), P, ha))
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +KP = Bool.pick(Bool, D, Bool.and(F21A.ppm(dp, dpp, i, j, p), kdpu(g, S, M.kids_of(M.nget(NS, j)), q, ns, NS, dp, dpp)), True{})
      +hpa = F1.andl(KP, kdpu(1n+g, rs, rt, pre, ns, NS, dp, dpp), hP)
      +hpb = F1.andr(KP, kdpu(1n+g, rs, rt, pre, ns, NS, dp, dpp), hP)
      +E = M.vemit(False{}, M.nget(ns, i), i, p, w, As)
      +X = M.vw(g, S, False{}, w, q, E)
      +Y = M.vw(g, M.subkids(M.nget(NS, j)), False{}, W, q, M.vemit(False{}, M.nget(NS, j), j, p, W, At))
      +hX = HD_VW(1n+g, rs, w, pre, X, hH)
      +hA = HD_EMIT(M.nget(ns, i), i, p, w, As, HD_VW(g, S, w, q, E, hX))
      +hXK = HKU_VW(1n+g, rs, w, pre, X, im, NS, ns, us, gs, eu, eg, hK)
      r1 = LSU.k(D, g, i, j, w, W, p, As, At, im, dp, dpp, A, B, eu, eg, un, gn, hD, hT, hU, hG, hun, hgn, {==}, hc, F1.andr(String.eq(n, n2), P, ha), hpa, hA, hX, hXK, r, ihi)
      r3 = ihr(X, Y, r1, hH, hK, hb, hpb)
      RRU_RW(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, rt, False{}, W, pre, Y), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im, ns, eu, eg, un, gn,
        Equal.cong(String, M.Va, z => M.vw(1n+g, Con{Fs.Kid{z, j}, rt}, False{}, W, pre, At), n2, n, Equal.sym(String, n, n2, en)), r3)

# LSU: under krelu and kdpu, the memory equation over the source walk's end
# (hktu == hksu: kinds as shown, owned by (eu, eg)), the pair list's
# equation (dmk == dmxu), equal account tables, (un, gn) the runner's
# names, distinct image targets and distinct paths in the source walk's
# memory, the target walk stays unpriv_ents's output (re-shown with the
# runner's names) on the source walk
def LSU(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat, +eu: U32, +eg: U32, +un: String, +gn: String,
    +hk: {krelu(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hP: {kdpu(f, ks, kt, pre, Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool},
    +hK: {hktu(F21.va_hl(M.vw(f, ks, False{}, w, pre, As)), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(f, ks, False{}, w, pre, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmxu(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.Meta>}, +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>}, +hun: {M.acct_name(Fs.users(w), eu) == un : String}, +hgn: {M.acct_name(Fs.groups(w), eg) == gn : String},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(f, ks, False{}, w, pre, As))) == True{} : Bool},
    r: RRU(As, At, im, Fs.nodes(w), eu, eg, un, gn))
    -> RRU(M.vw(f, ks, False{}, w, pre, As), M.vw(f, kt, False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn):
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
      Arr.C1.Bool.clash.ft(RRU(M.vw(1n+g, Nil{}, False{}, w, pre, As), M.vw(1n+g, Con{y, r2}, False{}, W, pre, At), im, Fs.nodes(w), eu, eg, un, gn), hk)
    case 1n+g, Con{Fs.Kid{+n, +i}, +rs}, Nil{}:
      LSU.n(is_dev(M.nget(Fs.nodes(w), i)), g, n, i, rs, w, W, pre, As, At, im, dp, dpp, A, B, eu, eg, un, gn, {==}, hk, hP, hH, hK, r,
        +X => rx => +hx => +hxk => +hk2 => +hp2 => LSU(1n+g, rs, [], w, W, pre, X, At, im, dp, dpp, A, B, eu, eg, un, gn, hk2, hp2, hxk, hD, hU, hG, hun, hgn, hT, hx, rx))
    case 1n+g, Con{Fs.Kid{+n, +i}, +rs}, Con{Fs.Kid{+n2, +j}, +rt}:
      LSU.c(is_dev(M.nget(Fs.nodes(w), i)), g, n, i, rs, n2, j, rt, w, W, pre, As, At, im, dp, dpp, A, B, eu, eg, un, gn, hD, hT, hU, hG, hun, hgn, {==}, hk, hP, hH, hK, r,
        +X => rx => +hx => +hxk => +hk2 => +hp2 => LSU(1n+g, rs, Con{Fs.Kid{n2, j}, rt}, w, W, pre, X, At, im, dp, dpp, A, B, eu, eg, un, gn, hk2, hp2, hxk, hD, hU, hG, hun, hgn, hT, hx, rx),
        +kt2 => +hr => +hq2 => +X2 => +Y2 => +hx => +hxk => rx => LSU(g, M.subkids(M.nget(Fs.nodes(w), i)), kt2, w, W, String.append(String.append(pre, n), "/"), X2, Y2, im, dp, dpp, A, B, eu, eg, un, gn, hr, hq2, hxk, hD, hU, hG, hun, hgn, hT, hx, rx),
        +X => +Y => rx => +hx => +hxk => +hk2 => +hp2 => LSU(1n+g, rs, rt, w, W, pre, X, Y, im, dp, dpp, A, B, eu, eg, un, gn, hk2, hp2, hxk, hD, hU, hG, hun, hgn, hT, hx, rx))

# The views
# ---------

def UPC(c: Bool, +U: List<&2, Fs.Ent>, +p: String, +k: Fs.EKind, +eu: U32, +eg: U32, +un: String, +gn: String, +Y: List<&2, Fs.Ent>)
    -> {F21.erev(U, ekx(M.eapp(Bool.pick(List<&2, Fs.Ent>, c, [Fs.Ent{p, M.k_own(k, eu, eg)}], []), Y), un, gn)) == F21.erev(Bool.pick(List<&2, Fs.Ent>, c, Fs.Ent{p, M.kx(M.k_own(k, eu, eg), p, un, gn)} <> U, U), ekx(Y, un, gn)) : List<&2, Fs.Ent>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# unpriv_ents on a reversed list, re-shown: uout's output, reversed
def UP_EREV(L: List<&2, Fs.Ent>, +acc: List<&2, Fs.Ent>, +eu: U32, +eg: U32, +un: String, +gn: String)
    -> {ekx(M.unpriv_ents(F21.erev(L, acc), eu, eg, []), un, gn) == F21.erev(uout(L, eu, eg, un, gn), ekx(M.unpriv_ents(acc, eu, eg, udrop(L)), un, gn)) : List<&2, Fs.Ent>}:
  match L:
    case Nil{}:
      {==}
    case Con{Fs.Ent{+p, +k}, +t}:
      -LE = List<&2, Fs.Ent>
      +D = udrop(t)
      +Z = M.unpriv_ents(acc, eu, eg, M.k_drop(k, p, D))
      Equal.trans(LE, ekx(M.unpriv_ents(F21.erev(t, Fs.Ent{p, k} <> acc), eu, eg, []), un, gn), F21.erev(uout(t, eu, eg, un, gn), ekx(M.unpriv_ents(Fs.Ent{p, k} <> acc, eu, eg, D), un, gn)),
        F21.erev(Bool.pick(LE, M.k_keep(k, D), Fs.Ent{p, M.kx(M.k_own(k, eu, eg), p, un, gn)} <> uout(t, eu, eg, un, gn), uout(t, eu, eg, un, gn)), ekx(Z, un, gn)),
        UP_EREV(t, Fs.Ent{p, k} <> acc, eu, eg, un, gn),
        UPC(M.k_keep(k, D), uout(t, eu, eg, un, gn), p, k, eu, eg, un, gn, Z))

def LSUV.r(+A1: M.Va, +T1: M.Va, +im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>, +eu: U32, +eg: U32, +un: String, +gn: String, r: RRU(A1, T1, im, ns, eu, eg, un, gn))
    -> {ekx(M.unpriv_ents(M.ents(M.va_xs(A1), []), eu, eg, []), un, gn) == M.ents(M.va_xs(T1), []) : List<&2, Fs.Ent>}:
  match r:
    case (+e1, r2):
      -L = List<&2, Fs.Ent>
      +xs = M.va_xs(A1)
      +xt = M.va_xs(T1)
      +U = uout(F21.xents(xs), eu, eg, un, gn)
      Equal.trans(L, ekx(M.unpriv_ents(M.ents(xs, []), eu, eg, []), un, gn), ekx(M.unpriv_ents(F21.erev(F21.xents(xs), []), eu, eg, []), un, gn), M.ents(xt, []),
        Equal.cong(L, L, z => ekx(M.unpriv_ents(z, eu, eg, []), un, gn), M.ents(xs, []), F21.erev(F21.xents(xs), []), F21.ENTS_XE(xs, [])),
        Equal.trans(L, ekx(M.unpriv_ents(F21.erev(F21.xents(xs), []), eu, eg, []), un, gn), F21.erev(U, []), M.ents(xt, []),
          UP_EREV(F21.xents(xs), [], eu, eg, un, gn),
          Equal.trans(L, F21.erev(U, []), F21.erev(F21.xents(xt), []), M.ents(xt, []),
            Equal.cong(L, L, z => F21.erev(z, []), U, F21.xents(xt), Equal.sym(L, F21.xents(xt), U, e1)),
            Equal.sym(L, M.ents(xt, []), F21.erev(F21.xents(xt), []), F21.ENTS_XE(xt, [])))))

# LSU_VIEW: from empty walks, unpriv_ents of the source view, re-shown with
# the runner's names (kx again), is the target view
def LSU_VIEW(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat, +eu: U32, +eg: U32,
    +hk: {krelu(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hP: {kdpu(f, ks, kt, "", Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool},
    +hK: {hktu(F21.va_hl(M.vw(f, ks, False{}, w, "", M.Va{[], []})), im, Fs.nodes(w), Fs.nodes(W)) == hksu(F21.va_hl(M.vw(f, ks, False{}, w, "", M.Va{[], []})), Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == dmxu(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w), eu, eg) : List<&2, Fs.Meta>},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hH: {hdist(F21.va_hl(M.vw(f, ks, False{}, w, "", M.Va{[], []}))) == True{} : Bool})
    -> {ekx(M.unpriv_ents(M.ents(M.va_xs(M.vw(f, ks, False{}, w, "", M.Va{[], []})), []), eu, eg, []), M.acct_name(Fs.users(w), eu), M.acct_name(Fs.groups(w), eg)) == M.ents(M.va_xs(M.vw(f, kt, False{}, W, "", M.Va{[], []})), []) : List<&2, Fs.Ent>}:
  +un = M.acct_name(Fs.users(w), eu)
  +gn = M.acct_name(Fs.groups(w), eg)
  LSUV.r(M.vw(f, ks, False{}, w, "", M.Va{[], []}), M.vw(f, kt, False{}, W, "", M.Va{[], []}), im, Fs.nodes(w), eu, eg, un, gn,
    LSU(f, ks, kt, w, W, "", M.Va{[], []}, M.Va{[], []}, im, dp, dpp, A, B, eu, eg, un, gn, hk, hP, hK, hD, hU, hG, {==}, {==}, hT, hH, RRU0(im, Fs.nodes(w), eu, eg, un, gn)))
