# The final comparison, root case: LS walks a source directory's kids
# and a target directory's kids in lockstep under the certificate krel
# (fsm18). The entries (without owner names) stay equal and the hard-link
# memories stay related (RR): a directory pair emits the same EDir (its
# metadata by the pair list's equation dmk == dms) and its kids are
# walked one level deeper (the target's names are already sorted); a
# non-directory pair emits the same kind (the image list's equation imk
# == imks) and both memories find the inode or neither does (HF_REL).
# LS_VIEW: from empty walks, the views agree.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ../../bend2-libs/proof-kit/array.bend as Arr

def xents(xs: List<&2, Fs.Xe>) -> List<&2, Fs.Ent>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      M.xe_ent(h) <> xents(t)

def va_hl(v: M.Va) -> List<&2, M.Hl>:
  match v:
    case M.Va{xs, hl}:
      hl

# the walks' relation: same entries (owner names aside), related memories
def RR(A: M.Va, T: M.Va, +im: List<&2, F13.Ip>) -> Type:
  Sigma<&1, &1, {xents(M.va_xs(A)) == xents(M.va_xs(T)) : List<&2, Fs.Ent>}, e => {F19.hrel(va_hl(A), va_hl(T), im) == True{} : Bool}>

def RR0(+im: List<&2, F13.Ip>) -> RR(M.Va{[], []}, M.Va{[], []}, im):
  ({==}, {==})

def RR_RW(+A1: M.Va, +T1: M.Va, +T2: M.Va, +im: List<&2, F13.Ip>, +e: {T2 == T1 : M.Va}, r: RR(A1, T1, im)) -> RR(A1, T2, im):
  match r:
    case (+ex, +h):
      -L = List<&2, Fs.Ent>
      (Equal.trans(L, xents(M.va_xs(A1)), xents(M.va_xs(T1)), xents(M.va_xs(T2)), ex, Equal.cong(M.Va, L, z => xents(M.va_xs(z)), T1, T2, Equal.sym(M.Va, T2, T1, e))),
       Equal.trans(Bool, F19.hrel(va_hl(A1), va_hl(T2), im), F19.hrel(va_hl(A1), va_hl(T1), im), True{}, Equal.cong(M.Va, Bool, z => F19.hrel(va_hl(A1), va_hl(z), im), T2, T1, e), h))

def RR_RWS(+A1: M.Va, +A2: M.Va, +T1: M.Va, +im: List<&2, F13.Ip>, +e: {A2 == A1 : M.Va}, r: RR(A1, T1, im)) -> RR(A2, T1, im):
  match r:
    case (+ex, +h):
      -L = List<&2, Fs.Ent>
      (Equal.trans(L, xents(M.va_xs(A2)), xents(M.va_xs(A1)), xents(M.va_xs(T1)), Equal.cong(M.Va, L, z => xents(M.va_xs(z)), A2, A1, e), ex),
       Equal.trans(Bool, F19.hrel(va_hl(A2), va_hl(T1), im), F19.hrel(va_hl(A1), va_hl(T1), im), True{}, Equal.cong(M.Va, Bool, z => F19.hrel(va_hl(z), va_hl(T1), im), A2, A1, e), h))

# an empty kid list leaves the walk where it was, at any fuel
def VNIL(+g: Nat, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {M.vw(g, [], cd, w, pre, acc) == acc : M.Va}:
  match g:
    case 0n:
      {==}
    case 1n+h:
      {==}

def VW0(+g: Nat, +ks: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va, +e: {ks == [] : List<&2, Fs.Kid>}) -> {M.vw(g, ks, cd, w, pre, acc) == acc : M.Va}:
  Equal.trans(M.Va, M.vw(g, ks, cd, w, pre, acc), M.vw(g, [], cd, w, pre, acc), acc,
    Equal.cong(List<&2, Fs.Kid>, M.Va, z => M.vw(g, z, cd, w, pre, acc), ks, [], e), VNIL(g, cd, w, pre, acc))

# Non-directory kinds
# -------------------

def elnk(k: Fs.EKind) -> Bool:
  match k:
    case Fs.ELink{t}:
      True{}
    case _:
      False{}

def LNK_N(n: Fs.Node, +hd: {M.is_dir(n) == False{} : Bool}, +hf: {M.is_free(n) == False{} : Bool}) -> {elnk(M.ekind(n)) == False{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({elnk(M.ekind(Fs.NDir{m, ks})) == False{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({elnk(M.ekind(Fs.NFree{})) == False{} : Bool}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

def NDK_BAD(-T: Type, +a: Fs.Node, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +e: {Fs.ELink{""} == M.ekind(a) : Fs.EKind}) -> T:
  Arr.C1.Bool.clash.tf(T, Equal.trans(Bool, True{}, elnk(M.ekind(a)), False{}, Equal.cong(Fs.EKind, Bool, z => elnk(z), Fs.ELink{""}, M.ekind(a), e), LNK_N(a, hda, hfa)))

# a target whose blanked kind is a non-directory's: a non-directory, not free, of that kind
def NDK_D(b: Fs.Node, +a: Fs.Node, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.ekind(a) : Fs.EKind}) -> {M.is_dir(b) == False{} : Bool}:
  match b:
    case Fs.NDir{m, ks}:
      NDK_BAD({M.is_dir(Fs.NDir{m, ks}) == False{} : Bool}, a, hda, hfa, ek)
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

def NDK_F(b: Fs.Node, +a: Fs.Node, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.ekind(a) : Fs.EKind}) -> {M.is_free(b) == False{} : Bool}:
  match b:
    case Fs.NFree{}:
      NDK_BAD({M.is_free(Fs.NFree{}) == False{} : Bool}, a, hda, hfa, ek)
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

def NDK_E(b: Fs.Node, +a: Fs.Node, +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.ekind(a) : Fs.EKind}) -> {M.ekind(b) == M.ekind(a) : Fs.EKind}:
  match b:
    case Fs.NFree{}:
      NDK_BAD({M.ekind(Fs.NFree{}) == M.ekind(a) : Fs.EKind}, a, hda, hfa, ek)
    case Fs.NDir{m, ks}:
      NDK_BAD({M.ekind(Fs.NDir{m, ks}) == M.ekind(a) : Fs.EKind}, a, hda, hfa, ek)
    case Fs.NReg{m, d}:
      ek
    case Fs.NSym{m, t}:
      ek
    case Fs.NFifo{m}:
      ek
    case Fs.NDev{m, x, y, z}:
      ek

# One entry
# ---------

def VSEEN(mo: Maybe<&2, String>, +k: Fs.EKind, +ma: Fs.Meta, +mb: Fs.Meta, +i: Nat, +j: Nat, +p: String, +nl: Nat, +nl2: Nat,
    +xs: List<&2, Fs.Xe>, +xt: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +ht: List<&2, M.Hl>, +w: Fs.World, +W: Fs.World, +im: List<&2, F13.Ip>,
    +hm: {F13.meq(F17.ilook(im, i), j) == True{} : Bool}, +e: {xents(xs) == xents(xt) : List<&2, Fs.Ent>}, +h: {F19.hrel(hs, ht, im) == True{} : Bool})
    -> RR(M.v_seen(mo, False{}, w, k, ma, i, p, nl, xs, hs), M.v_seen(mo, False{}, W, k, mb, j, p, nl2, xt, ht), im):
  match mo:
    case None{}:
      (Equal.cong(List<&2, Fs.Ent>, List<&2, Fs.Ent>, z => Fs.Ent{p, k} <> z, xents(xs), xents(xt), e),
       F11.ANDT(Bool.and(String.eq(p, p), F13.meq(F17.ilook(im, i), j)), F19.hrel(hs, ht, im),
         F11.ANDT(String.eq(p, p), F13.meq(F17.ilook(im, i), j), F1.seq(p), hm), h))
    case Some{+q}:
      (Equal.cong(List<&2, Fs.Ent>, List<&2, Fs.Ent>, z => Fs.Ent{p, Fs.ELink{q}} <> z, xents(xs), xents(xt), e), h)

def VND(+k: Fs.EKind, +ma: Fs.Meta, +mb: Fs.Meta, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>,
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, r: RR(As, At, im))
    -> RR(M.v_nd(False{}, w, k, ma, i, p, As), M.v_nd(False{}, W, k, mb, j, p, At), im):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e, +h):
          -MS = Maybe<&2, String>
          +ef = F19.HF_REL(hs, ht, im, i, j, h, hm, hT)
          +hmq = Equal.trans(Bool, F13.meq(F17.ilook(im, i), j), F13.meq(Some{j}, j), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im, i), Some{j}, hm), F11.NEQ_R(j))
          +nl = M.nlink(Fs.nodes(w), i)
          +nl2 = M.nlink(Fs.nodes(W), j)
          +S = M.v_seen(M.hfind(hs, i), False{}, w, k, ma, i, p, nl, xs, hs)
          +T1 = M.v_seen(M.hfind(hs, i), False{}, W, k, mb, j, p, nl2, xt, ht)
          +T2 = M.v_seen(M.hfind(ht, j), False{}, W, k, mb, j, p, nl2, xt, ht)
          RR_RW(S, T1, T2, im, Equal.cong(MS, M.Va, z => M.v_seen(z, False{}, W, k, mb, j, p, nl2, xt, ht), M.hfind(ht, j), M.hfind(hs, i), ef),
            VSEEN(M.hfind(hs, i), k, ma, mb, i, j, p, nl, nl2, xs, xt, hs, ht, w, W, im, hmq, e, h))

# a non-directory pair
def EMIT_N(+a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, +As: M.Va, +At: M.Va, +im: List<&2, F13.Ip>,
    +hda: {M.is_dir(a) == False{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == M.ekind(a) : Fs.EKind},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool}, r: RR(As, At, im))
    -> RR(M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im):
  +hdb = NDK_D(b, a, hda, hfa, ek)
  +hfb = NDK_F(b, a, hda, hfa, ek)
  +ekb = NDK_E(b, a, hda, hfa, ek)
  +S1 = M.v_nd(False{}, w, M.ekind(a), M.meta_of(a), i, p, As)
  +T1 = M.v_nd(False{}, W, M.ekind(a), M.meta_of(b), j, p, At)
  r1 = VND(M.ekind(a), M.meta_of(a), M.meta_of(b), i, j, p, w, W, As, At, im, hm, hT, r)
  +eT = Equal.trans(M.Va, M.vemit(False{}, b, j, p, W, At), M.v_nd(False{}, W, M.ekind(b), M.meta_of(b), j, p, At), T1,
    F20.VEMIT_ND(False{}, b, j, p, W, At, hdb, hfb),
    Equal.cong(Fs.EKind, M.Va, z => M.v_nd(False{}, W, z, M.meta_of(b), j, p, At), M.ekind(b), M.ekind(a), ekb))
  RR_RWS(S1, M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im, F20.VEMIT_ND(False{}, a, i, p, w, As, hda, hfa),
    RR_RW(S1, T1, M.vemit(False{}, b, j, p, W, At), im, eT, r1))

# a directory pair
def ED.b(+m: Fs.Meta, ks: List<&2, Fs.Kid>, b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>,
    +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == m : Fs.Meta},
    +e: {xents(xs) == xents(xt) : List<&2, Fs.Ent>}, +h: {F19.hrel(hs, ht, im) == True{} : Bool})
    -> RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im):
  match b:
    case Fs.NDir{+m2, kt}:
      -L = List<&2, Fs.Ent>
      (Equal.trans(L, Fs.Ent{p, Fs.EDir{m}} <> xents(xs), Fs.Ent{p, Fs.EDir{m}} <> xents(xt), Fs.Ent{p, Fs.EDir{m2}} <> xents(xt),
         Equal.cong(L, L, z => Fs.Ent{p, Fs.EDir{m}} <> z, xents(xs), xents(xt), e),
         Equal.cong(Fs.Meta, L, z => Fs.Ent{p, Fs.EDir{z}} <> xents(xt), m, m2, Equal.sym(Fs.Meta, m2, m, hm))),
       h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NFree{}, j, p, W, M.Va{xt, ht}), im), hdb)
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NReg{x, d}, j, p, W, M.Va{xt, ht}), im), hdb)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NSym{x, t}, j, p, W, M.Va{xt, ht}), im), hdb)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NFifo{x}, j, p, W, M.Va{xt, ht}), im), hdb)
    case Fs.NDev{x, y, z, u}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, Fs.NDev{x, y, z, u}, j, p, W, M.Va{xt, ht}), im), hdb)

def ED.a(a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>,
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.meta_of(a) : Fs.Meta},
    +e: {xents(xs) == xents(xt) : List<&2, Fs.Ent>}, +h: {F19.hrel(hs, ht, im) == True{} : Bool})
    -> RR(M.vemit(False{}, a, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im):
  match a:
    case Fs.NDir{+m, +ks}:
      ED.b(m, ks, b, i, j, p, w, W, xs, hs, xt, ht, im, hdb, hm, e, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NFree{}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im), hda)
    case Fs.NReg{x, d}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NReg{x, d}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im), hda)
    case Fs.NSym{x, t}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NSym{x, t}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im), hda)
    case Fs.NFifo{x}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NFifo{x}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im), hda)
    case Fs.NDev{x, y, z, u}:
      Arr.C1.Bool.clash.ft(RR(M.vemit(False{}, Fs.NDev{x, y, z, u}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im), hda)

def EMIT_D(+a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>,
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == M.meta_of(a) : Fs.Meta}, r: RR(As, At, im))
    -> RR(M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e, +h):
          ED.a(a, b, i, j, p, w, W, xs, hs, xt, ht, im, hda, hdb, hm, e, h)

# The lockstep walk
# -----------------

def LS.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +w: Fs.World, +W: Fs.World, +p: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hK: {F20.imk(im, Fs.nodes(W)) == F20.imks(im, Fs.nodes(w)) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == F20.dms(dp, Fs.nodes(w)) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hb: {M.is_dir(M.nget(Fs.nodes(w), i)) == b : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(F18.kd0(j, Fs.nodes(W), A, B, dp, i), F18.krel(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), Fs.nodes(w), Fs.nodes(W), im, dp, A, B)), F18.knd(i, j, Fs.nodes(w), im)) == True{} : Bool},
    r: RR(As, At, im),
    ih: @+kt: List<&2, Fs.Kid> -> @+hr: {F18.krel(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool} -> @+X: M.Va -> @+Y: M.Va -> @rx: RR(X, Y, im)
      -> RR(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X), M.vw(g, kt, False{}, W, String.append(p, "/"), Y), im))
    -> RR(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)),
          M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im):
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
      +KR = F18.krel(g, M.subkids(a), M.kids_of(bn), ns, NS, im, dp, A, B)
      +h0 = F1.andl(K0, KR, h)
      +hr = F1.andr(K0, KR, h)
      +h01 = F1.andl(Bool.and(M.is_dir(bn), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn))), h0)
      +h02 = F1.andr(Bool.and(M.is_dir(bn), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn))), h0)
      +hdb = F1.andl(M.is_dir(bn), F18.inr(j, A, B), h01)
      +hpm = F1.andl(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn)), h02)
      +hso = F1.andr(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn)), h02)
      +hm = F20.PMEM_EQ(dp, NS, ns, i, j, hD, hpm)
      r1 = EMIT_D(a, bn, i, j, p, w, W, As, At, im, hb, hdb, hm, r)
      r2 = ih(M.kids_of(bn), hr, X, Y, r1)
      +S2 = M.vw(g, M.subkids(a), False{}, w, q, X)
      RR_RW(S2, M.vw(g, M.kids_of(bn), False{}, W, q, Y), M.vw(g, M.subkids(bn), False{}, W, q, Y), im,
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
      +ek = F20.IMK_EQ(im, NS, ns, i, j, hK, hm)
      +hdb = NDK_D(bn, a, hb, hfa, ek)
      r1 = EMIT_N(a, bn, i, j, p, w, W, As, At, im, hb, hfa, ek, hm, hT, r)
      RR_RWS(X, M.vw(g, M.subkids(a), False{}, w, q, X), M.vw(g, M.subkids(bn), False{}, W, q, Y), im,
        VW0(g, M.subkids(a), False{}, w, q, X, F20.KO_ND(a, hb)),
        RR_RW(X, Y, M.vw(g, M.subkids(bn), False{}, W, q, Y), im, VW0(g, M.subkids(bn), False{}, W, q, Y, F20.KO_ND(bn, hdb)), r1))

# LS: under krel (and the image and pair lists' content equations, image
# targets distinct), related walks stay related
def LS(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hk: {F18.krel(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hK: {F20.imk(im, Fs.nodes(W)) == F20.imks(im, Fs.nodes(w)) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == F20.dms(dp, Fs.nodes(w)) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    r: RR(As, At, im))
    -> RR(M.vw(f, ks, False{}, w, pre, As), M.vw(f, kt, False{}, W, pre, At), im):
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
      Arr.C1.Bool.clash.ft(RR(M.vw(1n+g, Nil{}, False{}, w, pre, As), M.vw(1n+g, Con{y, r2}, False{}, W, pre, At), im), hk)
    case 1n+g, Con{x, r1}, Nil{}:
      Arr.C1.Bool.clash.ft(RR(M.vw(1n+g, Con{x, r1}, False{}, w, pre, As), M.vw(1n+g, Nil{}, False{}, W, pre, At), im), hk)
    case 1n+g, Con{Fs.Kid{+n, +i}, +rs}, Con{Fs.Kid{+n2, +j}, +rt}:
      +ns = Fs.nodes(w)
      +NS = Fs.nodes(W)
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +P = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P), F18.krel(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P), F18.krel(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +en = F1.seqs(n, n2, F1.andl(String.eq(n, n2), P, ha))
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +X = M.vw(g, S, False{}, w, q, M.vemit(False{}, M.nget(ns, i), i, p, w, As))
      +Y = M.vw(g, M.subkids(M.nget(NS, j)), False{}, W, q, M.vemit(False{}, M.nget(NS, j), j, p, W, At))
      r1 = LS.k(D, g, i, j, w, W, p, As, At, im, dp, A, B, hK, hD, hT, {==}, F1.andr(String.eq(n, n2), P, ha), r,
        +kt2 => +hr => +X2 => +Y2 => rx => LS(g, S, kt2, w, W, q, X2, Y2, im, dp, A, B, hr, hK, hD, hT, rx))
      r3 = LS(1n+g, rs, rt, w, W, pre, X, Y, im, dp, A, B, hb, hK, hD, hT, r1)
      RR_RW(M.vw(1n+g, rs, False{}, w, pre, X), M.vw(1n+g, rt, False{}, W, pre, Y), M.vw(1n+g, Con{Fs.Kid{n2, j}, rt}, False{}, W, pre, At), im,
        Equal.cong(String, M.Va, z => M.vw(1n+g, Con{Fs.Kid{z, j}, rt}, False{}, W, pre, At), n2, n, Equal.sym(String, n, n2, en)), r3)

# The views
# ---------

def erev(xs: List<&2, Fs.Ent>, acc: List<&2, Fs.Ent>) -> List<&2, Fs.Ent>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      erev(t, h <> acc)

def ENTS_XE(xs: List<&2, Fs.Xe>, +acc: List<&2, Fs.Ent>) -> {M.ents(xs, acc) == erev(xents(xs), acc) : List<&2, Fs.Ent>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      ENTS_XE(t, M.xe_ent(h) <> acc)

def LSV.r(+A1: M.Va, +T1: M.Va, +im: List<&2, F13.Ip>, r: RR(A1, T1, im)) -> {M.ents(M.va_xs(A1), []) == M.ents(M.va_xs(T1), []) : List<&2, Fs.Ent>}:
  match r:
    case (+e, h):
      -L = List<&2, Fs.Ent>
      Equal.trans(L, M.ents(M.va_xs(A1), []), erev(xents(M.va_xs(A1)), []), M.ents(M.va_xs(T1), []), ENTS_XE(M.va_xs(A1), []),
        Equal.trans(L, erev(xents(M.va_xs(A1)), []), erev(xents(M.va_xs(T1)), []), M.ents(M.va_xs(T1), []),
          Equal.cong(L, L, z => erev(z, []), xents(M.va_xs(A1)), xents(M.va_xs(T1)), e),
          Equal.sym(L, M.ents(M.va_xs(T1), []), erev(xents(M.va_xs(T1)), []), ENTS_XE(M.va_xs(T1), []))))

# LS_VIEW: from empty walks, the views (as view(..) builds them) agree
def LS_VIEW(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hk: {F18.krel(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hK: {F20.imk(im, Fs.nodes(W)) == F20.imks(im, Fs.nodes(w)) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == F20.dms(dp, Fs.nodes(w)) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool})
    -> {M.ents(M.va_xs(M.vw(f, ks, False{}, w, "", M.Va{[], []})), []) == M.ents(M.va_xs(M.vw(f, kt, False{}, W, "", M.Va{[], []})), []) : List<&2, Fs.Ent>}:
  LSV.r(M.vw(f, ks, False{}, w, "", M.Va{[], []}), M.vw(f, kt, False{}, W, "", M.Va{[], []}), im,
    LS(f, ks, kt, w, W, "", M.Va{[], []}, M.Va{[], []}, im, dp, A, B, hk, hK, hD, hT, RR0(im)))
