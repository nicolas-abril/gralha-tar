# The final comparison, root case: LS walks a source directory's kids
# and a target directory's kids in lockstep under the certificate krel
# (fsm18). The entries (without owner names) stay equal and the hard-link
# memories stay related (RR). Entries show kinds through kx (79f660a: ns
# zeroed unless the header needs pax), so the target holds each source
# node's kind as shown at the path the source walk first shows it: a
# directory pair at the path kdp gives it (dmk == dmx, fsm21a), a
# non-directory at its memory entry's path (hkt == hks over the source
# walk's final memory); with equal account tables, kx's idempotence gives
# the same entry again (DIR_ENT, NDX_ENT). At a second visit both walks
# show the same ELink (HF_REL). LS_VIEW: from empty walks, the views agree.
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
import ./fsm21a.bend as F21A
import ../../bend2-libs/proof-kit/array.bend as Arr

def xents(xs: List<&2, Fs.Xe>) -> List<&2, Fs.Ent>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      M.xe_ent(h) <> xents(t)

def va_hl(v: M.Va) -> List<&2, M.Hl>:
  F21A.va_hl(v)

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

# One entry
# ---------

def VSEEN(mo: Maybe<&2, String>, +a: Fs.Node, +b: Fs.Node, +i: Nat, +j: Nat, +p: String, +nl: Nat, +nl2: Nat,
    +xs: List<&2, Fs.Xe>, +xt: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +ht: List<&2, M.Hl>, +w: Fs.World, +W: Fs.World, +im: List<&2, F13.Ip>,
    +hm: {F13.meq(F17.ilook(im, i), j) == True{} : Bool}, +hfa: {M.is_free(a) == False{} : Bool}, +hfb: {M.is_free(b) == False{} : Bool},
    +ek: {M.ekind(b) == F21A.xk(M.ekind(a), M.meta_of(a), F21A.fp(mo, p), Fs.users(w), Fs.groups(w)) : Fs.EKind},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +e: {xents(xs) == xents(xt) : List<&2, Fs.Ent>}, +h: {F19.hrel(hs, ht, im) == True{} : Bool})
    -> RR(M.v_seen(mo, False{}, w, M.ekind(a), M.meta_of(a), i, p, nl, xs, hs), M.v_seen(mo, False{}, W, M.ekind(b), M.meta_of(b), j, p, nl2, xt, ht), im):
  match mo:
    case None{}:
      -L = List<&2, Fs.Ent>
      +KA = F21A.xk(M.ekind(a), M.meta_of(a), p, Fs.users(w), Fs.groups(w))
      +KB = F21A.xk(M.ekind(b), M.meta_of(b), p, Fs.users(W), Fs.groups(W))
      +e1 = F21A.NDX_ENT(a, b, p, Fs.users(w), Fs.groups(w), Fs.users(W), Fs.groups(W), hfa, hfb, ek, hU, hG)
      (Equal.trans(L, Fs.Ent{p, KA} <> xents(xs), Fs.Ent{p, KA} <> xents(xt), Fs.Ent{p, KB} <> xents(xt),
         Equal.cong(L, L, z => Fs.Ent{p, KA} <> z, xents(xs), xents(xt), e),
         Equal.cong(Fs.EKind, L, z => Fs.Ent{p, z} <> xents(xt), KA, KB, Equal.sym(Fs.EKind, KB, KA, e1))),
       F11.ANDT(Bool.and(String.eq(p, p), F13.meq(F17.ilook(im, i), j)), F19.hrel(hs, ht, im),
         F11.ANDT(String.eq(p, p), F13.meq(F17.ilook(im, i), j), F1.seq(p), hm), h))
    case Some{+q}:
      (Equal.cong(List<&2, Fs.Ent>, List<&2, Fs.Ent>, z => Fs.Ent{p, Fs.ELink{q}} <> z, xents(xs), xents(xt), e), h)

# a non-directory pair: the source's step, the target's step and its (empty) kids
def VND(+g: Nat, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, As: M.Va, At: M.Va, +im: List<&2, F13.Ip>,
    +hda: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfa: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +H: {F21A.hkt(va_hl(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As)), im, Fs.nodes(W)) == F21A.hks(va_hl(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.EKind>},
    r: RR(As, At, im))
    -> RR(M.v_nd(False{}, w, M.ekind(M.nget(Fs.nodes(w), i)), M.meta_of(M.nget(Fs.nodes(w), i)), i, p, As),
          M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e, +h):
          -MS = Maybe<&2, String>
          +ns = Fs.nodes(w)
          +NS = Fs.nodes(W)
          +us = Fs.users(w)
          +gs = Fs.groups(w)
          +a = M.nget(ns, i)
          +b = M.nget(NS, j)
          +mo = M.hfind(hs, i)
          +nl = M.nlink(ns, i)
          +nl2 = M.nlink(NS, j)
          +K = F21A.xk(M.ekind(a), M.meta_of(a), F21A.fp(mo, p), us, gs)
          +fk = F21A.FK(mo, M.ekind(a), M.meta_of(a), i, p, nl, w, xs, hs, im, NS, ns, us, gs, {==}, H)
          +ek0 = Equal.trans(Fs.EKind, M.ekind(F17.nd(b)), F21A.hk1(F17.ilook(im, i), NS), K,
            Equal.cong(Maybe<&2, Nat>, Fs.EKind, z => F21A.hk1(z, NS), Some{j}, F17.ilook(im, i), Equal.sym(Maybe<&2, Nat>, F17.ilook(im, i), Some{j}, hm)), fk)
          +hK = F21A.LNK_X(a, F21A.fp(mo, p), us, gs, hda, hfa)
          +hdb = F21A.NDK_D(b, K, hK, ek0)
          +hfb = F21A.NDK_F(b, K, hK, ek0)
          +ekb = F21A.NDK_E(b, K, hK, ek0)
          +ef = F19.HF_REL(hs, ht, im, i, j, h, hm, hT)
          +hmq = Equal.trans(Bool, F13.meq(F17.ilook(im, i), j), F13.meq(Some{j}, j), True{}, Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im, i), Some{j}, hm), F11.NEQ_R(j))
          +S = M.v_seen(mo, False{}, w, M.ekind(a), M.meta_of(a), i, p, nl, xs, hs)
          +T1 = M.v_seen(mo, False{}, W, M.ekind(b), M.meta_of(b), j, p, nl2, xt, ht)
          +E = M.vemit(False{}, b, j, p, W, M.Va{xt, ht})
          +eE = Equal.trans(M.Va, E, M.v_nd(False{}, W, M.ekind(b), M.meta_of(b), j, p, M.Va{xt, ht}), T1,
            F20.VEMIT_ND(False{}, b, j, p, W, M.Va{xt, ht}, hdb, hfb),
            Equal.cong(MS, M.Va, z => M.v_seen(z, False{}, W, M.ekind(b), M.meta_of(b), j, p, nl2, xt, ht), M.hfind(ht, j), mo, ef))
          r1 = VSEEN(mo, a, b, i, j, p, nl, nl2, xs, xt, hs, ht, w, W, im, hmq, hfa, hfb, ekb, hU, hG, e, h)
          RR_RW(S, E, M.vw(g, M.subkids(b), False{}, W, String.append(p, "/"), E), im, VW0(g, M.subkids(b), False{}, W, String.append(p, "/"), E, F20.KO_ND(b, hdb)),
            RR_RW(S, T1, E, im, eE, r1))

# a non-directory pair
def EMIT_N(+g: Nat, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World, +As: M.Va, +At: M.Va, +im: List<&2, F13.Ip>,
    +hda: {M.is_dir(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hfa: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {F19.tdist(im) == True{} : Bool},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hE: {F21A.hkt(va_hl(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)), im, Fs.nodes(W)) == F21A.hks(va_hl(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.EKind>},
    r: RR(As, At, im))
    -> RR(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As),
          M.vw(g, M.subkids(M.nget(Fs.nodes(W), j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(W), j), j, p, W, At)), im):
  -L = List<&2, Fs.EKind>
  +a = M.nget(Fs.nodes(w), i)
  +NS = Fs.nodes(W)
  +V = M.vemit(False{}, a, i, p, w, As)
  +S1 = M.v_nd(False{}, w, M.ekind(a), M.meta_of(a), i, p, As)
  +ea = F20.VEMIT_ND(False{}, a, i, p, w, As, hda, hfa)
  +H = Equal.trans(L, F21A.hkt(va_hl(S1), im, NS), F21A.hkt(va_hl(V), im, NS), F21A.hks(va_hl(S1), Fs.nodes(w), Fs.users(w), Fs.groups(w)),
    Equal.cong(M.Va, L, z => F21A.hkt(va_hl(z), im, NS), S1, V, Equal.sym(M.Va, V, S1, ea)),
    Equal.trans(L, F21A.hkt(va_hl(V), im, NS), F21A.hks(va_hl(V), Fs.nodes(w), Fs.users(w), Fs.groups(w)), F21A.hks(va_hl(S1), Fs.nodes(w), Fs.users(w), Fs.groups(w)), hE,
      Equal.cong(M.Va, L, z => F21A.hks(va_hl(z), Fs.nodes(w), Fs.users(w), Fs.groups(w)), V, S1, ea)))
  r1 = VND(g, i, j, p, w, W, As, At, im, hda, hfa, hm, hT, hU, hG, H, r)
  RR_RWS(S1, V, M.vw(g, M.subkids(M.nget(NS, j)), False{}, W, String.append(p, "/"), M.vemit(False{}, M.nget(NS, j), j, p, W, At)), im, ea, r1)

# a directory pair
def ED.b(+m: Fs.Meta, ks: List<&2, Fs.Kid>, b: Fs.Node, +i: Nat, +j: Nat, +p: String, +w: Fs.World, +W: Fs.World,
    +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>, +xt: List<&2, Fs.Xe>, +ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>,
    +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == F21A.dkx(m, p, Fs.users(w), Fs.groups(w)) : Fs.Meta},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +e: {xents(xs) == xents(xt) : List<&2, Fs.Ent>}, +h: {F19.hrel(hs, ht, im) == True{} : Bool})
    -> RR(M.vemit(False{}, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im):
  match b:
    case Fs.NDir{+m2, kt}:
      -L = List<&2, Fs.Ent>
      +KA = F21A.xk(Fs.EDir{m}, m, p, Fs.users(w), Fs.groups(w))
      +KB = F21A.xk(Fs.EDir{m2}, m2, p, Fs.users(W), Fs.groups(W))
      +e1 = F21A.DIR_ENT(m, m2, p, Fs.users(w), Fs.groups(w), Fs.users(W), Fs.groups(W), hm, hU, hG)
      (Equal.trans(L, Fs.Ent{p, KA} <> xents(xs), Fs.Ent{p, KA} <> xents(xt), Fs.Ent{p, KB} <> xents(xt),
         Equal.cong(L, L, z => Fs.Ent{p, KA} <> z, xents(xs), xents(xt), e),
         Equal.cong(Fs.EKind, L, z => Fs.Ent{p, z} <> xents(xt), KA, KB, Equal.sym(Fs.EKind, KB, KA, e1))),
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
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == F21A.dkx(M.meta_of(a), p, Fs.users(w), Fs.groups(w)) : Fs.Meta},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +e: {xents(xs) == xents(xt) : List<&2, Fs.Ent>}, +h: {F19.hrel(hs, ht, im) == True{} : Bool})
    -> RR(M.vemit(False{}, a, i, p, w, M.Va{xs, hs}), M.vemit(False{}, b, j, p, W, M.Va{xt, ht}), im):
  match a:
    case Fs.NDir{+m, +ks}:
      ED.b(m, ks, b, i, j, p, w, W, xs, hs, xt, ht, im, hdb, hm, hU, hG, e, h)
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
    +hda: {M.is_dir(a) == True{} : Bool}, +hdb: {M.is_dir(b) == True{} : Bool}, +hm: {M.meta_of(b) == F21A.dkx(M.meta_of(a), p, Fs.users(w), Fs.groups(w)) : Fs.Meta},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>}, r: RR(As, At, im))
    -> RR(M.vemit(False{}, a, i, p, w, As), M.vemit(False{}, b, j, p, W, At), im):
  match As, At:
    case M.Va{+xs, +hs}, M.Va{+xt, +ht}:
      match r:
        case (+e, +h):
          ED.a(a, b, i, j, p, w, W, xs, hs, xt, ht, im, hda, hdb, hm, hU, hG, e, h)

# The lockstep walk
# -----------------

def LS.k(b: Bool, +g: Nat, +i: Nat, +j: Nat, +w: Fs.World, +W: Fs.World, +p: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat,
    +hD: {F20.dmk(dp, Fs.nodes(W)) == F21A.dmx(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.Meta>},
    +hT: {F19.tdist(im) == True{} : Bool},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hb: {M.is_dir(M.nget(Fs.nodes(w), i)) == b : Bool},
    +h: {Bool.pick(Bool, b, Bool.and(F18.kd0(j, Fs.nodes(W), A, B, dp, i), F18.krel(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), Fs.nodes(w), Fs.nodes(W), im, dp, A, B)), F18.knd(i, j, Fs.nodes(w), im)) == True{} : Bool},
    +hq: {Bool.pick(Bool, b, Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, M.subkids(M.nget(Fs.nodes(w), i)), M.kids_of(M.nget(Fs.nodes(W), j)), String.append(p, "/"), Fs.nodes(w), Fs.nodes(W), dp, dpp)), True{}) == True{} : Bool},
    +hX: {F21A.hkt(va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As))), im, Fs.nodes(W)) == F21A.hks(va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, As))), Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.EKind>},
    r: RR(As, At, im),
    ih: @+kt: List<&2, Fs.Kid> -> @+hr: {F18.krel(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool}
      -> @+hq2: {F21A.kdp(g, M.subkids(M.nget(Fs.nodes(w), i)), kt, String.append(p, "/"), Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool} -> @+X: M.Va -> @+Y: M.Va
      -> @+hx: {F21A.hkt(va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X)), im, Fs.nodes(W)) == F21A.hks(va_hl(M.vw(g, M.subkids(M.nget(Fs.nodes(w), i)), False{}, w, String.append(p, "/"), X)), Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.EKind>}
      -> @rx: RR(X, Y, im)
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
      +hso = F1.andr(F18.pmem(dp, i, j), F9.ksorted(M.kids_of(bn)), h02)
      +PP = F21A.ppm(dp, dpp, i, j, p)
      +KP = F21A.kdp(g, M.subkids(a), M.kids_of(bn), q, ns, NS, dp, dpp)
      +hpm = F1.andl(PP, KP, hq)
      +hkp = F1.andr(PP, KP, hq)
      +hm = F21A.PPM_EQ(dp, dpp, NS, ns, Fs.users(w), Fs.groups(w), i, j, p, hD, hpm)
      r1 = EMIT_D(a, bn, i, j, p, w, W, As, At, im, hb, hdb, hm, hU, hG, r)
      r2 = ih(M.kids_of(bn), hr, hkp, X, Y, hX, r1)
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
      +hE = F21A.HK_VW(g, M.subkids(a), w, q, X, im, NS, ns, Fs.users(w), Fs.groups(w), hX)
      r1 = EMIT_N(g, i, j, p, w, W, As, At, im, hb, hfa, hm, hT, hU, hG, hE, r)
      RR_RWS(X, M.vw(g, M.subkids(a), False{}, w, q, X), M.vw(g, M.subkids(bn), False{}, W, q, Y), im,
        VW0(g, M.subkids(a), False{}, w, q, X, F20.KO_ND(a, hb)), r1)

# LS: under krel and kdp (the directory pairs' paths), the memory equation
# over the source walk's end (hkt == hks), the pair list's equation (dmk
# == dmx), equal account tables and distinct image targets, related walks
# stay related
def LS(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +w: Fs.World, +W: Fs.World, +pre: String, +As: M.Va, +At: M.Va,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat,
    +hk: {F18.krel(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hP: {F21A.kdp(f, ks, kt, pre, Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool},
    +hK: {F21A.hkt(va_hl(M.vw(f, ks, False{}, w, pre, As)), im, Fs.nodes(W)) == F21A.hks(va_hl(M.vw(f, ks, False{}, w, pre, As)), Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == F21A.dmx(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.Meta>},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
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
      +us = Fs.users(w)
      +gs = Fs.groups(w)
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +P = Bool.pick(Bool, D, Bool.and(F18.kd0(j, NS, A, B, dp, i), F18.krel(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), F18.knd(i, j, ns, im))
      +ha = F1.andl(Bool.and(String.eq(n, n2), P), F18.krel(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +hb = F1.andr(Bool.and(String.eq(n, n2), P), F18.krel(1n+g, rs, rt, ns, NS, im, dp, A, B), hk)
      +en = F1.seqs(n, n2, F1.andl(String.eq(n, n2), P, ha))
      +p = String.append(pre, n)
      +q = String.append(p, "/")
      +KP = Bool.pick(Bool, D, Bool.and(F21A.ppm(dp, dpp, i, j, p), F21A.kdp(g, S, M.kids_of(M.nget(NS, j)), q, ns, NS, dp, dpp)), True{})
      +hpa = F1.andl(KP, F21A.kdp(1n+g, rs, rt, pre, ns, NS, dp, dpp), hP)
      +hpb = F1.andr(KP, F21A.kdp(1n+g, rs, rt, pre, ns, NS, dp, dpp), hP)
      +X = M.vw(g, S, False{}, w, q, M.vemit(False{}, M.nget(ns, i), i, p, w, As))
      +Y = M.vw(g, M.subkids(M.nget(NS, j)), False{}, W, q, M.vemit(False{}, M.nget(NS, j), j, p, W, At))
      +hX = F21A.HK_VW(1n+g, rs, w, pre, X, im, NS, ns, us, gs, hK)
      r1 = LS.k(D, g, i, j, w, W, p, As, At, im, dp, dpp, A, B, hD, hT, hU, hG, {==}, F1.andr(String.eq(n, n2), P, ha), hpa, hX, r,
        +kt2 => +hr => +hq2 => +X2 => +Y2 => +hx => rx => LS(g, S, kt2, w, W, q, X2, Y2, im, dp, dpp, A, B, hr, hq2, hx, hD, hU, hG, hT, rx))
      r3 = LS(1n+g, rs, rt, w, W, pre, X, Y, im, dp, dpp, A, B, hb, hpb, hK, hD, hU, hG, hT, r1)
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
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +A: Nat, +B: Nat,
    +hk: {F18.krel(f, ks, kt, Fs.nodes(w), Fs.nodes(W), im, dp, A, B) == True{} : Bool},
    +hP: {F21A.kdp(f, ks, kt, "", Fs.nodes(w), Fs.nodes(W), dp, dpp) == True{} : Bool},
    +hK: {F21A.hkt(va_hl(M.vw(f, ks, False{}, w, "", M.Va{[], []})), im, Fs.nodes(W)) == F21A.hks(va_hl(M.vw(f, ks, False{}, w, "", M.Va{[], []})), Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.EKind>},
    +hD: {F20.dmk(dp, Fs.nodes(W)) == F21A.dmx(dp, dpp, Fs.nodes(w), Fs.users(w), Fs.groups(w)) : List<&2, Fs.Meta>},
    +hU: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hG: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hT: {F19.tdist(im) == True{} : Bool})
    -> {M.ents(M.va_xs(M.vw(f, ks, False{}, w, "", M.Va{[], []})), []) == M.ents(M.va_xs(M.vw(f, kt, False{}, W, "", M.Va{[], []})), []) : List<&2, Fs.Ent>}:
  LSV.r(M.vw(f, ks, False{}, w, "", M.Va{[], []}), M.vw(f, kt, False{}, W, "", M.Va{[], []}), im,
    LS(f, ks, kt, w, W, "", M.Va{[], []}, M.Va{[], []}, im, dp, dpp, A, B, hk, hP, hK, hD, hU, hG, hT, RR0(im)))
