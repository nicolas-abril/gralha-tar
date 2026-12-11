# clear(w, roots): the world tar x starts from. CLEAR_W: only the current
# directory changes: its names lose the roots (krms), its metadata gets
# the mtime now (once per root, mrms). CLEAR_ABS: when the current
# directory's names are distinct (kdist, from kids_ok: KOK_KD), no root is
# left in it (rabs).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm11.bend as F11
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# The world after clear
# ---------------------

def nrms(rs: List<&2, String>, n: Fs.Node, +t: U64.U64) -> Fs.Node:
  match rs:
    case Nil{}:
      n
    case Con{+r, rest}:
      nrms(rest, M.n_rmkid(n, t, r), t)

def krms(rs: List<&2, String>, ks: List<&2, Fs.Kid>) -> List<&2, Fs.Kid>:
  match rs:
    case Nil{}:
      ks
    case Con{+r, rest}:
      krms(rest, M.krm(ks, r))

def mrms(rs: List<&2, String>, m: Fs.Meta, +t: U64.U64) -> Fs.Meta:
  match rs:
    case Nil{}:
      m
    case Con{r, rest}:
      mrms(rest, M.m_time(m, t), t)

def NSG(ns: List<&2, Fs.Node>, i: Nat) -> {M.nset(ns, i, M.nget(ns, i)) == ns : List<&2, Fs.Node>}:
  match ns, i:
    case Nil{}, i:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{+h, +t}, 1n+p:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => h <> z, M.nset(t, p, M.nget(t, p)), t, NSG(t, p))

def CLEAR_EQ(rs: List<&2, String>, w: Fs.World, +hc: {Nat.is_lt(Fs.cwd(w), M.nlen(Fs.nodes(w))) == True{} : Bool})
    -> {M.clear_go(rs, w) == M.w_nodes(w, M.nset(Fs.nodes(w), Fs.cwd(w), nrms(rs, M.nget(Fs.nodes(w), Fs.cwd(w)), Fs.now(w)))) : Fs.World}:
  match rs:
    case Nil{}:
      match w:
        case Fs.World{+ns, +rt, +cw, +us, +gs, +u, +g, +k, +t}:
          Equal.sym(Fs.World, Fs.World{M.nset(ns, cw, M.nget(ns, cw)), rt, cw, us, gs, u, g, k, t}, Fs.World{ns, rt, cw, us, gs, u, g, k, t},
            Equal.cong(List<&2, Fs.Node>, Fs.World, z => Fs.World{z, rt, cw, us, gs, u, g, k, t}, M.nset(ns, cw, M.nget(ns, cw)), ns, NSG(ns, cw)))
    case Con{+r, +rest}:
      match w:
        case Fs.World{+ns, +rt, +cw, +us, +gs, +u, +g, +k, +t}:
          +X = M.n_rmkid(M.nget(ns, cw), t, r)
          +ns1 = M.nset(ns, cw, X)
          +hc1 = Equal.trans(Bool, Nat.is_lt(cw, M.nlen(ns1)), Nat.is_lt(cw, M.nlen(ns)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(cw, z), M.nlen(ns1), M.nlen(ns), F1.nlen_set(ns, cw, X)), hc)
          +ih = CLEAR_EQ(rest, Fs.World{ns1, rt, cw, us, gs, u, g, k, t}, hc1)
          +eg = F1.ngs_eq(ns, cw, X, hc)
          +e1 = Equal.cong(Fs.Node, Fs.World, z => Fs.World{M.nset(ns1, cw, nrms(rest, z, t)), rt, cw, us, gs, u, g, k, t}, M.nget(ns1, cw), X, eg)
          +e2 = Equal.cong(List<&2, Fs.Node>, Fs.World, z => Fs.World{z, rt, cw, us, gs, u, g, k, t}, M.nset(ns1, cw, nrms(rest, X, t)), M.nset(ns, cw, nrms(rest, X, t)), F4.NSS(ns, cw, X, nrms(rest, X, t)))
          Equal.trans(Fs.World, M.clear_go(rest, Fs.World{ns1, rt, cw, us, gs, u, g, k, t}), Fs.World{M.nset(ns1, cw, nrms(rest, M.nget(ns1, cw), t)), rt, cw, us, gs, u, g, k, t}, Fs.World{M.nset(ns, cw, nrms(rest, X, t)), rt, cw, us, gs, u, g, k, t}, ih,
            Equal.trans(Fs.World, Fs.World{M.nset(ns1, cw, nrms(rest, M.nget(ns1, cw), t)), rt, cw, us, gs, u, g, k, t}, Fs.World{M.nset(ns1, cw, nrms(rest, X, t)), rt, cw, us, gs, u, g, k, t}, Fs.World{M.nset(ns, cw, nrms(rest, X, t)), rt, cw, us, gs, u, g, k, t}, e1, e2))

def NRMS_DIR(rs: List<&2, String>, +m: Fs.Meta, +ks: List<&2, Fs.Kid>, +t: U64.U64) -> {nrms(rs, Fs.NDir{m, ks}, t) == Fs.NDir{mrms(rs, m, t), krms(rs, ks)} : Fs.Node}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      NRMS_DIR(rest, M.m_time(m, t), M.krm(ks, r), t)

# CLEAR_W: the current directory (a directory) loses the roots' names
def CLEAR_W(+w: Fs.World, +rs: List<&2, String>, +cm: Fs.Meta, +cks: List<&2, Fs.Kid>, +hn: {M.nget(Fs.nodes(w), Fs.cwd(w)) == Fs.NDir{cm, cks} : Fs.Node})
    -> {M.clear(w, rs) == M.w_nodes(w, M.nset(Fs.nodes(w), Fs.cwd(w), Fs.NDir{mrms(rs, cm, Fs.now(w)), krms(rs, cks)})) : Fs.World}:
  +ns = Fs.nodes(w)
  +cw = Fs.cwd(w)
  +t = Fs.now(w)
  Equal.trans(Fs.World, M.clear_go(rs, w), M.w_nodes(w, M.nset(ns, cw, nrms(rs, M.nget(ns, cw), t))), M.w_nodes(w, M.nset(ns, cw, Fs.NDir{mrms(rs, cm, t), krms(rs, cks)})),
    CLEAR_EQ(rs, w, F4.HDL(ns, cw, cm, cks, hn)),
    Equal.cong(Fs.Node, Fs.World, z => M.w_nodes(w, M.nset(ns, cw, z)), nrms(rs, M.nget(ns, cw), t), Fs.NDir{mrms(rs, cm, t), krms(rs, cks)},
      Equal.trans(Fs.Node, nrms(rs, M.nget(ns, cw), t), nrms(rs, Fs.NDir{cm, cks}, t), Fs.NDir{mrms(rs, cm, t), krms(rs, cks)},
        Equal.cong(Fs.Node, Fs.Node, z => nrms(rs, z, t), M.nget(ns, cw), Fs.NDir{cm, cks}, hn), NRMS_DIR(rs, cm, cks, t))))

# Names removed
# -------------

# names distinct
def kdist(ks: List<&2, Fs.Kid>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{Fs.Kid{+n, i}, +t}:
      Bool.and(M.kfresh(t, n), kdist(t))

# every root missing from ks
def rabs(rs: List<&2, String>, +ks: List<&2, Fs.Kid>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, t}:
      Bool.and(Maybe.is_none(&2, Nat, M.kfind(ks, r)), rabs(t, ks))

def KOK_KD(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {M.kids_ok(ks, ns) == True{} : Bool}) -> {kdist(ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      +A = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +B = Bool.and(M.kfresh(t, n), M.kids_ok(t, ns))
      +hb = F1.andr(A, B, h)
      F11.ANDT(M.kfresh(t, n), kdist(t), F1.andl(M.kfresh(t, n), M.kids_ok(t, ns), hb), KOK_KD(t, ns, F1.andr(M.kfresh(t, n), M.kids_ok(t, ns), hb)))

def KFRESH_NONE(ks: List<&2, Fs.Kid>, +n: String, +h: {M.kfresh(ks, n) == True{} : Bool}) -> {M.kfind(ks, n) == None{} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      +hm = F1.nott(String.eq(m, n), F1.andl(Bool.not(String.eq(m, n)), M.kfresh(t, n), h))
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, n), Some{i}, M.kfind(t, n)), M.kfind(t, n), None{},
        Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, Some{i}, M.kfind(t, n)), String.eq(m, n), False{}, hm),
        KFRESH_NONE(t, n, F1.andr(Bool.not(String.eq(m, n)), M.kfresh(t, n), h)))

def KRS.c(b1: Bool, b2: Bool, +m: String, +i: Nat, +t: List<&2, Fs.Kid>, +n: String, +x: String, +e1: {String.eq(m, x) == b1 : Bool},
    +h: {Bool.pick(Maybe<&2, Nat>, b1, Some{i}, M.kfind(t, x)) == None{} : Maybe<&2, Nat>},
    ih: @+hA: {M.kfind(t, x) == None{} : Maybe<&2, Nat>} -> {M.kfind(M.krm(t, n), x) == None{} : Maybe<&2, Nat>})
    -> {M.kfind(Bool.pick(List<&2, Fs.Kid>, b2, t, Fs.Kid{m, i} <> M.krm(t, n)), x) == None{} : Maybe<&2, Nat>}:
  match b1, b2:
    case True{}, b2:
      F11.MCL({M.kfind(Bool.pick(List<&2, Fs.Kid>, b2, t, Fs.Kid{m, i} <> M.krm(t, n)), x) == None{} : Maybe<&2, Nat>}, i, Equal.sym(Maybe<&2, Nat>, Some{i}, None{}, h))
    case False{}, True{}:
      h
    case False{}, False{}:
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, x), Some{i}, M.kfind(M.krm(t, n), x)), M.kfind(M.krm(t, n), x), None{},
        Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, Some{i}, M.kfind(M.krm(t, n), x)), String.eq(m, x), False{}, e1), ih(h))

# removing a name finds nothing new
def KRM_SUB(ks: List<&2, Fs.Kid>, +n: String, +x: String, +h: {M.kfind(ks, x) == None{} : Maybe<&2, Nat>}) -> {M.kfind(M.krm(ks, n), x) == None{} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KRS.c(String.eq(m, x), String.eq(m, n), m, i, t, n, x, {==}, h, +hA => KRM_SUB(t, n, x, hA))

def KRMS_SUB(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +x: String, +h: {M.kfind(ks, x) == None{} : Maybe<&2, Nat>}) -> {M.kfind(krms(rs, ks), x) == None{} : Maybe<&2, Nat>}:
  match rs:
    case Nil{}:
      h
    case Con{+r, +rest}:
      KRMS_SUB(rest, M.krm(ks, r), x, KRM_SUB(ks, r, x, h))

def KRN.c(b: Bool, +m: String, +i: Nat, +t: List<&2, Fs.Kid>, +n: String, +e: {String.eq(m, n) == b : Bool}, +hf: {M.kfresh(t, m) == True{} : Bool},
    ih: @+hA: Bool -> {M.kfind(M.krm(t, n), n) == None{} : Maybe<&2, Nat>})
    -> {M.kfind(Bool.pick(List<&2, Fs.Kid>, b, t, Fs.Kid{m, i} <> M.krm(t, n)), n) == None{} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      +emn = F1.seqs(m, n, e)
      KFRESH_NONE(t, n, Equal.trans(Bool, M.kfresh(t, n), M.kfresh(t, m), True{}, Equal.cong(String, Bool, z => M.kfresh(t, z), n, m, Equal.sym(String, m, n, emn)), hf))
    case False{}:
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, n), Some{i}, M.kfind(M.krm(t, n), n)), M.kfind(M.krm(t, n), n), None{},
        Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{i}, M.kfind(M.krm(t, n), n)), String.eq(m, n), False{}, e), ih(True{}))

# a name removed from distinct names is gone
def KRM_NONE(ks: List<&2, Fs.Kid>, +n: String, +h: {kdist(ks) == True{} : Bool}) -> {M.kfind(M.krm(ks, n), n) == None{} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KRN.c(String.eq(m, n), m, i, t, n, {==}, F1.andl(M.kfresh(t, m), kdist(t), h), +hA => KRM_NONE(t, n, F1.andr(M.kfresh(t, m), kdist(t), h)))

def KFK.c(b: Bool, +m: String, +i: Nat, +t: List<&2, Fs.Kid>, +n: String, +x: String, +h: {Bool.and(Bool.not(String.eq(m, x)), M.kfresh(t, x)) == True{} : Bool},
    ih: @+hA: Bool -> {M.kfresh(M.krm(t, n), x) == True{} : Bool})
    -> {M.kfresh(Bool.pick(List<&2, Fs.Kid>, b, t, Fs.Kid{m, i} <> M.krm(t, n)), x) == True{} : Bool}:
  match b:
    case True{}:
      F1.andr(Bool.not(String.eq(m, x)), M.kfresh(t, x), h)
    case False{}:
      F11.ANDT(Bool.not(String.eq(m, x)), M.kfresh(M.krm(t, n), x), F1.andl(Bool.not(String.eq(m, x)), M.kfresh(t, x), h), ih(True{}))

def KFRESH_KRM(ks: List<&2, Fs.Kid>, +n: String, +x: String, +h: {M.kfresh(ks, x) == True{} : Bool}) -> {M.kfresh(M.krm(ks, n), x) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KFK.c(String.eq(m, n), m, i, t, n, x, h, +hA => KFRESH_KRM(t, n, x, F1.andr(Bool.not(String.eq(m, x)), M.kfresh(t, x), h)))

def KKD.c(b: Bool, +m: String, +i: Nat, +t: List<&2, Fs.Kid>, +n: String, +h: {Bool.and(M.kfresh(t, m), kdist(t)) == True{} : Bool},
    ih: @+hA: Bool -> {kdist(M.krm(t, n)) == True{} : Bool})
    -> {kdist(Bool.pick(List<&2, Fs.Kid>, b, t, Fs.Kid{m, i} <> M.krm(t, n))) == True{} : Bool}:
  match b:
    case True{}:
      F1.andr(M.kfresh(t, m), kdist(t), h)
    case False{}:
      F11.ANDT(M.kfresh(M.krm(t, n), m), kdist(M.krm(t, n)), KFRESH_KRM(t, n, m, F1.andl(M.kfresh(t, m), kdist(t), h)), ih(True{}))

def KRM_KD(ks: List<&2, Fs.Kid>, +n: String, +h: {kdist(ks) == True{} : Bool}) -> {kdist(M.krm(ks, n)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KKD.c(String.eq(m, n), m, i, t, n, h, +hA => KRM_KD(t, n, F1.andr(M.kfresh(t, m), kdist(t), h)))

def ISN(+m: Maybe<&2, Nat>, +h: {m == None{} : Maybe<&2, Nat>}) -> {Maybe.is_none(&2, Nat, m) == True{} : Bool}:
  Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_none(&2, Nat, z), m, None{}, h)

# CLEAR_ABS: no root is left among the current directory's names
def CLEAR_ABS(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {kdist(ks) == True{} : Bool}) -> {rabs(rs, krms(rs, ks)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +K = krms(rest, M.krm(ks, r))
      F11.ANDT(Maybe.is_none(&2, Nat, M.kfind(K, r)), rabs(rest, K), ISN(M.kfind(K, r), KRMS_SUB(rest, M.krm(ks, r), r, KRM_NONE(ks, r, h))), CLEAR_ABS(rest, M.krm(ks, r), KRM_KD(ks, r, h)))
