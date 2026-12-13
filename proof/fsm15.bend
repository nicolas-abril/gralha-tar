# The metadata the extraction sets is the archived one: an owner's name
# looked up again gives its id back (AN: names distinct and not empty,
# ids_ok), a good mode has only permission bits (MOK_MODE), so as root
# xm(..) is the entry's metadata (XM_R); not as root, the same owned by
# the node's own owner (XM_U).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm14.bend as F14
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Owner names
# -----------

def ANF0(n: String, +hn: {String.is_empty(n) == False{} : Bool}) -> {String.eq(n, "") == False{} : Bool}:
  match n:
    case SNil{}:
      Arr.C1.Bool.clash.tf({String.eq(SNil{}, "") == False{} : Bool}, hn)
    case SCon{h, t}:
      {==}

def ANF.c(c2: Bool, c1: Bool, +n2: String, +j2: U32, +t2: List<&2, Fs.Acct>, +u: U32, +n: String,
    +e2: {String.eq(n2, n) == c2 : Bool},
    +ht: {Maybe.is_none(&2, U32, Bool.pick(Maybe<&2, U32>, c2, Some{j2}, M.acct_id(t2, n))) == True{} : Bool},
    ih: @+ht2: {Maybe.is_none(&2, U32, M.acct_id(t2, n)) == True{} : Bool} -> {String.eq(n, M.acct_name(t2, u)) == False{} : Bool})
    -> {String.eq(n, Bool.pick(String, c1, n2, M.acct_name(t2, u))) == False{} : Bool}:
  match c2:
    case True{}:
      Arr.C1.Bool.clash.ft({String.eq(n, Bool.pick(String, c1, n2, M.acct_name(t2, u))) == False{} : Bool}, ht)
    case False{}:
      match c1:
        case True{}:
          F14.SEQ_SYM(n2, n, e2)
        case False{}:
          ih(ht)

# a name not among t's (and not empty) is not the name t gives any id
def ANF(t: List<&2, Fs.Acct>, +u: U32, +n: String, +hn: {String.is_empty(n) == False{} : Bool}, +ht: {Maybe.is_none(&2, U32, M.acct_id(t, n)) == True{} : Bool})
    -> {String.eq(n, M.acct_name(t, u)) == False{} : Bool}:
  match t:
    case Nil{}:
      ANF0(n, hn)
    case Con{Fs.Acct{+n2, +j2}, +t2}:
      ANF.c(String.eq(n2, n), U32.is_eq(j2, u), n2, j2, t2, u, n, {==}, ht, +ht2 => ANF(t2, u, n, hn, ht2))

def AN.c(c: Bool, +n: String, +j: U32, +t: List<&2, Fs.Acct>, +u: U32, +e: {U32.is_eq(j, u) == c : Bool},
    +hF: {String.eq(n, M.acct_name(t, u)) == False{} : Bool}, +ih: {M.own_id(M.acct_id(t, M.acct_name(t, u)), u) == u : U32})
    -> {M.own_id(M.acct_id(Fs.Acct{n, j} <> t, Bool.pick(String, c, n, M.acct_name(t, u))), u) == u : U32}:
  match c:
    case True{}:
      Equal.trans(U32, M.own_id(Bool.pick(Maybe<&2, U32>, String.eq(n, n), Some{j}, M.acct_id(t, n)), u), j, u,
        Equal.cong(Bool, U32, b => M.own_id(Bool.pick(Maybe<&2, U32>, b, Some{j}, M.acct_id(t, n)), u), String.eq(n, n), True{}, F1.seq(n)),
        Nt.ueq(j, u, e))
    case False{}:
      +a = M.acct_name(t, u)
      Equal.trans(U32, M.own_id(Bool.pick(Maybe<&2, U32>, String.eq(n, a), Some{j}, M.acct_id(t, a)), u), M.own_id(M.acct_id(t, a), u), u,
        Equal.cong(Bool, U32, b => M.own_id(Bool.pick(Maybe<&2, U32>, b, Some{j}, M.acct_id(t, a)), u), String.eq(n, a), False{}, hF),
        ih)

# AN: the id of an id's name (or the id itself when it has none)
def AN(us: List<&2, Fs.Acct>, +u: U32, +h: {M.accts_ok(us) == True{} : Bool}) -> {M.own_id(M.acct_id(us, M.acct_name(us, u)), u) == u : U32}:
  match us:
    case Nil{}:
      {==}
    case Con{Fs.Acct{+n, +j}, +t}:
      +A = Bool.and(Bool.not(String.is_empty(n)), M.str_ok(n))
      +B = Bool.and(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t))
      +ha = F1.andl(A, B, h)
      +hb = F1.andr(A, B, h)
      +hn = F1.nott(String.is_empty(n), F1.andl(Bool.not(String.is_empty(n)), M.str_ok(n), ha))
      +ht = F1.andl(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t), hb)
      +hr = F1.andr(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t), hb)
      AN.c(U32.is_eq(j, u), n, j, t, u, {==}, ANF(t, u, n, hn, ht), AN(t, u, hr))

# Metadata
# --------

def MOK_MODE(m: Fs.Meta, +h: {M.meta_ok(m) == True{} : Bool}) -> {U32.is_eq(U32.and(M.m_mode(m), 4095), M.m_mode(m)) == True{} : Bool}:
  match m:
    case Fs.Meta{+md, t, +x, u, g}:
      F1.andl(U32.is_eq(U32.and(md, 4095), md), U32.is_lt(x, 1000000000), h)

def MS_R(m: Fs.Meta, b: Fs.Meta, +uid: U32, +gid: U32, +hm: {U32.is_eq(U32.and(M.m_mode(m), 4095), M.m_mode(m)) == True{} : Bool},
    +hu: {uid == M.m_uid(m) : U32}, +hg: {gid == M.m_gid(m) : U32})
    -> {M.meta_set(b, True{}, True{}, uid, gid, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)) == m : Fs.Meta}:
  match m:
    case Fs.Meta{+md, +t, +x, +u, +g}:
      match b:
        case Fs.Meta{bm, bt, bx, bu, bg}:
          +e1 = Nt.ueq(U32.and(md, 4095), md, hm)
          Equal.trans(Fs.Meta, Fs.Meta{U32.and(md, 4095), t, x, uid, gid}, Fs.Meta{md, t, x, uid, gid}, Fs.Meta{md, t, x, u, g},
            Equal.cong(U32, Fs.Meta, z => Fs.Meta{z, t, x, uid, gid}, U32.and(md, 4095), md, e1),
            Equal.trans(Fs.Meta, Fs.Meta{md, t, x, uid, gid}, Fs.Meta{md, t, x, u, gid}, Fs.Meta{md, t, x, u, g},
              Equal.cong(U32, Fs.Meta, z => Fs.Meta{md, t, x, z, gid}, uid, u, hu),
              Equal.cong(U32, Fs.Meta, z => Fs.Meta{md, t, x, u, z}, gid, g, hg)))

# XM_R: as root, with the entry's owner names, the metadata set is the entry's
def XM_R(+W: Fs.World, +m: Fs.Meta, +b: Fs.Meta, +hr: {M.is_root(W) == True{} : Bool}, +hm: {M.meta_ok(m) == True{} : Bool},
    +hus: {M.accts_ok(Fs.users(W)) == True{} : Bool}, +hgs: {M.accts_ok(Fs.groups(W)) == True{} : Bool})
    -> {F4.xm(W, m, M.acct_name(Fs.users(W), M.m_uid(m)), M.acct_name(Fs.groups(W), M.m_gid(m)), True{}, b) == m : Fs.Meta}:
  +X = M.x_uid(W, M.acct_name(Fs.users(W), M.m_uid(m)), m)
  +Y = M.x_gid(W, M.acct_name(Fs.groups(W), M.m_gid(m)), m)
  Equal.trans(Fs.Meta, M.meta_set(b, M.is_root(W), M.is_root(W), X, Y, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)), M.meta_set(b, True{}, True{}, X, Y, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)), m,
    Equal.cong(Bool, Fs.Meta, z => M.meta_set(b, z, z, X, Y, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)), M.is_root(W), True{}, hr),
    MS_R(m, b, X, Y, MOK_MODE(m, hm), AN(Fs.users(W), M.m_uid(m), hus), AN(Fs.groups(W), M.m_gid(m), hgs)))

def MS_U(m: Fs.Meta, b: Fs.Meta, +uid: U32, +gid: U32, +hm: {U32.is_eq(U32.and(M.m_mode(m), 4095), M.m_mode(m)) == True{} : Bool})
    -> {M.meta_set(b, False{}, False{}, uid, gid, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)) == M.m_own(m, M.m_uid(b), M.m_gid(b)) : Fs.Meta}:
  match m:
    case Fs.Meta{+md, +t, +x, u, g}:
      match b:
        case Fs.Meta{bm, bt, bx, +bu, +bg}:
          Equal.cong(U32, Fs.Meta, z => Fs.Meta{z, t, x, bu, bg}, U32.and(md, 4095), md, Nt.ueq(U32.and(md, 4095), md, hm))

# XM_U: not as root, the metadata set is the entry's, owned as the node was
def XM_U(+W: Fs.World, +m: Fs.Meta, +un: String, +gn: String, +b: Fs.Meta, +hr: {M.is_root(W) == False{} : Bool}, +hm: {M.meta_ok(m) == True{} : Bool})
    -> {F4.xm(W, m, un, gn, True{}, b) == M.m_own(m, M.m_uid(b), M.m_gid(b)) : Fs.Meta}:
  +X = M.x_uid(W, un, m)
  +Y = M.x_gid(W, gn, m)
  Equal.trans(Fs.Meta, M.meta_set(b, M.is_root(W), M.is_root(W), X, Y, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)), M.meta_set(b, False{}, False{}, X, Y, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)), M.m_own(m, M.m_uid(b), M.m_gid(b)),
    Equal.cong(Bool, Fs.Meta, z => M.meta_set(b, z, z, X, Y, True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)), M.is_root(W), False{}, hr),
    MS_U(m, b, X, Y, MOK_MODE(m, hm)))
