# The deferred metadata pass (finw, fsm13) at the end of the extraction:
# the image list's kinds survive it (ND_FINW, IMK_NDL), and it gives every
# directory pair its source's metadata (FINW_DMK, as root): the deferred
# list, its annotations ans (Ip{parent, target}) and the pair list dp
# (Ip{source, target}) run in parallel (dja: same targets), each deferred
# entry carries its source directory's metadata and owner names (dfx ==
# dfy), the targets are distinct directories.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm15.bend as F15
import ./fsm17.bend as F17
import ./fsm19.bend as F19
import ./fsm20.bend as F20
import ./fsm21a.bend as F21A
import ./fsm24.bend as F24
import ./fsm29.bend as F29
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

# Kinds
# -----

def ND_FIN1(df: M.Df, an: F13.Ip, +w: Fs.World, +h: {F24.adir(an <> [], Fs.nodes(w)) == True{} : Bool}) -> {F17.ndl(Fs.nodes(F13.fin1(df, an, w))) == F17.ndl(Fs.nodes(w)) : List<&2, Fs.Node>}:
  match df, an:
    case M.Df{cs, +m, +un, +gn}, F13.Ip{p, +i}:
      -L = List<&2, Fs.Node>
      +ns = Fs.nodes(w)
      +n = {Fs.NDir{F4.xm(w, m, un, gn, True{}, M.meta_of(M.nget(ns, i))), M.kids_of(M.nget(ns, i))} : Fs.Node}
      Equal.trans(L, F17.ndl(Fs.nodes(M.w_nodes(w, M.nset(ns, i, n)))), F17.ndl(M.nset(ns, i, n)), F17.ndl(ns),
        Equal.cong(L, L, z => F17.ndl(z), Fs.nodes(M.w_nodes(w, M.nset(ns, i, n))), M.nset(ns, i, n), F24.NWN(w, M.nset(ns, i, n))),
        F17.ND_SET(ns, i, n, F1.andl(M.is_dir(M.nget(ns, i)), True{}, h), {==}))

# ND_FINW: the pass changes no non-directory
def ND_FINW(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, +w: Fs.World, +h: {F24.adir(ans, Fs.nodes(w)) == True{} : Bool})
    -> {F17.ndl(Fs.nodes(F13.finw(dfs, ans, w))) == F17.ndl(Fs.nodes(w)) : List<&2, Fs.Node>}:
  match dfs, ans:
    case Nil{}, y:
      {==}
    case Con{d, t}, Nil{}:
      {==}
    case Con{+d, +t}, Con{F13.Ip{+p, +i}, +r}:
      -L = List<&2, Fs.Node>
      +a = {F13.Ip{p, i} : F13.Ip}
      +w1 = F13.fin1(d, a, w)
      +D = M.is_dir(M.nget(Fs.nodes(w), i))
      +ha = F11.ANDT(D, True{}, F1.andl(D, F24.adir(r, Fs.nodes(w)), h), {==})
      +es = F24.SH_FIN1(d, a, w, ha)
      Equal.trans(L, F17.ndl(Fs.nodes(F13.finw(t, r, w1))), F17.ndl(Fs.nodes(w1)), F17.ndl(Fs.nodes(w)),
        ND_FINW(t, r, w1, F24.ADIR_SH(r, Fs.nodes(w1), Fs.nodes(w), es, F1.andr(D, F24.adir(r, Fs.nodes(w)), h))), ND_FIN1(d, a, w, ha))

# the image list's target kinds only see non-directories
def IMK_NDL(im: List<&2, F13.Ip>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +e: {F17.ndl(NS2) == F17.ndl(NS) : List<&2, Fs.Node>})
    -> {F20.imk(im, NS2) == F20.imk(im, NS) : List<&2, Fs.EKind>}:
  match im:
    case Nil{}:
      {==}
    case Con{F13.Ip{s, +t}, +r}:
      -L = List<&2, Fs.EKind>
      +a = F17.nd(M.nget(NS2, t))
      +b = F17.nd(M.nget(NS, t))
      +eh = Equal.trans(Fs.Node, a, M.nget(F17.ndl(NS2), t), b, Equal.sym(Fs.Node, M.nget(F17.ndl(NS2), t), a, F17.NDG(NS2, t)),
        Equal.trans(Fs.Node, M.nget(F17.ndl(NS2), t), M.nget(F17.ndl(NS), t), b, Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, t), F17.ndl(NS2), F17.ndl(NS), e), F17.NDG(NS, t)))
      Equal.trans(L, M.ekind(a) <> F20.imk(r, NS2), M.ekind(b) <> F20.imk(r, NS2), M.ekind(b) <> F20.imk(r, NS),
        Equal.cong(Fs.Node, L, z => M.ekind(z) <> F20.imk(r, NS2), a, b, eh),
        Equal.cong(L, L, z => M.ekind(b) <> z, F20.imk(r, NS2), F20.imk(r, NS), IMK_NDL(r, NS2, NS, e)))

# Metadata
# --------

# deferred, annotations and pairs: same lengths, same targets
def dja(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, dp: List<&2, F13.Ip>) -> Bool:
  match dfs, ans, dp:
    case Nil{}, Nil{}, Nil{}:
      True{}
    case Nil{}, Nil{}, Con{x, q}:
      False{}
    case Nil{}, Con{a, r}, dp:
      False{}
    case Con{d, t}, Nil{}, dp:
      False{}
    case Con{d, t}, Con{a, r}, Nil{}:
      False{}
    case Con{d, t}, Con{F13.Ip{p, +j}, r}, Con{F13.Ip{i, +j2}, q}:
      Bool.and(Nat.is_eq(j, j2), dja(t, r, q))

# a deferred entry without its path
def dfx(dfs: List<&2, M.Df>) -> List<&2, M.Df>:
  match dfs:
    case Nil{}:
      []
    case Con{M.Df{cs, m, un, gn}, t}:
      M.Df{[], m, un, gn} <> dfx(t)

# what a source directory's entry defers: its entry metadata (the
# nanosecond rule at its path, dkx) and its owners' names
def dfy(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> List<&2, M.Df>:
  match dp, dpp:
    case Con{F13.Ip{+i, j}, q}, Con{+pq, rq}:
      +m = M.meta_of(M.nget(ns, i))
      M.Df{[], F21A.dkx(m, pq, us, gs), M.acct_name(us, M.m_uid(m)), M.acct_name(gs, M.m_gid(m))} <> dfy(q, rq, ns, us, gs)
    case Nil{}, ys:
      []
    case Con{x, q}, Nil{}:
      []

# the pairs' sources have good metadata
def mok(dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>) -> Bool:
  match dp:
    case Nil{}:
      True{}
    case Con{F13.Ip{+i, j}, q}:
      Bool.and(M.meta_ok(M.meta_of(M.nget(ns, i))), mok(q, ns))

def dfhd(xs: List<&2, M.Df>) -> M.Df:
  match xs:
    case Nil{}:
      M.Df{[], M.meta_of(Fs.NFree{}), "", ""}
    case Con{h, t}:
      h

def dftl(xs: List<&2, M.Df>) -> List<&2, M.Df>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def df_m(d: M.Df) -> Fs.Meta:
  match d:
    case M.Df{cs, m, un, gn}:
      m

def df_u(d: M.Df) -> String:
  match d:
    case M.Df{cs, m, un, gn}:
      un

def df_g(d: M.Df) -> String:
  match d:
    case M.Df{cs, m, un, gn}:
      gn

# FINW_OTHER: a node no annotation names is untouched
def FINW_OTHER(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, +w: Fs.World, +j: Nat, +hf: {F19.tfresh(ans, j) == True{} : Bool})
    -> {M.nget(Fs.nodes(F13.finw(dfs, ans, w)), j) == M.nget(Fs.nodes(w), j) : Fs.Node}:
  match dfs, ans:
    case Nil{}, y:
      {==}
    case Con{d, t}, Nil{}:
      {==}
    case Con{M.Df{+cs, +m, +un, +gn}, +t}, Con{F13.Ip{+p, +i}, +r}:
      +ns = Fs.nodes(w)
      +n = {Fs.NDir{F4.xm(w, m, un, gn, True{}, M.meta_of(M.nget(ns, i))), M.kids_of(M.nget(ns, i))} : Fs.Node}
      +w1 = M.w_nodes(w, M.nset(ns, i, n))
      +hne = F1.nott(Nat.is_eq(i, j), F1.andl(Bool.not(Nat.is_eq(i, j)), F19.tfresh(r, j), hf))
      Equal.trans(Fs.Node, M.nget(Fs.nodes(F13.finw(t, r, w1)), j), M.nget(Fs.nodes(w1), j), M.nget(ns, j),
        FINW_OTHER(t, r, w1, j, F1.andr(Bool.not(Nat.is_eq(i, j)), F19.tfresh(r, j), hf)),
        Equal.trans(Fs.Node, M.nget(Fs.nodes(w1), j), M.nget(M.nset(ns, i, n), j), M.nget(ns, j),
          Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, j), Fs.nodes(w1), M.nset(ns, i, n), F24.NWN(w, M.nset(ns, i, n))),
          F1.ngs_ne(ns, i, j, n, hne)))

def dnil(xs: List<&2, M.Df>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

def FD.h(+m: Fs.Meta, +un: String, +gn: String, +j: Nat, +i: Nat, +q: String, +NS: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +u: U32, +g: U32, +k: U32, +t: U64.U64, +ns: List<&2, Fs.Node>,
    +ehd: {M.Df{[], m, un, gn} == M.Df{[], F21A.dkx(M.meta_of(M.nget(ns, i)), q, us, gs), M.acct_name(us, M.m_uid(M.meta_of(M.nget(ns, i)))), M.acct_name(gs, M.m_gid(M.meta_of(M.nget(ns, i))))} : M.Df},
    +hm: {M.meta_ok(M.meta_of(M.nget(ns, i))) == True{} : Bool}, +hr: {U32.is_eq(u, 0) == True{} : Bool},
    +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool})
    -> {F4.xm(Fs.World{NS, rt, c, us, gs, u, g, k, t}, m, un, gn, True{}, M.meta_of(M.nget(NS, j))) == F21A.dkx(M.meta_of(M.nget(ns, i)), q, us, gs) : Fs.Meta}:
  +W = {Fs.World{NS, rt, c, us, gs, u, g, k, t} : Fs.World}
  +b = M.meta_of(M.nget(NS, j))
  +Mi = M.meta_of(M.nget(ns, i))
  +kp = M.ns_keep(String.append(q, "/"), 53, Mi, M.acct_name(us, M.m_uid(Mi)), M.acct_name(gs, M.m_gid(Mi)), "", 0, 0)
  +Mx = F21A.dkx(Mi, q, us, gs)
  +D1 = {M.Df{[], Mx, M.acct_name(us, M.m_uid(Mi)), M.acct_name(gs, M.m_gid(Mi))} : M.Df}
  +D2 = {M.Df{[], Mx, M.acct_name(us, M.m_uid(Mx)), M.acct_name(gs, M.m_gid(Mx))} : M.Df}
  +e12 = Equal.trans(M.Df, D1, M.Df{[], Mx, M.acct_name(us, M.m_uid(Mx)), M.acct_name(gs, M.m_gid(Mi))}, D2,
    Equal.cong(U32, M.Df, z => M.Df{[], Mx, M.acct_name(us, z), M.acct_name(gs, M.m_gid(Mi))}, M.m_uid(Mi), M.m_uid(Mx), Equal.sym(U32, M.m_uid(Mx), M.m_uid(Mi), F29.ZNS_UID(Mi, kp))),
    Equal.cong(U32, M.Df, z => M.Df{[], Mx, M.acct_name(us, M.m_uid(Mx)), M.acct_name(gs, z)}, M.m_gid(Mi), M.m_gid(Mx), Equal.sym(U32, M.m_gid(Mx), M.m_gid(Mi), F29.ZNS_GID(Mi, kp))))
  Equal.trans(Fs.Meta, F4.xm(W, m, un, gn, True{}, b), F4.xm(W, Mx, M.acct_name(us, M.m_uid(Mx)), M.acct_name(gs, M.m_gid(Mx)), True{}, b), Mx,
    Equal.cong(M.Df, Fs.Meta, z => F4.xm(W, df_m(z), df_u(z), df_g(z), True{}, b), M.Df{[], m, un, gn}, D2, Equal.trans(M.Df, M.Df{[], m, un, gn}, D1, D2, ehd, e12)),
    F15.XM_R(W, Mx, b, hr, F29.ZNS_OK(Mi, kp, hm), hus, hgs))

# FINW_DMK: after the pass (as root), each directory pair's target has its
# source's entry metadata at the pair's path
def FINW_DMK(dfs: List<&2, M.Df>, ans: List<&2, F13.Ip>, dp: List<&2, F13.Ip>, dpp: List<&2, String>, +NS: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +u: U32, +g: U32, +k: U32, +t: U64.U64, +ns: List<&2, Fs.Node>,
    +hd: {dja(dfs, ans, dp) == True{} : Bool}, +he: {dfx(dfs) == dfy(dp, dpp, ns, us, gs) : List<&2, M.Df>}, +hT: {F19.tdist(ans) == True{} : Bool},
    +hA: {F24.adir(ans, NS) == True{} : Bool}, +hm: {mok(dp, ns) == True{} : Bool}, +hr: {U32.is_eq(u, 0) == True{} : Bool},
    +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool})
    -> {F20.dmk(dp, Fs.nodes(F13.finw(dfs, ans, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F21A.dmx(dp, dpp, ns, us, gs) : List<&2, Fs.Meta>}:
  match dfs, ans, dp, dpp:
    case Nil{}, Nil{}, Nil{}, dpp:
      {==}
    case Nil{}, Nil{}, Con{x, q}, dpp:
      Arr.C1.Bool.clash.ft({F20.dmk(Con{x, q}, Fs.nodes(F13.finw(Nil{}, Nil{}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F21A.dmx(Con{x, q}, dpp, ns, us, gs) : List<&2, Fs.Meta>}, hd)
    case Nil{}, Con{a, r}, dp, dpp:
      Arr.C1.Bool.clash.ft({F20.dmk(dp, Fs.nodes(F13.finw(Nil{}, Con{a, r}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F21A.dmx(dp, dpp, ns, us, gs) : List<&2, Fs.Meta>}, hd)
    case Con{d, r0}, Nil{}, dp, dpp:
      Arr.C1.Bool.clash.ft({F20.dmk(dp, Fs.nodes(F13.finw(Con{d, r0}, Nil{}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F21A.dmx(dp, dpp, ns, us, gs) : List<&2, Fs.Meta>}, hd)
    case Con{d, r0}, Con{a, r}, Nil{}, dpp:
      {==}
    case Con{+d, +r0}, Con{a, r}, Con{+x, +q}, Nil{}:
      Arr.C1.Bool.clash.ft({F20.dmk(Con{x, q}, Fs.nodes(F13.finw(Con{d, r0}, Con{a, r}, Fs.World{NS, rt, c, us, gs, u, g, k, t}))) == F21A.dmx(Con{x, q}, Nil{}, ns, us, gs) : List<&2, Fs.Meta>},
        Equal.cong(List<&2, M.Df>, Bool, z => dnil(z), dfx(Con{d, r0}), dfy(Con{x, q}, Nil{}, ns, us, gs), he))
    case Con{M.Df{+cs, +m, +un, +gn}, +r0}, Con{F13.Ip{+p, +j}, +r}, Con{F13.Ip{+i, +j2}, +q}, Con{+pq, +rq}:
      -LM = List<&2, Fs.Meta>
      -LD = List<&2, M.Df>
      +W = {Fs.World{NS, rt, c, us, gs, u, g, k, t} : Fs.World}
      +n = {Fs.NDir{F4.xm(W, m, un, gn, True{}, M.meta_of(M.nget(NS, j))), M.kids_of(M.nget(NS, j))} : Fs.Node}
      +NS1 = M.nset(NS, j, n)
      +W1 = {Fs.World{NS1, rt, c, us, gs, u, g, k, t} : Fs.World}
      +NSF = Fs.nodes(F13.finw(r0, r, W1))
      +Mi = M.meta_of(M.nget(ns, i))
      +Mx = F21A.dkx(Mi, pq, us, gs)
      +D = M.is_dir(M.nget(NS, j))
      +hD = F1.andl(D, F24.adir(r, NS), hA)
      +ej = Equal.sym(Nat, j, j2, F11.NEQ_S(j, j2, F1.andl(Nat.is_eq(j, j2), dja(r0, r, q), hd)))
      +es = F24.SH_SET(NS, j, n, F24.SH_DK(M.nget(NS, j), F4.xm(W, m, un, gn, True{}, M.meta_of(M.nget(NS, j))), hD))
      +ehd = Equal.cong(LD, M.Df, z => dfhd(z), dfx(Con{M.Df{cs, m, un, gn}, r0}), dfy(Con{F13.Ip{i, j2}, q}, Con{pq, rq}, ns, us, gs), he)
      +etl = Equal.cong(LD, LD, z => dftl(z), dfx(Con{M.Df{cs, m, un, gn}, r0}), dfy(Con{F13.Ip{i, j2}, q}, Con{pq, rq}, ns, us, gs), he)
      +h1 = Equal.trans(Fs.Node, M.nget(NSF, j2), M.nget(NSF, j), M.nget(NS1, j),
        Equal.cong(Nat, Fs.Node, z => M.nget(NSF, z), j2, j, ej),
        FINW_OTHER(r0, r, W1, j, F1.andl(F19.tfresh(r, j), F19.tdist(r), hT)))
      +h2 = Equal.trans(Fs.Node, M.nget(NSF, j2), M.nget(NS1, j), n, h1, F1.ngs_eq(NS, j, n, F4.ND_LT(NS, j, hD)))
      +eh = Equal.trans(Fs.Meta, M.meta_of(M.nget(NSF, j2)), M.meta_of(n), Mx,
        Equal.cong(Fs.Node, Fs.Meta, z => M.meta_of(z), M.nget(NSF, j2), n, h2),
        FD.h(m, un, gn, j, i, pq, NS, rt, c, us, gs, u, g, k, t, ns, ehd, F1.andl(M.meta_ok(Mi), mok(q, ns), hm), hr, hus, hgs))
      +ih = FINW_DMK(r0, r, q, rq, NS1, rt, c, us, gs, u, g, k, t, ns, F1.andr(Nat.is_eq(j, j2), dja(r0, r, q), hd), etl, F1.andr(F19.tfresh(r, j), F19.tdist(r), hT),
        F24.ADIR_SH(r, NS1, NS, es, F1.andr(D, F24.adir(r, NS), hA)), F1.andr(M.meta_ok(Mi), mok(q, ns), hm), hr, hus, hgs)
      Equal.trans(LM, M.meta_of(M.nget(NSF, j2)) <> F20.dmk(q, NSF), Mx <> F20.dmk(q, NSF), Mx <> F21A.dmx(q, rq, ns, us, gs),
        Equal.cong(Fs.Meta, LM, z => z <> F20.dmk(q, NSF), M.meta_of(M.nget(NSF, j2)), Mx, eh),
        Equal.cong(LM, LM, z => Mx <> z, F20.dmk(q, NSF), F21A.dmx(q, rq, ns, us, gs), ih))
