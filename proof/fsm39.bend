# TAME: the round trip's entries are tame for the extraction. Before each
# entry's x_ent, in the world W the extraction has reached so far:
# - its path cleans to components cs (clean(p) == Some cs);
# - every parent exists as a directory (tres(sinit cs) from cwd is Some
#   directory td: the chain opens them, it makes none);
# - its last name is absent from td (kfind == None: no unlink, a fresh name);
# - a hard link ELink{to}: to cleans to tcs != cs, tcs's parent exists as a
#   directory tq, and tcs's last name in tq is a non-directory non-free node
#   or, only when not root, absent (a link to a device the unprivileged run
#   skipped: linkat then fails ENoEnt and changes nothing).
# Kinds other than links ask nothing more; in particular a device entry of an
# unprivileged run (skipped by x_dev False) is tame by the same rule
# (parents exist, its name is absent).
# Part A: definitions and the step lemmas the SIM/SIMU walks use.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./fsm7.bend as F7
import ./fsm10.bend as F10
import ./fsm16.bend as F16
import ./fsm20.bend as F20
import ./fsm30.bend as F30
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

# Definitions
# -----------

# the last component c is absent from an existing directory mt
def tm_at(mt: Maybe<&2, Nat>, +c: String, +NS: List<&2, Fs.Node>) -> Bool:
  match mt:
    case None{}:
      False{}
    case Some{+d}:
      Bool.and(M.is_dir(M.nget(NS, d)), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, d)), c)))

# a link target's node: a non-directory non-free node, or absent when not root
def tm_tg(mj: Maybe<&2, Nat>, +r: Bool, +NS: List<&2, Fs.Node>) -> Bool:
  match mj:
    case None{}:
      Bool.not(r)
    case Some{+j}:
      Bool.and(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j))))

# a link target's parent directory mt and its last name c
def tm_lt(mt: Maybe<&2, Nat>, +c: String, +r: Bool, +NS: List<&2, Fs.Node>) -> Bool:
  match mt:
    case None{}:
      False{}
    case Some{+q}:
      Bool.and(M.is_dir(M.nget(NS, q)), tm_tg(M.kfind(M.kids_of(M.nget(NS, q)), c), r, NS))

# a link's cleaned target (the entry's own components cs)
def tm_lk(m: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +W: Fs.World) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+tcs}:
      Bool.and(Bool.not(M.seq(tcs, cs)), tm_lt(F16.tres(M.sinit(tcs), Fs.nodes(W), Fs.cwd(W)), M.slast(tcs), M.is_root(W), Fs.nodes(W)))

def tm_k(k: Fs.EKind, +cs: List<&2, String>, +W: Fs.World) -> Bool:
  match k:
    case Fs.EReg{m, d}:
      True{}
    case Fs.EDir{m}:
      True{}
    case Fs.ESym{m, t}:
      True{}
    case Fs.EFifo{m}:
      True{}
    case Fs.EDev{m, b, x, y}:
      True{}
    case Fs.ELink{+to}:
      tm_lk(M.clean(to), cs, W)

def tm_cl(m: Maybe<&2, List<&2, String>>, +k: Fs.EKind, +W: Fs.World) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+cs}:
      Bool.and(tm_at(F16.tres(M.sinit(cs), Fs.nodes(W), Fs.cwd(W)), M.slast(cs), Fs.nodes(W)), tm_k(k, cs, W))

# one entry, in the world W reached before it
def tame_e(x: Fs.Xe, +W: Fs.World) -> Bool:
  match x:
    case Fs.Xe{Fs.Ent{+p, +k}, un, gn}:
      tm_cl(M.clean(p), k, W)

# every entry, each checked in the world x_all has reached before it
def tame_all(xs: List<&2, Fs.Xe>, +st: M.Xs) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, t}:
      Bool.and(tame_e(x, F6.xw(st)), tame_all(t, M.x_ent(x, st)))

# fs_apply(xs, w)'s run is tame (fs_apply starts at Xs{Ps{w, []}, []})
def tame(xs: List<&2, Fs.Xe>, +w: Fs.World) -> Bool:
  tame_all(xs, M.Xs{M.Ps{w, []}, []})

# a walk accumulator's entries (last first), extracted from X0
def ta(V: M.Va, +X0: M.Xs) -> Bool:
  tame_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0)

# Appending one entry
# -------------------

def AT1(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ANDA(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def TA_APP(a: List<&2, Fs.Xe>, +x: Fs.Xe, +st: M.Xs)
    -> {tame_all(List.append(&2, Fs.Xe, a, [x]), st) == Bool.and(tame_all(a, st), tame_e(x, F6.xw(M.x_all(a, st)))) : Bool}:
  match a:
    case Nil{}:
      AT1(tame_e(x, F6.xw(st)))
    case Con{+h, +t}:
      +E = tame_e(h, F6.xw(st))
      +s2 = M.x_ent(h, st)
      Equal.trans(Bool, Bool.and(E, tame_all(List.append(&2, Fs.Xe, t, [x]), s2)), Bool.and(E, Bool.and(tame_all(t, s2), tame_e(x, F6.xw(M.x_all(t, s2))))),
        Bool.and(Bool.and(E, tame_all(t, s2)), tame_e(x, F6.xw(M.x_all(t, s2)))),
        Equal.cong(Bool, Bool, z => Bool.and(E, z), tame_all(List.append(&2, Fs.Xe, t, [x]), s2), Bool.and(tame_all(t, s2), tame_e(x, F6.xw(M.x_all(t, s2)))), TA_APP(t, x, s2)),
        ANDA(E, tame_all(t, s2), tame_e(x, F6.xw(M.x_all(t, s2)))))

# the walk pushed x: the tame check gains x's, in the world before it
def TA_SNOC(+x: Fs.Xe, +xs: List<&2, Fs.Xe>, +st: M.Xs)
    -> {tame_all(List.reverse(&2, Fs.Xe, x <> xs), st) == Bool.and(tame_all(List.reverse(&2, Fs.Xe, xs), st), tame_e(x, F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), st)))) : Bool}:
  Equal.trans(Bool, tame_all(List.reverse.go(&2, Fs.Xe, xs, [x]), st), tame_all(List.append(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs), [x]), st),
    Bool.and(tame_all(List.reverse(&2, Fs.Xe, xs), st), tame_e(x, F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), st)))),
    Equal.cong(List<&2, Fs.Xe>, Bool, z => tame_all(z, st), List.reverse.go(&2, Fs.Xe, xs, [x]), List.append(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs), [x]), F10.RGA(xs, [x])),
    TA_APP(List.reverse(&2, Fs.Xe, xs), x, st))

# a tame entry pushed leaves ta unchanged
def TA_PUSH(+V: M.Va, +x: Fs.Xe, +xs: List<&2, Fs.Xe>, +X0: M.Xs, +W: Fs.World,
    +ev: {M.va_xs(V) == x <> xs : List<&2, Fs.Xe>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == W : Fs.World},
    +ht: {tame_e(x, W) == True{} : Bool})
    -> {ta(V, X0) == tame_all(List.reverse(&2, Fs.Xe, xs), X0) : Bool}:
  +T = tame_all(List.reverse(&2, Fs.Xe, xs), X0)
  +S = F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0))
  Equal.trans(Bool, tame_all(List.reverse(&2, Fs.Xe, M.va_xs(V)), X0), tame_all(List.reverse(&2, Fs.Xe, x <> xs), X0), T,
    Equal.cong(List<&2, Fs.Xe>, Bool, z => tame_all(List.reverse(&2, Fs.Xe, z), X0), M.va_xs(V), x <> xs, ev),
    Equal.trans(Bool, tame_all(List.reverse(&2, Fs.Xe, x <> xs), X0), Bool.and(T, tame_e(x, S)), T, TA_SNOC(x, xs, X0),
      Equal.trans(Bool, Bool.and(T, tame_e(x, S)), Bool.and(T, tame_e(x, W)), T,
        Equal.cong(Fs.World, Bool, z => Bool.and(T, tame_e(x, z)), S, W, hw),
        Equal.trans(Bool, Bool.and(T, tame_e(x, W)), Bool.and(T, True{}), T,
          Equal.cong(Bool, Bool, z => Bool.and(T, z), tame_e(x, W), True{}, ht), AT1(T)))))

# One entry's facts
# -----------------

# an entry at p (cleaning to cs ++ [n]) whose parent td exists and lacks n
def TE_CORE(+p: String, +k: Fs.EKind, +un: String, +gn: String, +cs: List<&2, String>, +n: String,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hkk: {tm_k(k, M.sapp(cs, [n]), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}) == True{} : Bool})
    -> {tame_e(Fs.Xe{Fs.Ent{p, k}, un, gn}, Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}) == True{} : Bool}:
  -L = List<&2, String>
  -MN = Maybe<&2, Nat>
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +S = M.sapp(cs, [n])
  +TK = tm_k(k, S, W)
  +e0 = Equal.cong(Maybe<&2, L>, Bool, z => tm_cl(z, k, W), M.clean(p), Some{S}, hp)
  +e1 = Equal.cong(L, Bool, z => Bool.and(tm_at(F16.tres(z, NS, c0), M.slast(S), NS), TK), M.sinit(S), cs, F7.SINIT_SNOC(cs, n))
  +e2 = Equal.cong(String, Bool, z => Bool.and(tm_at(F16.tres(cs, NS, c0), z, NS), TK), M.slast(S), n, F7.SLAST_SNOC(cs, n))
  +e3 = Equal.cong(MN, Bool, z => Bool.and(tm_at(z, n, NS), TK), F16.tres(cs, NS, c0), Some{td}, htr)
  +e4 = Equal.cong(Fs.Node, Bool, z => Bool.and(Bool.and(M.is_dir(z), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(z), n))), TK), M.nget(NS, td), Fs.NDir{dm, K}, htd)
  +e5 = Equal.cong(MN, Bool, z => Bool.and(Bool.and(True{}, Maybe.is_none(&2, Nat, z)), TK), M.kfind(K, n), None{}, hk)
  Equal.trans(Bool, tm_cl(M.clean(p), k, W), tm_cl(Some{S}, k, W), True{}, e0,
    Equal.trans(Bool, Bool.and(tm_at(F16.tres(M.sinit(S), NS, c0), M.slast(S), NS), TK), Bool.and(tm_at(F16.tres(cs, NS, c0), M.slast(S), NS), TK), True{}, e1,
      Equal.trans(Bool, Bool.and(tm_at(F16.tres(cs, NS, c0), M.slast(S), NS), TK), Bool.and(tm_at(F16.tres(cs, NS, c0), n, NS), TK), True{}, e2,
        Equal.trans(Bool, Bool.and(tm_at(F16.tres(cs, NS, c0), n, NS), TK), Bool.and(tm_at(Some{td}, n, NS), TK), True{}, e3,
          Equal.trans(Bool, Bool.and(Bool.and(M.is_dir(M.nget(NS, td)), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, td)), n))), TK),
            Bool.and(Bool.and(True{}, Maybe.is_none(&2, Nat, M.kfind(K, n))), TK), True{}, e4,
            Equal.trans(Bool, Bool.and(Bool.and(True{}, Maybe.is_none(&2, Nat, M.kfind(K, n))), TK), TK, True{}, e5, hkk))))))

# a first visit of a non-directory: its kind is no link
def TMK_ND(o: Fs.Node, +S: List<&2, String>, +W: Fs.World, +p: String, +un: String, +gn: String,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool})
    -> {tm_k(M.kx(M.ekind(o), p, un, gn), S, W) == True{} : Bool}:
  match o:
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({tm_k(M.kx(M.ekind(Fs.NDir{m, ks}), p, un, gn), S, W) == True{} : Bool}, hd)
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({tm_k(M.kx(M.ekind(Fs.NFree{}), p, un, gn), S, W) == True{} : Bool}, hfr)

# a link whose target's parent tq exists: the target's last name mj there
def TMK_LT(+q: String, +S: List<&2, String>, +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +eu: U32, +eg: U32, +um: U32, +tn: U64.U64, +tcs: List<&2, String>, +tq: Nat,
    +ec: {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, S) == False{} : Bool},
    +et: {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>}, +hdq: {M.is_dir(M.nget(NS, tq)) == True{} : Bool},
    +hg: {tm_tg(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), U32.is_eq(eu, 0), NS) == True{} : Bool})
    -> {tm_k(Fs.ELink{q}, S, Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}) == True{} : Bool}:
  -L = List<&2, String>
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +R = U32.is_eq(eu, 0)
  +G = tm_tg(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), R, NS)
  +LQ = tm_lt(F16.tres(M.sinit(tcs), NS, c0), M.slast(tcs), R, NS)
  Equal.trans(Bool, tm_lk(M.clean(q), S, W), tm_lk(Some{tcs}, S, W), True{},
    Equal.cong(Maybe<&2, L>, Bool, z => tm_lk(z, S, W), M.clean(q), Some{tcs}, ec),
    Equal.trans(Bool, Bool.and(Bool.not(M.seq(tcs, S)), LQ), Bool.and(Bool.not(False{}), LQ), True{},
      Equal.cong(Bool, Bool, z => Bool.and(Bool.not(z), LQ), M.seq(tcs, S), False{}, hne),
      Equal.trans(Bool, LQ, tm_lt(Some{tq}, M.slast(tcs), R, NS), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => tm_lt(z, M.slast(tcs), R, NS), F16.tres(M.sinit(tcs), NS, c0), Some{tq}, et),
        Equal.trans(Bool, Bool.and(M.is_dir(M.nget(NS, tq)), G), Bool.and(True{}, G), True{},
          Equal.cong(Bool, Bool, z => Bool.and(z, G), M.is_dir(M.nget(NS, tq)), True{}, hdq), hg))))

# the target exists: a non-directory non-free node j
def TG_SOME(+mj: Maybe<&2, Nat>, +j: Nat, +r: Bool, +NS: List<&2, Fs.Node>, +hkq: {mj == Some{j} : Maybe<&2, Nat>},
    +hjd: {M.is_dir(M.nget(NS, j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(NS, j)) == False{} : Bool})
    -> {tm_tg(mj, r, NS) == True{} : Bool}:
  Equal.trans(Bool, tm_tg(mj, r, NS), tm_tg(Some{j}, r, NS), True{},
    Equal.cong(Maybe<&2, Nat>, Bool, z => tm_tg(z, r, NS), mj, Some{j}, hkq),
    Equal.trans(Bool, Bool.and(Bool.not(M.is_dir(M.nget(NS, j))), Bool.not(M.is_free(M.nget(NS, j)))), Bool.and(Bool.not(False{}), Bool.not(M.is_free(M.nget(NS, j)))), True{},
      Equal.cong(Bool, Bool, z => Bool.and(Bool.not(z), Bool.not(M.is_free(M.nget(NS, j)))), M.is_dir(M.nget(NS, j)), False{}, hjd),
      Equal.cong(Bool, Bool, z => Bool.not(z), M.is_free(M.nget(NS, j)), False{}, hjf)))

# the target is absent, not root (a link to a device the run skipped)
def TG_NONE(+mj: Maybe<&2, Nat>, +r: Bool, +NS: List<&2, Fs.Node>, +hkq: {mj == None{} : Maybe<&2, Nat>}, +hr: {r == False{} : Bool})
    -> {tm_tg(mj, r, NS) == True{} : Bool}:
  Equal.trans(Bool, tm_tg(mj, r, NS), tm_tg(None{}, r, NS), True{},
    Equal.cong(Maybe<&2, Nat>, Bool, z => tm_tg(z, r, NS), mj, None{}, hkq),
    Equal.cong(Bool, Bool, z => Bool.not(z), r, False{}, hr))

# SIM's link facts (F30.LKD) give a tame link (the path check by F30.LNE.c)
def TMK_LKD(+q: String, +cs: List<&2, String>, +n: String, +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +eu: U32, +eg: U32, +um: U32, +tn: U64.U64, +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>, +tcs: List<&2, String>, +tq: Nat, +j: Nat,
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +ec: {M.clean(q) == Some{tcs} : Maybe<&2, List<&2, String>>},
    +et: {F16.tres(M.sinit(tcs), NS, c0) == Some{tq} : Maybe<&2, Nat>}, +hdq: {M.is_dir(M.nget(NS, tq)) == True{} : Bool},
    +hkq: {M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)) == Some{j} : Maybe<&2, Nat>},
    +hjd: {M.is_dir(M.nget(NS, j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(NS, j)) == False{} : Bool})
    -> {tm_k(Fs.ELink{q}, M.sapp(cs, [n]), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}) == True{} : Bool}:
  +S = M.sapp(cs, [n])
  +hne = F30.LNE.c(M.seq(tcs, S), tcs, cs, n, NS, c0, td, tq, j, dm, K, {==}, htr, et, htd, hkq, hk)
  TMK_LT(q, S, NS, r, c0, us, gs, eu, eg, um, tn, tcs, tq, ec, hne, et, hdq,
    TG_SOME(M.kfind(M.kids_of(M.nget(NS, tq)), M.slast(tcs)), j, U32.is_eq(eu, 0), NS, hkq, hjd, hjf))

# Steps of the walk (the source side: what vemit pushes)
# --------------------------------------------------------

# a first visit of a non-directory o at p
def TA_ND(+o: Fs.Node, +w: Fs.World, +i: Nat, +p: String, +cs: List<&2, String>, +n: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>},
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World})
    -> {ta(M.vemit(False{}, o, i, p, w, M.Va{xs, hl}), X0) == tame_all(List.reverse(&2, Fs.Xe, xs), X0) : Bool}:
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +m = M.meta_of(o)
  +un = M.acct_name(Fs.users(w), M.m_uid(m))
  +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
  +X = M.xe(w, p, M.ekind(o), m)
  +V = M.vemit(False{}, o, i, p, w, M.Va{xs, hl})
  +V1 = M.v_nd(False{}, w, M.ekind(o), m, i, p, M.Va{xs, hl})
  +ev = Equal.trans(List<&2, Fs.Xe>, M.va_xs(V), M.va_xs(V1), X <> xs,
    Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), V, V1, F20.VEMIT_ND(False{}, o, i, p, w, M.Va{xs, hl}, hd, hfr)),
    Equal.cong(Maybe<&2, String>, List<&2, Fs.Xe>, z => M.va_xs(M.v_seen(z, False{}, w, M.ekind(o), m, i, p, M.nlink(Fs.nodes(w), i), xs, hl)), M.hfind(hl, i), None{}, hf))
  +ht = TE_CORE(p, M.kx(M.ekind(o), p, un, gn), un, gn, cs, n, NS, r, c0, us, gs, eu, eg, um, tn, td, dm, K, hp, htr, htd, hk,
    TMK_ND(o, M.sapp(cs, [n]), W, p, un, gn, hd, hfr))
  TA_PUSH(V, X, xs, X0, W, ev, hw, ht)

# a non-directory o seen before at q: a link (hkk: its target is tame)
def TA_LK(+o: Fs.Node, +w: Fs.World, +i: Nat, +q: String, +p: String, +cs: List<&2, String>, +n: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hd: {M.is_dir(o) == False{} : Bool}, +hfr: {M.is_free(o) == False{} : Bool}, +hf: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>},
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hkk: {tm_k(Fs.ELink{q}, M.sapp(cs, [n]), Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}) == True{} : Bool},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World})
    -> {ta(M.vemit(False{}, o, i, p, w, M.Va{xs, hl}), X0) == tame_all(List.reverse(&2, Fs.Xe, xs), X0) : Bool}:
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +m = M.meta_of(o)
  +un = M.acct_name(Fs.users(w), M.m_uid(m))
  +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
  +X = M.xe(w, p, Fs.ELink{q}, m)
  +V = M.vemit(False{}, o, i, p, w, M.Va{xs, hl})
  +V1 = M.v_nd(False{}, w, M.ekind(o), m, i, p, M.Va{xs, hl})
  +ev = Equal.trans(List<&2, Fs.Xe>, M.va_xs(V), M.va_xs(V1), X <> xs,
    Equal.cong(M.Va, List<&2, Fs.Xe>, z => M.va_xs(z), V, V1, F20.VEMIT_ND(False{}, o, i, p, w, M.Va{xs, hl}, hd, hfr)),
    Equal.cong(Maybe<&2, String>, List<&2, Fs.Xe>, z => M.va_xs(M.v_seen(z, False{}, w, M.ekind(o), m, i, p, M.nlink(Fs.nodes(w), i), xs, hl)), M.hfind(hl, i), Some{q}, hf))
  +ht = TE_CORE(p, Fs.ELink{q}, un, gn, cs, n, NS, r, c0, us, gs, eu, eg, um, tn, td, dm, K, hp, htr, htd, hk, hkk)
  TA_PUSH(V, X, xs, X0, W, ev, hw, ht)

# a directory (node NDir{m, sks}) at p
def TA_DIR(+w: Fs.World, +i: Nat, +m: Fs.Meta, +sks: List<&2, Fs.Kid>, +p: String, +cs: List<&2, String>, +n: String, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +X0: M.Xs,
    +NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +dm: Fs.Meta, +K: List<&2, Fs.Kid>,
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, sks} : Fs.Node},
    +hp: {M.clean(p) == Some{M.sapp(cs, [n])} : Maybe<&2, List<&2, String>>},
    +htr: {F16.tres(cs, NS, c0) == Some{td} : Maybe<&2, Nat>}, +htd: {M.nget(NS, td) == Fs.NDir{dm, K} : Fs.Node},
    +hk: {M.kfind(K, n) == None{} : Maybe<&2, Nat>},
    +hw: {F6.xw(M.x_all(List.reverse(&2, Fs.Xe, xs), X0)) == Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World})
    -> {ta(M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}), X0) == tame_all(List.reverse(&2, Fs.Xe, xs), X0) : Bool}:
  +W = {Fs.World{NS, r, c0, us, gs, eu, eg, um, tn} : Fs.World}
  +un = M.acct_name(Fs.users(w), M.m_uid(m))
  +gn = M.acct_name(Fs.groups(w), M.m_gid(m))
  +X = M.xe(w, p, Fs.EDir{m}, m)
  +V = M.vemit(False{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl})
  +ev = Equal.cong(Fs.Node, List<&2, Fs.Xe>, z => M.va_xs(M.vemit(False{}, z, i, p, w, M.Va{xs, hl})), M.nget(Fs.nodes(w), i), Fs.NDir{m, sks}, hn)
  +ht = TE_CORE(p, M.kx(Fs.EDir{m}, p, un, gn), un, gn, cs, n, NS, r, c0, us, gs, eu, eg, um, tn, td, dm, K, hp, htr, htd, hk, {==})
  TA_PUSH(V, X, xs, X0, W, ev, hw, ht)
