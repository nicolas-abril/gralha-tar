# HDIST: under rt_ok, the paths in the hard-link memory of the roots' walk
# (cd=False, from Va{[], []}) are distinct (F22.hdist), as LSU_VIEW's hH
# needs. Route: every memory entry Hl{j, q, _} has a path q that resolves
# from cwd to j (rq: clean, then tres of its parent components, then the
# last name looked up), and an entry is pushed only for an inode the memory
# lacks (hfind None); equal paths would resolve to equal inodes, so a new
# path is fresh (HFR). The walk carries, per kid list at prefix pre ~ cs,
# that every kid Kid{n, i} is a good name found as i in the directory cs
# resolves to (kin over td(cs)); a directory child keeps it (TRES_SNOC,
# kids_ok, ksort a permutation).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm7.bend as F7
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm16.bend as F16
import ./fsm21.bend as F21
import ./fsm22.bend as F22
import ./fsm23.bend as F23
import ../../bend2-libs/proof-kit/array.bend as Arr

# Resolved paths
# --------------

# the kids of the directory a computed path reaches ([] if none)
def tdm(m: Maybe<&2, Nat>, +ns: List<&2, Fs.Node>) -> List<&2, Fs.Kid>:
  match m:
    case None{}:
      []
    case Some{+d}:
      M.kids_of(M.nget(ns, d))

def td(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +cw: Nat) -> List<&2, Fs.Kid>:
  tdm(F16.tres(cs, ns, cw), ns)

def rqc(m: Maybe<&2, List<&2, String>>, +ns: List<&2, Fs.Node>, +cw: Nat) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+X}:
      M.kfind(td(M.sinit(X), ns, cw), M.slast(X))

# what a path names from cw (its parent components through directories)
def rq(p: String, +ns: List<&2, Fs.Node>, +cw: Nat) -> Maybe<&2, Nat>:
  rqc(M.clean(p), ns, cw)

# every kid a good name found as itself in K
def kin1(k: Fs.Kid, +K: List<&2, Fs.Kid>) -> Bool:
  match k:
    case Fs.Kid{+n, +i}:
      Bool.and(M.cname_ok(n), F13.meq(M.kfind(K, n), i))

def kin(ks: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, t}:
      Bool.and(kin1(k, K), kin(t, K))

# the memory: each path names its inode, and is distinct from the older ones
def hinv(hl: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +cw: Nat) -> Bool:
  match hl:
    case Nil{}:
      True{}
    case Con{M.Hl{+j, +q, l}, +t}:
      Bool.and(Bool.and(F13.meq(rq(q, ns, cw), j), F22.hfresh(t, q)), hinv(t, ns, cw))

def HINV_HD(hl: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +cw: Nat, +h: {hinv(hl, ns, cw) == True{} : Bool}) -> {F22.hdist(hl) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +q, +l}, +t}:
      +A = Bool.and(F13.meq(rq(q, ns, cw), j), F22.hfresh(t, q))
      F11.ANDT(F22.hfresh(t, q), F22.hdist(t),
        F1.andr(F13.meq(rq(q, ns, cw), j), F22.hfresh(t, q), F1.andl(A, hinv(t, ns, cw), h)),
        HINV_HD(t, ns, cw, F1.andr(A, hinv(t, ns, cw), h)))

# Lists of kids
# -------------

def KIN_CONS(xs: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +n: String, +i: Nat, +hf: {M.kfresh(xs, n) == True{} : Bool}, +h: {kin(xs, K) == True{} : Bool})
    -> {kin(xs, Fs.Kid{n, i} <> K) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +j}, +t}:
      +K2 = {Fs.Kid{n, i} <> K : List<&2, Fs.Kid>}
      +A = F13.meq(M.kfind(K, m), j)
      +h1 = F1.andl(Bool.and(M.cname_ok(m), A), kin(t, K), h)
      +hne = F1.nott(String.eq(m, n), F1.andl(Bool.not(String.eq(m, n)), M.kfresh(t, n), hf))
      +hne2 = F14.SEQ_SYM(m, n, hne)
      +hm2 = Equal.trans(Bool, F13.meq(Bool.pick(Maybe<&2, Nat>, String.eq(n, m), Some{i}, M.kfind(K, m)), j), A, True{},
        Equal.cong(Bool, Bool, z => F13.meq(Bool.pick(Maybe<&2, Nat>, z, Some{i}, M.kfind(K, m)), j), String.eq(n, m), False{}, hne2),
        F1.andr(M.cname_ok(m), A, h1))
      F11.ANDT(kin1(Fs.Kid{m, j}, K2), kin(t, K2),
        F11.ANDT(M.cname_ok(m), F13.meq(M.kfind(K2, m), j), F1.andl(M.cname_ok(m), A, h1), hm2),
        KIN_CONS(t, K, n, i, F1.andr(Bool.not(String.eq(m, n)), M.kfresh(t, n), hf), F1.andr(kin1(Fs.Kid{m, j}, K), kin(t, K), h)))

# a directory's good, distinct names are each found as themselves
def KIN_SELF(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {M.kids_ok(ks, ns) == True{} : Bool}) -> {kin(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      +K = {Fs.Kid{n, i} <> t : List<&2, Fs.Kid>}
      +A = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +B = Bool.and(M.kfresh(t, n), M.kids_ok(t, ns))
      +hA = F1.andl(A, B, h)
      +hB = F1.andr(A, B, h)
      +hm = Equal.trans(Bool, F13.meq(Bool.pick(Maybe<&2, Nat>, String.eq(n, n), Some{i}, M.kfind(t, n)), i), F13.meq(Some{i}, i), True{},
        Equal.cong(Bool, Bool, z => F13.meq(Bool.pick(Maybe<&2, Nat>, z, Some{i}, M.kfind(t, n)), i), String.eq(n, n), True{}, F1.seq(n)),
        F11.NEQ_R(i))
      F11.ANDT(kin1(Fs.Kid{n, i}, K), kin(t, K),
        F11.ANDT(M.cname_ok(n), F13.meq(M.kfind(K, n), i), F1.andl(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))), hA), hm),
        KIN_CONS(t, t, n, i, F1.andl(M.kfresh(t, n), M.kids_ok(t, ns), hB), KIN_SELF(t, ns, F1.andr(M.kfresh(t, n), M.kids_ok(t, ns), hB))))

def KK.c(c: Bool, +k: Fs.Kid, +x: Fs.Kid, +t: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +hk: {kin1(k, K) == True{} : Bool},
    +h: {kin(x <> t, K) == True{} : Bool}, +ih: {kin(M.kins(k, t), K) == True{} : Bool})
    -> {kin(Bool.pick(List<&2, Fs.Kid>, c, k <> (x <> t), x <> M.kins(k, t)), K) == True{} : Bool}:
  match c:
    case True{}:
      F11.ANDT(kin1(k, K), kin(x <> t, K), hk, h)
    case False{}:
      F11.ANDT(kin1(x, K), kin(M.kins(k, t), K), F1.andl(kin1(x, K), kin(t, K), h), ih)

def KIN_KINS(+k: Fs.Kid, xs: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +hk: {kin1(k, K) == True{} : Bool}, +h: {kin(xs, K) == True{} : Bool})
    -> {kin(M.kins(k, xs), K) == True{} : Bool}:
  match xs:
    case Nil{}:
      F11.ANDT(kin1(k, K), True{}, hk, {==})
    case Con{+x, +t}:
      KK.c(M.sle(M.kname(k), M.kname(x)), k, x, t, K, hk, h, KIN_KINS(k, t, K, hk, F1.andr(kin1(x, K), kin(t, K), h)))

def KIN_KSORT(xs: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +h: {kin(xs, K) == True{} : Bool}) -> {kin(M.ksort(xs), K) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      KIN_KINS(k, M.ksort(t), K, F1.andl(kin1(k, K), kin(t, K), h), KIN_KSORT(t, K, F1.andr(kin1(k, K), kin(t, K), h)))

# Paths one level down
# --------------------

def TS.c(b: Bool, +X: Maybe<&2, Nat>, +Y: Maybe<&2, Nat>, +e: Nat, +i: Nat, +ht: {Bool.pick(Maybe<&2, Nat>, b, X, None{}) == Some{e} : Maybe<&2, Nat>},
    ih: @+hx: {X == Some{e} : Maybe<&2, Nat>} -> {Y == Some{i} : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, b, Y, None{}) == Some{i} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      ih(ht)
    case False{}:
      F11.MCL({None{} == Some{i} : Maybe<&2, Nat>}, e, ht)

# TRES_SNOC: a path to e and a good directory name n in e: the path to n
def TRES_SNOC(cs: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat, +e: Nat, +n: String, +i: Nat, +ht: {F16.tres(cs, ns, d) == Some{e} : Maybe<&2, Nat>},
    +hk: {M.kfind(M.kids_of(M.nget(ns, e)), n) == Some{i} : Maybe<&2, Nat>}, +hc: {M.cname_ok(n) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, i)) == True{} : Bool})
    -> {F16.tres(M.sapp(cs, [n]), ns, d) == Some{i} : Maybe<&2, Nat>}:
  match cs:
    case Nil{}:
      -R = Maybe<&2, Nat>
      +K = M.kfind(M.kids_of(M.nget(ns, d)), n)
      +hK = Equal.trans(R, K, M.kfind(M.kids_of(M.nget(ns, e)), n), Some{i},
        Equal.cong(Nat, R, z => M.kfind(M.kids_of(M.nget(ns, z)), n), d, e, F16.SOME_INJ(d, e, ht)), hk)
      Equal.trans(R, F16.tres([n], ns, d), Bool.pick(R, Bool.and(M.cname_ok(n), M.is_dir(M.nget(ns, i))), Some{i}, None{}), Some{i},
        Equal.cong(R, R, z => Bool.pick(R, Bool.and(Bool.and(Maybe.is_some(&2, Nat, z), M.cname_ok(n)), M.is_dir(M.nget(ns, M.mdef(z, 0n)))), F16.tres([], ns, M.mdef(z, 0n)), None{}), K, Some{i}, hK),
        Equal.cong(Bool, R, b => Bool.pick(R, b, Some{i}, None{}), Bool.and(M.cname_ok(n), M.is_dir(M.nget(ns, i))), True{}, F11.ANDT(M.cname_ok(n), M.is_dir(M.nget(ns, i)), hc, hd)))
    case Con{+c, +t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      +I = M.mdef(K, 0n)
      +C = Bool.and(Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c)), M.is_dir(M.nget(ns, I)))
      TS.c(C, F16.tres(t, ns, I), F16.tres(M.sapp(t, [n]), ns, I), e, i, ht, +hx => TRES_SNOC(t, ns, I, e, n, i, hx, hk, hc, hd))

def TDS(mo: Maybe<&2, Nat>, +cs: List<&2, String>, +n: String, +i: Nat, +ns: List<&2, Fs.Node>, +cw: Nat, +m: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +ht: {F16.tres(cs, ns, cw) == mo : Maybe<&2, Nat>}, +hk: {F13.meq(M.kfind(td(cs, ns, cw), n), i) == True{} : Bool},
    +hc: {M.cname_ok(n) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, i)) == True{} : Bool}, +hn: {M.nget(ns, i) == Fs.NDir{m, ks} : Fs.Node})
    -> {td(M.sapp(cs, [n]), ns, cw) == ks : List<&2, Fs.Kid>}:
  match mo:
    case None{}:
      -R = Maybe<&2, Nat>
      Arr.C1.Bool.clash.ft({td(M.sapp(cs, [n]), ns, cw) == ks : List<&2, Fs.Kid>},
        Equal.trans(Bool, False{}, F13.meq(M.kfind(td(cs, ns, cw), n), i), True{},
          Equal.sym(Bool, F13.meq(M.kfind(td(cs, ns, cw), n), i), False{}, Equal.cong(R, Bool, z => F13.meq(M.kfind(tdm(z, ns), n), i), F16.tres(cs, ns, cw), None{}, ht)), hk))
    case Some{+e}:
      -L = List<&2, Fs.Kid>
      -R = Maybe<&2, Nat>
      +hm = Equal.trans(Bool, F13.meq(M.kfind(M.kids_of(M.nget(ns, e)), n), i), F13.meq(M.kfind(td(cs, ns, cw), n), i), True{},
        Equal.sym(Bool, F13.meq(M.kfind(td(cs, ns, cw), n), i), F13.meq(M.kfind(M.kids_of(M.nget(ns, e)), n), i), Equal.cong(R, Bool, z => F13.meq(M.kfind(tdm(z, ns), n), i), F16.tres(cs, ns, cw), Some{e}, ht)), hk)
      +htr = TRES_SNOC(cs, ns, cw, e, n, i, ht, F13.MEQ_S(M.kfind(M.kids_of(M.nget(ns, e)), n), i, hm), hc, hd)
      Equal.trans(L, td(M.sapp(cs, [n]), ns, cw), M.kids_of(M.nget(ns, i)), ks,
        Equal.cong(R, L, z => tdm(z, ns), F16.tres(M.sapp(cs, [n]), ns, cw), Some{i}, htr),
        Equal.cong(Fs.Node, L, z => M.kids_of(z), M.nget(ns, i), Fs.NDir{m, ks}, hn))

# a child's kids keep the invariant one level down
def CHD(n0: Fs.Node, +i: Nat, +n: String, +cs: List<&2, String>, +ns: List<&2, Fs.Node>, +cw: Nat, +hn: {M.nget(ns, i) == n0 : Fs.Node},
    +hk: {F13.meq(M.kfind(td(cs, ns, cw), n), i) == True{} : Bool}, +hc: {M.cname_ok(n) == True{} : Bool}, +hok: {M.node_ok(n0, ns) == True{} : Bool})
    -> {kin(M.subkids(n0), td(M.sapp(cs, [n]), ns, cw)) == True{} : Bool}:
  match n0:
    case Fs.NDir{+m, +ks}:
      +hd = Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(ns, i), Fs.NDir{m, ks}, hn)
      +e = TDS(F16.tres(cs, ns, cw), cs, n, i, ns, cw, m, ks, {==}, hk, hc, hd, hn)
      Equal.trans(Bool, kin(M.ksort(ks), td(M.sapp(cs, [n]), ns, cw)), kin(M.ksort(ks), ks), True{},
        Equal.cong(List<&2, Fs.Kid>, Bool, z => kin(M.ksort(ks), z), td(M.sapp(cs, [n]), ns, cw), ks, e),
        KIN_KSORT(ks, ks, KIN_SELF(ks, ns, F1.andr(M.meta_ok(m), M.kids_ok(ks, ns), hok))))
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

def NOK(xs: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +k: Nat, +rt: Nat, i: Nat, +h: {M.nodes_ok(xs, ns, k, rt) == True{} : Bool}) -> {M.node_ok(M.nget(xs, i), ns) == True{} : Bool}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{+x, +t}, 0n:
      +o = Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      F1.andl(M.node_ok(x, ns), o, F1.andl(Bool.and(M.node_ok(x, ns), o), M.nodes_ok(t, ns, 1n+k, rt), h))
    case Con{+x, +t}, 1n+p:
      +o = Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      NOK(t, ns, 1n+k, rt, p, F1.andr(Bool.and(M.node_ok(x, ns), o), M.nodes_ok(t, ns, 1n+k, rt), h))

# a child's path names it
def RQ_P(+pre: String, +cs: List<&2, String>, +n: String, +i: Nat, +ns: List<&2, Fs.Node>, +cw: Nat,
    +hv: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hc: {F7.all_cn(cs) == True{} : Bool},
    +hcn: {M.cname_ok(n) == True{} : Bool}, +hm: {F13.meq(M.kfind(td(cs, ns, cw), n), i) == True{} : Bool})
    -> {F13.meq(rq(String.append(pre, n), ns, cw), i) == True{} : Bool}:
  -L = List<&2, String>
  +X = M.sapp(cs, [n])
  +p = String.append(pre, n)
  +e1 = F7.CLEAN_P(p, cs, n, F7.COMPS_P(pre, cs, n, hcn, F16.VPD_VP(pre, cs, hv)), hc, hcn)
  Equal.trans(Bool, F13.meq(rq(p, ns, cw), i), F13.meq(M.kfind(td(M.sinit(X), ns, cw), M.slast(X)), i), True{},
    Equal.cong(Maybe<&2, L>, Bool, z => F13.meq(rqc(z, ns, cw), i), M.clean(p), Some{X}, e1),
  Equal.trans(Bool, F13.meq(M.kfind(td(M.sinit(X), ns, cw), M.slast(X)), i), F13.meq(M.kfind(td(cs, ns, cw), M.slast(X)), i), True{},
    Equal.cong(L, Bool, z => F13.meq(M.kfind(td(z, ns, cw), M.slast(X)), i), M.sinit(X), cs, F7.SINIT_SNOC(cs, n)),
  Equal.trans(Bool, F13.meq(M.kfind(td(cs, ns, cw), M.slast(X)), i), F13.meq(M.kfind(td(cs, ns, cw), n), i), True{},
    Equal.cong(String, Bool, z => F13.meq(M.kfind(td(cs, ns, cw), z), i), M.slast(X), n, F7.SLAST_SNOC(cs, n)), hm)))

# The memory
# ----------

def NQ.d(d: Bool, +q: String, +p: String, +j: Nat, +i: Nat, +ns: List<&2, Fs.Node>, +cw: Nat, +hd: {String.eq(q, p) == d : Bool},
    +hA: {F13.meq(rq(q, ns, cw), j) == True{} : Bool}, +hr: {F13.meq(rq(p, ns, cw), i) == True{} : Bool}, +hc: {Nat.is_eq(j, i) == False{} : Bool})
    -> {Bool.not(d) == True{} : Bool}:
  match d:
    case False{}:
      {==}
    case True{}:
      -R = Maybe<&2, Nat>
      +eqp = F1.seqs(q, p, hd)
      +hA2 = Equal.trans(Bool, F13.meq(rq(p, ns, cw), j), F13.meq(rq(q, ns, cw), j), True{},
        Equal.sym(Bool, F13.meq(rq(q, ns, cw), j), F13.meq(rq(p, ns, cw), j), Equal.cong(String, Bool, z => F13.meq(rq(z, ns, cw), j), q, p, eqp)), hA)
      +sj = F13.MEQ_S(rq(p, ns, cw), j, hA2)
      +si = F13.MEQ_S(rq(p, ns, cw), i, hr)
      +eji = F16.SOME_INJ(j, i, Equal.trans(R, Some{j}, rq(p, ns, cw), Some{i}, Equal.sym(R, rq(p, ns, cw), Some{j}, sj), si))
      +ht = Equal.trans(Bool, Nat.is_eq(j, i), Nat.is_eq(i, i), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, i), j, i, eji), F11.NEQ_R(i))
      Arr.C1.Bool.clash.tf({Bool.not(True{}) == True{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(j, i), False{}, Equal.sym(Bool, Nat.is_eq(j, i), True{}, ht), hc))

def HFR.c(c: Bool, +j: Nat, +i: Nat, +q: String, +p: String, +t: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +cw: Nat, +hc: {Nat.is_eq(j, i) == c : Bool},
    +hf: {Bool.pick(Maybe<&2, String>, Nat.is_eq(j, i), Some{q}, M.hfind(t, i)) == None{} : Maybe<&2, String>},
    +hA: {F13.meq(rq(q, ns, cw), j) == True{} : Bool}, +hr: {F13.meq(rq(p, ns, cw), i) == True{} : Bool},
    ih: @+hf2: {M.hfind(t, i) == None{} : Maybe<&2, String>} -> {F22.hfresh(t, p) == True{} : Bool})
    -> {Bool.and(Bool.not(String.eq(q, p)), F22.hfresh(t, p)) == True{} : Bool}:
  match c:
    case True{}:
      -R = Maybe<&2, String>
      F22.MCLS({Bool.and(Bool.not(String.eq(q, p)), F22.hfresh(t, p)) == True{} : Bool}, q,
        Equal.sym(R, Some{q}, None{}, Equal.trans(R, Some{q}, Bool.pick(R, Nat.is_eq(j, i), Some{q}, M.hfind(t, i)), None{},
          Equal.sym(R, Bool.pick(R, Nat.is_eq(j, i), Some{q}, M.hfind(t, i)), Some{q}, Equal.cong(Bool, R, z => Bool.pick(R, z, Some{q}, M.hfind(t, i)), Nat.is_eq(j, i), True{}, hc)), hf)))
    case False{}:
      -R = Maybe<&2, String>
      +hf2 = Equal.trans(R, M.hfind(t, i), Bool.pick(R, Nat.is_eq(j, i), Some{q}, M.hfind(t, i)), None{},
        Equal.sym(R, Bool.pick(R, Nat.is_eq(j, i), Some{q}, M.hfind(t, i)), M.hfind(t, i), Equal.cong(Bool, R, z => Bool.pick(R, z, Some{q}, M.hfind(t, i)), Nat.is_eq(j, i), False{}, hc)), hf)
      F11.ANDT(Bool.not(String.eq(q, p)), F22.hfresh(t, p), NQ.d(String.eq(q, p), q, p, j, i, ns, cw, {==}, hA, hr, hc), ih(hf2))

# HFR: a path naming an inode the memory lacks is fresh in it
def HFR(hl: List<&2, M.Hl>, +i: Nat, +p: String, +ns: List<&2, Fs.Node>, +cw: Nat, +h: {hinv(hl, ns, cw) == True{} : Bool},
    +hf: {M.hfind(hl, i) == None{} : Maybe<&2, String>}, +hr: {F13.meq(rq(p, ns, cw), i) == True{} : Bool}) -> {F22.hfresh(hl, p) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +q, +l}, +t}:
      +A = F13.meq(rq(q, ns, cw), j)
      +h1 = F1.andl(Bool.and(A, F22.hfresh(t, q)), hinv(t, ns, cw), h)
      +ht = F1.andr(Bool.and(A, F22.hfresh(t, q)), hinv(t, ns, cw), h)
      HFR.c(Nat.is_eq(j, i), j, i, q, p, t, ns, cw, {==}, hf, F1.andl(A, F22.hfresh(t, q), h1), hr, +hf2 => HFR(t, i, p, ns, cw, ht, hf2, hr))

def ES(mo: Maybe<&2, String>, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hm: {M.hfind(hl, i) == mo : Maybe<&2, String>}, +hr: {F13.meq(rq(p, Fs.nodes(w), Fs.cwd(w)), i) == True{} : Bool},
    +h: {hinv(hl, Fs.nodes(w), Fs.cwd(w)) == True{} : Bool})
    -> {hinv(F21.va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hl)), Fs.nodes(w), Fs.cwd(w)) == True{} : Bool}:
  match mo:
    case None{}:
      +ns = Fs.nodes(w)
      +cw = Fs.cwd(w)
      F11.ANDT(Bool.and(F13.meq(rq(p, ns, cw), i), F22.hfresh(hl, p)), hinv(hl, ns, cw),
        F11.ANDT(F13.meq(rq(p, ns, cw), i), F22.hfresh(hl, p), hr, HFR(hl, i, p, ns, cw, h, hm, hr)), h)
    case Some{q}:
      h

def EM(n0: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va, +hr: {F13.meq(rq(p, Fs.nodes(w), Fs.cwd(w)), i) == True{} : Bool},
    +h: {hinv(F21.va_hl(acc), Fs.nodes(w), Fs.cwd(w)) == True{} : Bool})
    -> {hinv(F21.va_hl(M.vemit(False{}, n0, i, p, w, acc)), Fs.nodes(w), Fs.cwd(w)) == True{} : Bool}:
  match n0, acc:
    case Fs.NDir{m, ks}, M.Va{xs, hl}:
      h
    case Fs.NFree{}, a:
      h
    case Fs.NReg{+m, +d}, M.Va{+xs, +hl}:
      ES(M.hfind(hl, i), M.ekind(Fs.NReg{m, d}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, {==}, hr, h)
    case Fs.NSym{+m, +t}, M.Va{+xs, +hl}:
      ES(M.hfind(hl, i), M.ekind(Fs.NSym{m, t}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, {==}, hr, h)
    case Fs.NFifo{+m}, M.Va{+xs, +hl}:
      ES(M.hfind(hl, i), M.ekind(Fs.NFifo{m}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, {==}, hr, h)
    case Fs.NDev{+m, +b, +x, +y}, M.Va{+xs, +hl}:
      ES(M.hfind(hl, i), M.ekind(Fs.NDev{m, b, x, y}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, {==}, hr, h)

# The walk
# --------

# WALK: below a directory at pre ~ cs whose kid list resolves, the memory
# invariant survives the walk
def WALK(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +cs: List<&2, String>, +acc: M.Va, +rt: Nat,
    +hv: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hc: {F7.all_cn(cs) == True{} : Bool},
    +hk: {kin(ks, td(cs, Fs.nodes(w), Fs.cwd(w))) == True{} : Bool}, +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, rt) == True{} : Bool},
    +h: {hinv(F21.va_hl(acc), Fs.nodes(w), Fs.cwd(w)) == True{} : Bool})
    -> {hinv(F21.va_hl(M.vw(f, ks, False{}, w, pre, acc)), Fs.nodes(w), Fs.cwd(w)) == True{} : Bool}:
  match f, ks:
    case 0n, Nil{}:
      h
    case 0n, Con{k, r}:
      h
    case 1n+g, Nil{}:
      h
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}:
      +ns = Fs.nodes(w)
      +cw = Fs.cwd(w)
      +T = td(cs, ns, cw)
      +hk1 = F1.andl(kin1(Fs.Kid{n, i}, T), kin(r, T), hk)
      +hkr = F1.andr(kin1(Fs.Kid{n, i}, T), kin(r, T), hk)
      +hcn = F1.andl(M.cname_ok(n), F13.meq(M.kfind(T, n), i), hk1)
      +hm = F1.andr(M.cname_ok(n), F13.meq(M.kfind(T, n), i), hk1)
      +p = String.append(pre, n)
      +nn = M.nget(ns, i)
      +E = M.vemit(False{}, nn, i, p, w, acc)
      +hE = EM(nn, i, p, w, acc, RQ_P(pre, cs, n, i, ns, cw, hv, hc, hcn, hm), h)
      +hX = WALK(g, M.subkids(nn), w, String.append(p, "/"), M.sapp(cs, [n]), E, rt, F16.VPDS(pre, cs, n, hcn, hv), F7.ALLC_SNOC(cs, n, hc, hcn),
        CHD(nn, i, n, cs, ns, cw, {==}, hm, hcn, NOK(ns, ns, 0n, rt, i, hno)), hno, hE)
      WALK(1n+g, r, w, pre, cs, M.vw(g, M.subkids(nn), False{}, w, String.append(p, "/"), E), rt, hv, hc, hkr, hno, hX)

# The roots
# ---------

def RKC(m: Maybe<&2, Nat>, +b: String, +rest: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>, +hm: {M.kfind(ks, b) == m : Maybe<&2, Nat>},
    +hc: {M.cname_ok(b) == True{} : Bool}, +ih: {kin(rest, ks) == True{} : Bool}) -> {kin(F23.rk_c(m, b, rest), ks) == True{} : Bool}:
  match m:
    case None{}:
      ih
    case Some{+i}:
      +hq = Equal.trans(Bool, F13.meq(M.kfind(ks, b), i), F13.meq(Some{i}, i), True{},
        Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, i), M.kfind(ks, b), Some{i}, hm), F11.NEQ_R(i))
      F11.ANDT(kin1(Fs.Kid{b, i}, ks), kin(rest, ks), F11.ANDT(M.cname_ok(b), F13.meq(M.kfind(ks, b), i), hc, hq), ih)

def KIN_RK(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(roots, ks) == True{} : Bool}) -> {kin(F23.rk(roots, ks), ks) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +A = Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)))
      +B = Bool.and(M.sfresh(t, b), M.roots_ok(t, ks))
      RKC(M.kfind(ks, b), b, F23.rk(t, ks), ks, {==}, F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), F1.andl(A, B, h)),
        KIN_RK(t, ks, F1.andr(M.sfresh(t, b), M.roots_ok(t, ks), F1.andr(A, B, h))))

# HPATH: under rt_ok, every path in the memory of the roots' walk names its
# inode from cwd (rq) and is distinct from the older ones
def HPATH(+roots: List<&2, String>, +w: Fs.World, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {hinv(F21.va_hl(M.vw(1n+M.nlen(Fs.nodes(w)), F23.rk(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), False{}, w, "", M.Va{[], []})), Fs.nodes(w), Fs.cwd(w)) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +c = Fs.cwd(w)
  +rt = Fs.root(w)
  +ks = M.kids_of(M.nget(ns, c))
  +N = M.nlen(ns)
  +nr = M.nget(ns, rt)
  +ncw = M.nget(ns, c)
  +F = M.fs_ok(w)
  +hro = F1.andr(Bool.and(F, M.ids_ok(w)), M.roots_ok(roots, ks), h)
  +hF = F1.andl(F, M.ids_ok(w), F1.andl(Bool.and(F, M.ids_ok(w)), M.roots_ok(roots, ks), h))
  +D = Bool.and(M.is_dir(nr), M.is_dir(ncw))
  +V = Bool.and(M.vfull(N, M.subkids(nr), ns), M.vfull(N, M.subkids(ncw), ns))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, rt), V)
  +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), V, F1.andr(D, B, hF))
  WALK(1n+N, F23.rk(roots, ks), w, "", [], M.Va{[], []}, rt, {==}, {==}, KIN_RK(roots, ks, hro), hno, {==})

# HDIST: under rt_ok, the paths in the memory of the roots' walk are distinct
def HDIST(+roots: List<&2, String>, +w: Fs.World, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {F22.hdist(F21.va_hl(M.vw(1n+M.nlen(Fs.nodes(w)), F23.rk(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), False{}, w, "", M.Va{[], []}))) == True{} : Bool}:
  HINV_HD(F21.va_hl(M.vw(1n+M.nlen(Fs.nodes(w)), F23.rk(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), False{}, w, "", M.Va{[], []})), Fs.nodes(w), Fs.cwd(w), HPATH(roots, w, h))
