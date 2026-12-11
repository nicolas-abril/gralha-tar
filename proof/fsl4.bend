# L1 (session 3a), part 2c: under fs_ok the walk below the current
# directory meets each directory at most once and the current directory
# never (Q), so it meets each inode at most nlink times (BOUND); the root
# walk meets no more than the walk below the current directory (distinct
# roots: EVR_LE, INJ); hence L1.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsl1.bend as L1
import ./fsl2.bend as L2
import ./fsl3.bend as L3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Each directory at most once
# ---------------------------

# L moved down k nodes
def rdn(k: Nat, +L: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n:
      L
    case 1n+k2:
      L3.rdec(rdn(k2, L))

def NC_RDN(k: Nat, +L: List<&2, Nat>, +i: Nat) -> {L2.nc(rdn(k, L), i) == L2.nc(L, Nat.add(k, i)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+k2):
      Equal.trans(Nat, L2.nc(L3.rdec(rdn(k2, L)), i), L2.nc(rdn(k2, L), 1n+i), L2.nc(L, 1n+Nat.add(k2, i)),
        L3.NC_RDEC(rdn(k2, L), i),
        Equal.trans(Nat, L2.nc(rdn(k2, L), 1n+i), L2.nc(L, Nat.add(k2, 1n+i)), L2.nc(L, 1n+Nat.add(k2, i)),
          NC_RDN(k2, L, 1n+i), Equal.cong(Nat, Nat, z => L2.nc(L, z), Nat.add(k2, 1n+i), 1n+Nat.add(k2, i), L2.ADDS(k2, i))))

# the excluded index c relative to position k (cx = 0: already passed)
def rel(cx: Nat, +k: Nat, +c: Nat) -> Bool:
  match cx:
    case 0n:
      Nat.is_lt(c, k)
    case 1n+c2:
      Nat.is_eq(c, Nat.add(k, c2))

def LTS(c: Nat, k: Nat, +h: {Nat.is_lt(c, k) == True{} : Bool}) -> {Nat.is_lt(c, 1n+k) == True{} : Bool}:
  match c, k:
    case c, 0n:
      Nt.nolt0({Nat.is_lt(c, 1n) == True{} : Bool}, c, h)
    case 0n, 1n+k2:
      {==}
    case 1n+c2, 1n+k2:
      LTS(c2, k2, h)

def REL1(c2: Nat, +k: Nat, +c: Nat, +h: {Nat.is_eq(c, Nat.add(k, c2)) == True{} : Bool}) -> {rel(Nat.sub(c2, 0n), 1n+k, c) == True{} : Bool}:
  match c2:
    case 0n:
      +e = Equal.trans(Nat, c, Nat.add(k, 0n), k, L1.NEQ_S(c, Nat.add(k, 0n), h), L2.ADD0(k))
      Equal.trans(Bool, Nat.is_lt(c, 1n+k), Nat.is_lt(k, 1n+k), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+k), c, k, e), Nt.lt.self(k))
    case 1n+c3:
      Equal.trans(Bool, Nat.is_eq(c, 1n+Nat.add(k, c3)), Nat.is_eq(c, Nat.add(k, 1n+c3)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(c, z), 1n+Nat.add(k, c3), Nat.add(k, 1n+c3), Equal.sym(Nat, Nat.add(k, 1n+c3), 1n+Nat.add(k, c3), L2.ADDS(k, c3))), h)

def REL_STEP(cx: Nat, +k: Nat, +c: Nat, +h: {rel(cx, k, c) == True{} : Bool}) -> {rel(Nat.sub(cx, 1n), 1n+k, c) == True{} : Bool}:
  match cx:
    case 0n:
      LTS(c, k, h)
    case 1n+c2:
      REL1(c2, k, c, h)

def LTW(nl: Nat, +h: {Nat.is_lt(nl, 1n) == True{} : Bool}) -> {Nat.is_lt(nl, 2n) == True{} : Bool}:
  match nl:
    case 0n:
      {==}
    case 1n+p:
      Nt.nolt0({Nat.is_lt(1n+p, 2n) == True{} : Bool}, p, h)

def LM2(b: Bool, +nl: Nat, +h: {Nat.is_lt(nl, Bool.pick(Nat, b, 1n, 2n)) == True{} : Bool}) -> {Nat.is_lt(nl, 2n) == True{} : Bool}:
  match b:
    case True{}:
      LTW(nl, h)
    case False{}:
      h

def LT2b(v: Nat, +h: {Nat.is_lt(v, 2n) == True{} : Bool}) -> {Bool.not(Nat.is_lt(1n, v)) == True{} : Bool}:
  match v:
    case 0n:
      {==}
    case 1n+v1:
      match v1:
        case 0n:
          {==}
        case 1n+v2:
          Nt.nolt0({Bool.not(Nat.is_lt(1n, 2n+v2)) == True{} : Bool}, v2, h)

def LT2(+v: Nat, +nl: Nat, +b: Bool, +hv: {Nat.is_lt(v, 1n+nl) == True{} : Bool}, +hd: {Nat.is_lt(nl, Bool.pick(Nat, b, 1n, 2n)) == True{} : Bool}) -> {Bool.not(Nat.is_lt(1n, v)) == True{} : Bool}:
  LT2b(v, Nt.lelt(v, nl, 2n, hv, LM2(b, nl, hd)))

def HD1(c2: Nat, +L: List<&2, Nat>, +k: Nat, +c: Nat, +nl: Nat, +lm: Bool,
    +hd: {Nat.is_lt(nl, Bool.pick(Nat, lm, 1n, 2n)) == True{} : Bool}, +hv: {Nat.is_lt(L2.nc(L, k), 1n+nl) == True{} : Bool},
    +hrel: {Nat.is_eq(c, Nat.add(k, c2)) == True{} : Bool}, +hc0: {L2.nc(L, c) == 0n : Nat})
    -> {Bool.not(Nat.is_lt(L3.lim(1n+c2), L2.nc(L, k))) == True{} : Bool}:
  match c2:
    case 0n:
      +e2 = Equal.trans(Nat, L2.nc(L, k), L2.nc(L, c), 0n, Equal.cong(Nat, Nat, z => L2.nc(L, z), k, c, Equal.trans(Nat, k, Nat.add(k, 0n), c, Equal.sym(Nat, Nat.add(k, 0n), k, L2.ADD0(k)), Equal.sym(Nat, c, Nat.add(k, 0n), L1.NEQ_S(c, Nat.add(k, 0n), hrel)))), hc0)
      Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(0n, z)), L2.nc(L, k), 0n, e2)
    case 1n+c3:
      LT2(L2.nc(L, k), nl, lm, hv, hd)

# the head check of mx at position k
def HD(b: Bool, cx: Nat, +L: List<&2, Nat>, +k: Nat, +c: Nat, +nl: Nat, +lm: Bool,
    +hd: {Bool.or(Bool.not(b), Nat.is_lt(nl, Bool.pick(Nat, lm, 1n, 2n))) == True{} : Bool},
    +hv: {Nat.is_lt(L2.nc(L, k), 1n+nl) == True{} : Bool}, +hrel: {rel(cx, k, c) == True{} : Bool}, +hc0: {L2.nc(L, c) == 0n : Nat})
    -> {Bool.or(Bool.not(b), Bool.not(Nat.is_lt(L3.lim(cx), L2.nc(L, k)))) == True{} : Bool}:
  match b, cx:
    case False{}, cx:
      {==}
    case True{}, 0n:
      LT2(L2.nc(L, k), nl, lm, hv, hd)
    case True{}, 1n+c2:
      HD1(c2, L, k, c, nl, lm, hd, hv, hrel, hc0)

# BOUND: a level deeper, still at most nlink
def BOUND(+g: Nat, +c: Nat, +ns: List<&2, Fs.Node>, +k: Nat, +hQ: {L3.mx(ns, L2.dfs(g, L2.sk(ns, c), ns), 1n+c) == True{} : Bool})
    -> {Nat.is_lt(L2.nc(L2.dfs(1n+g, L2.sk(ns, c), ns), k), 1n+M.nlink(ns, k)) == True{} : Bool}:
  +sc = L2.sk(ns, c)
  +F = L2.fc(L2.dfs(g, sc, ns), ns, k)
  L2.LE_RW(L2.nc(L2.dfs(1n+g, sc, ns), k), Nat.add(F, M.kcount(sc, k)), M.nlink(ns, k), M.nlink(ns, k),
    Equal.trans(Nat, L2.nc(L2.dfs(1n+g, sc, ns), k), Nat.add(M.kcount(sc, k), F), Nat.add(F, M.kcount(sc, k)), L2.LEVEL(g, sc, ns, k), L3.COMM(M.kcount(sc, k), F)),
    {==}, L3.G3(ns, L2.dfs(g, sc, ns), 1n+c, k, hQ))

def Q_STEP(xs: List<&2, Fs.Node>, +k: Nat, +cx: Nat, +g: Nat, +c: Nat, +ns: List<&2, Fs.Node>, +rt: Nat,
    +hno: {M.nodes_ok(xs, ns, k, rt) == True{} : Bool}, +hrel: {rel(cx, k, c) == True{} : Bool},
    +hc0: {L2.nc(L2.dfs(1n+g, L2.sk(ns, c), ns), c) == 0n : Nat}, +hQ: {L3.mx(ns, L2.dfs(g, L2.sk(ns, c), ns), 1n+c) == True{} : Bool})
    -> {L3.mx(xs, rdn(k, L2.dfs(1n+g, L2.sk(ns, c), ns)), cx) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +L = L2.dfs(1n+g, L2.sk(ns, c), ns)
      +lm = Nat.is_eq(k, rt)
      +o = Bool.or(Bool.not(M.is_dir(h)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, lm, 1n, 2n)))
      +A = Bool.and(M.node_ok(h, ns), o)
      +hA = F1.andl(A, M.nodes_ok(t, ns, 1n+k, rt), hno)
      +hd = F1.andr(M.node_ok(h, ns), o, hA)
      +htl = F1.andr(A, M.nodes_ok(t, ns, 1n+k, rt), hno)
      +eR = Equal.trans(Nat, L2.nc(rdn(k, L), 0n), L2.nc(L, Nat.add(k, 0n)), L2.nc(L, k), NC_RDN(k, L, 0n), Equal.cong(Nat, Nat, z => L2.nc(L, z), Nat.add(k, 0n), k, L2.ADD0(k)))
      +hh = Equal.trans(Bool, Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(L3.lim(cx), L2.nc(rdn(k, L), 0n)))), Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(L3.lim(cx), L2.nc(L, k)))), True{},
        Equal.cong(Nat, Bool, z => Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(L3.lim(cx), z))), L2.nc(rdn(k, L), 0n), L2.nc(L, k), eR),
        HD(M.is_dir(h), cx, L, k, c, M.nlink(ns, k), lm, hd, BOUND(g, c, ns, k, hQ), hrel, hc0))
      L1.AND_TT(Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(L3.lim(cx), L2.nc(rdn(k, L), 0n)))), L3.mx(t, rdn(1n+k, L), Nat.sub(cx, 1n)), hh,
        Q_STEP(t, 1n+k, Nat.sub(cx, 1n), g, c, ns, rt, htl, REL_STEP(cx, k, c, hrel), hc0, hQ))

def MX_NIL(xs: List<&2, Fs.Node>, +cx: Nat) -> {L3.mx(xs, [], cx) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      L1.AND_TT(Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(L3.lim(cx), 0n))), L3.mx(t, [], Nat.sub(cx, 1n)),
        L1.ORR(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(L3.lim(cx), 0n)), Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(L3.lim(cx), 0n), False{}, Nt.lt0(L3.lim(cx)))),
        MX_NIL(t, Nat.sub(cx, 1n)))

def LE0(x: Nat, +h: {Nat.is_lt(x, 1n) == True{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Nt.nolt0({1n+p == 0n : Nat}, p, h)

# the walk below c never meets c, at any fuel
def NC_C0(+f: Nat, +c: Nat, +ns: List<&2, Fs.Node>, +N: Nat, +hv: {M.vfull(N, L2.sk(ns, c), ns) == True{} : Bool}) -> {L2.nc(L2.dfs(f, L2.sk(ns, c), ns), c) == 0n : Nat}:
  +sc = L2.sk(ns, c)
  +e = Equal.trans(Nat, L2.nc(L2.dfs(Nat.add(N, f), sc, ns), c), L2.nc(L2.dfs(N, sc, ns), c), 0n,
    Equal.cong(List<&2, Nat>, Nat, z => L2.nc(z, c), L2.dfs(Nat.add(N, f), sc, ns), L2.dfs(N, sc, ns), L2.DFS_VWF(N, sc, f, ns, hv)), L2.CYC(N, c, ns, hv))
  LE0(L2.nc(L2.dfs(f, sc, ns), c), L2.LE_RW(L2.nc(L2.dfs(f, sc, ns), c), L2.nc(L2.dfs(f, sc, ns), c), 0n, L2.nc(L2.dfs(Nat.add(N, f), sc, ns), c), {==}, Equal.sym(Nat, L2.nc(L2.dfs(Nat.add(N, f), sc, ns), c), 0n, e), L2.MONO_ADD(N, f, sc, ns, c)))

# Q: the walk below c meets each directory at most once and c never
def Q(g: Nat, +c: Nat, +ns: List<&2, Fs.Node>, +rt: Nat, +N: Nat, +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool}, +hv: {M.vfull(N, L2.sk(ns, c), ns) == True{} : Bool})
    -> {L3.mx(ns, L2.dfs(g, L2.sk(ns, c), ns), 1n+c) == True{} : Bool}:
  match g:
    case 0n:
      Equal.trans(Bool, L3.mx(ns, L2.dfs(0n, L2.sk(ns, c), ns), 1n+c), L3.mx(ns, [], 1n+c), True{},
        Equal.cong(List<&2, Nat>, Bool, z => L3.mx(ns, z, 1n+c), L2.dfs(0n, L2.sk(ns, c), ns), [], L2.DFS0(L2.sk(ns, c), ns)), MX_NIL(ns, 1n+c))
    case 1n+(+g2):
      Q_STEP(ns, 0n, 1n+c, g2, c, ns, rt, hno, L1.NEQ_R(c), NC_C0(1n+g2, c, ns, N, hv), Q(g2, c, ns, rt, N, hno, hv))

# The roots
# ---------

def RG(m: Maybe<&2, Nat>, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat) -> Nat:
  match m:
    case None{}:
      0n
    case Some{+x}:
      L2.wk(g, x, ns, y)

def ROOT_V(+x: Nat, +d: Nat, +b: String, +w: Fs.World, +p: String, +y: Nat)
    -> {Nat.is_lt(L1.ec(L1.evroot(M.VHit{d, b, x}, w, p), y), 1n+L2.wk(M.nlen(Fs.nodes(w)), x, Fs.nodes(w), y)) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +N = M.nlen(ns)
  +W = L2.wk(N, x, ns, y)
  +E = L1.evs(N, L2.sk(ns, x), w, String.append(p, "/"))
  L2.LE_RW(Nat.add(L2.ind(x, y), L1.ec(E, y)), W, W, W,
    Equal.cong(Nat, Nat, z => Nat.add(L2.ind(x, y), z), L1.ec(E, y), L2.nc(L2.dfs(N, L2.sk(ns, x), ns), y), L2.EC_DFS(N, L2.sk(ns, x), w, String.append(p, "/"), y)),
    {==}, Nt.le.refl(W))

def ROOT_N(n: Fs.Node, +x: Nat, +d: Nat, +b: String, +w: Fs.World, +p: String, +y: Nat)
    -> {Nat.is_lt(L1.ec(L1.evroot(F1.rv_lk(M.lk_node(n, x), d, b), w, p), y), 1n+L2.wk(M.nlen(Fs.nodes(w)), x, Fs.nodes(w), y)) == True{} : Bool}:
  match n:
    case Fs.NReg{m, dt}:
      ROOT_V(x, d, b, w, p, y)
    case Fs.NDir{m, ks}:
      ROOT_V(x, d, b, w, p, y)
    case Fs.NSym{m, t}:
      ROOT_V(x, d, b, w, p, y)
    case Fs.NFifo{m}:
      ROOT_V(x, d, b, w, p, y)
    case Fs.NDev{m, bk, mj, mn}:
      ROOT_V(x, d, b, w, p, y)
    case Fs.NFree{}:
      {==}

def ROOT_LE(m: Maybe<&2, Nat>, +d: Nat, +b: String, +w: Fs.World, +p: String, +y: Nat)
    -> {Nat.is_lt(L1.ec(L1.evroot(F1.rv_lk(M.lk_find(m, Fs.nodes(w)), d, b), w, p), y), 1n+RG(m, M.nlen(Fs.nodes(w)), Fs.nodes(w), y)) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      ROOT_N(M.nget(Fs.nodes(w), x), x, d, b, w, p, y)

# the roots' share of the walk below the current directory
def RS(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat) -> Nat:
  match roots:
    case Nil{}:
      0n
    case Con{+b, t}:
      Nat.add(RG(M.kfind(ks, b), g, ns, y), RS(t, ks, g, ns, y))

# EVR_LE: the root walk meets y at most the roots' share
def EVR_LE(roots: List<&2, String>, +w: Fs.World, +y: Nat, +h: {M.roots_ok(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool})
    -> {Nat.is_lt(L1.ec(L1.evr(roots, w), y), 1n+RS(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), M.nlen(Fs.nodes(w)), Fs.nodes(w), y)) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +ns = Fs.nodes(w)
      +N = M.nlen(ns)
      +cw = Fs.cwd(w)
      +ks = M.kids_of(M.nget(ns, cw))
      +a = Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)))
      +r = Bool.and(M.sfresh(t, b), M.roots_ok(t, ks))
      +hcn = F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), F1.andl(a, r, h))
      +ht = F1.andr(M.sfresh(t, b), M.roots_ok(t, ks), F1.andr(a, r, h))
      +R1 = L1.evroot(M.res(w, cw, b, False{}), w, M.root_path(b))
      +rv = F1.rv_lk(M.lk_find(M.kfind(ks, b), ns), cw, b)
      +b1 = L2.LE_RW(L1.ec(R1, y), L1.ec(L1.evroot(rv, w, M.root_path(b)), y), RG(M.kfind(ks, b), N, ns, y), RG(M.kfind(ks, b), N, ns, y),
        Equal.cong(M.Rv, Nat, z => L1.ec(L1.evroot(z, w, M.root_path(b)), y), M.res(w, cw, b, False{}), rv, F1.RES(w, cw, b, hcn)), {==},
        ROOT_LE(M.kfind(ks, b), cw, b, w, M.root_path(b), y))
      L2.LE_RW(L1.ec(List.append(&2, L1.Ev, R1, L1.evr(t, w)), y), Nat.add(L1.ec(R1, y), L1.ec(L1.evr(t, w), y)), Nat.add(RG(M.kfind(ks, b), N, ns, y), RS(t, ks, N, ns, y)), Nat.add(RG(M.kfind(ks, b), N, ns, y), RS(t, ks, N, ns, y)),
        L2.EC_APP(R1, L1.evr(t, w), y), {==},
        Nt.add.le(L1.ec(R1, y), L1.ec(L1.evr(t, w), y), RG(M.kfind(ks, b), N, ns, y), RS(t, ks, N, ns, y), b1, EVR_LE(t, w, y, ht)))

# distinct roots
def dst(rs: List<&2, String>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, +t}:
      Bool.and(M.sfresh(t, r), dst(t))

def RO_DST(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(rs, ks) == True{} : Bool}) -> {dst(rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +a = Bool.and(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)))
      +hb = F1.andr(a, Bool.and(M.sfresh(t, r), M.roots_ok(t, ks)), h)
      L1.AND_TT(M.sfresh(t, r), dst(t), F1.andl(M.sfresh(t, r), M.roots_ok(t, ks), hb), RO_DST(t, ks, F1.andr(M.sfresh(t, r), M.roots_ok(t, ks), hb)))

# the walk below the kids, kid by kid
def SK(ks: List<&2, Fs.Kid>, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{Fs.Kid{n, +x}, t}:
      Nat.add(L2.wk(g, x, ns, y), SK(t, g, ns, y))

def SK_NC(ks: List<&2, Fs.Kid>, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat) -> {SK(ks, g, ns, y) == L2.nc(L2.dfs(1n+g, ks, ns), y) : Nat}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +x}, +t}:
      Equal.trans(Nat, Nat.add(L2.wk(g, x, ns, y), SK(t, g, ns, y)), Nat.add(L2.wk(g, x, ns, y), L2.nc(L2.dfs(1n+g, t, ns), y)), L2.nc(L2.dfs(1n+g, Fs.Kid{n, x} <> t, ns), y),
        Equal.cong(Nat, Nat, z => Nat.add(L2.wk(g, x, ns, y), z), SK(t, g, ns, y), L2.nc(L2.dfs(1n+g, t, ns), y), SK_NC(t, g, ns, y)),
        Equal.sym(Nat, L2.nc(L2.dfs(1n+g, Fs.Kid{n, x} <> t, ns), y), Nat.add(L2.wk(g, x, ns, y), L2.nc(L2.dfs(1n+g, t, ns), y)), L2.NC_CONS(g, n, x, t, ns, y)))

def SQS(v: Bool, +a: String, +b: String, +hv: {String.eq(b, a) == v : Bool}, +h: {String.eq(a, b) == False{} : Bool}) -> {String.eq(b, a) == False{} : Bool}:
  match v:
    case False{}:
      hv
    case True{}:
      +e = F1.seqs(b, a, hv)
      Arr.C1.Bool.clash.tf({String.eq(b, a) == False{} : Bool},
        Equal.trans(Bool, True{}, String.eq(a, b), False{},
          Equal.sym(Bool, String.eq(a, b), True{}, Equal.trans(Bool, String.eq(a, b), String.eq(a, a), True{}, Equal.cong(String, Bool, z => String.eq(a, z), b, a, e), F1.seq(a))), h))

def SEQ_SYMF(+a: String, +b: String, +h: {String.eq(a, b) == False{} : Bool}) -> {String.eq(b, a) == False{} : Bool}:
  SQS(String.eq(b, a), a, b, {==}, h)

def KFR.b(bb: Bool, +m: String, +i: Nat, +t: List<&2, Fs.Kid>, +b0: String, +r: String, +hb: {String.eq(m, b0) == bb : Bool}, +h: {String.eq(r, b0) == False{} : Bool},
    +ih: {M.kfind(M.krm(t, b0), r) == M.kfind(t, r) : Maybe<&2, Nat>})
    -> {M.kfind(Bool.pick(List<&2, Fs.Kid>, bb, t, Fs.Kid{m, i} <> M.krm(t, b0)), r) == Bool.pick(Maybe<&2, Nat>, String.eq(m, r), Some{i}, M.kfind(t, r)) : Maybe<&2, Nat>}:
  match bb:
    case True{}:
      +hmr = Equal.trans(Bool, String.eq(m, r), String.eq(b0, r), False{}, Equal.cong(String, Bool, z => String.eq(z, r), m, b0, F1.seqs(m, b0, hb)), SEQ_SYMF(r, b0, h))
      Equal.sym(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, r), Some{i}, M.kfind(t, r)), M.kfind(t, r),
        Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{i}, M.kfind(t, r)), String.eq(m, r), False{}, hmr))
    case False{}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, String.eq(m, r), Some{i}, z), M.kfind(M.krm(t, b0), r), M.kfind(t, r), ih)

# another name is found the same after b0 is removed
def KF_RM(ks: List<&2, Fs.Kid>, +b0: String, +r: String, +h: {String.eq(r, b0) == False{} : Bool}) -> {M.kfind(M.krm(ks, b0), r) == M.kfind(ks, r) : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +i}, +t}:
      KFR.b(String.eq(m, b0), m, i, t, b0, r, {==}, h, KF_RM(t, b0, r, h))

def RS_RM(t: List<&2, String>, +ks: List<&2, Fs.Kid>, +b: String, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat, +h: {M.sfresh(t, b) == True{} : Bool}) -> {RS(t, M.krm(ks, b), g, ns, y) == RS(t, ks, g, ns, y) : Nat}:
  match t:
    case Nil{}:
      {==}
    case Con{+r, +t2}:
      +hr = F1.nott(String.eq(r, b), F1.andl(Bool.not(String.eq(r, b)), M.sfresh(t2, b), h))
      Equal.trans(Nat, Nat.add(RG(M.kfind(M.krm(ks, b), r), g, ns, y), RS(t2, M.krm(ks, b), g, ns, y)), Nat.add(RG(M.kfind(ks, r), g, ns, y), RS(t2, M.krm(ks, b), g, ns, y)), Nat.add(RG(M.kfind(ks, r), g, ns, y), RS(t2, ks, g, ns, y)),
        Equal.cong(Maybe<&2, Nat>, Nat, z => Nat.add(RG(z, g, ns, y), RS(t2, M.krm(ks, b), g, ns, y)), M.kfind(M.krm(ks, b), r), M.kfind(ks, r), KF_RM(ks, b, r, hr)),
        Equal.cong(Nat, Nat, z => Nat.add(RG(M.kfind(ks, r), g, ns, y), z), RS(t2, M.krm(ks, b), g, ns, y), RS(t2, ks, g, ns, y), RS_RM(t2, ks, b, g, ns, y, F1.andr(Bool.not(String.eq(r, b)), M.sfresh(t2, b), h))))

def msome(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{x}:
      x

def SKR.b(bb: Bool, +m: String, +i: Nat, +t: List<&2, Fs.Kid>, +b: String, +x: Nat, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat,
    +h: {Bool.pick(Maybe<&2, Nat>, bb, Some{i}, M.kfind(t, b)) == Some{x} : Maybe<&2, Nat>},
    ih: @+h2: {M.kfind(t, b) == Some{x} : Maybe<&2, Nat>} -> {SK(t, g, ns, y) == Nat.add(L2.wk(g, x, ns, y), SK(M.krm(t, b), g, ns, y)) : Nat})
    -> {Nat.add(L2.wk(g, i, ns, y), SK(t, g, ns, y)) == Nat.add(L2.wk(g, x, ns, y), SK(Bool.pick(List<&2, Fs.Kid>, bb, t, Fs.Kid{m, i} <> M.krm(t, b)), g, ns, y)) : Nat}:
  match bb:
    case True{}:
      Equal.cong(Nat, Nat, z => Nat.add(L2.wk(g, z, ns, y), SK(t, g, ns, y)), i, x, Equal.cong(Maybe<&2, Nat>, Nat, z => msome(z), Some{i}, Some{x}, h))
    case False{}:
      +W = L2.wk(g, i, ns, y)
      +X = L2.wk(g, x, ns, y)
      +R = SK(M.krm(t, b), g, ns, y)
      Equal.trans(Nat, Nat.add(W, SK(t, g, ns, y)), Nat.add(W, Nat.add(X, R)), Nat.add(X, Nat.add(W, R)),
        Equal.cong(Nat, Nat, z => Nat.add(W, z), SK(t, g, ns, y), Nat.add(X, R), ih(h)), L2.SWAP(W, X, R))

# the kid found for b, and the rest
def SK_RM(ks: List<&2, Fs.Kid>, +b: String, +x: Nat, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat, +h: {M.kfind(ks, b) == Some{x} : Maybe<&2, Nat>})
    -> {SK(ks, g, ns, y) == Nat.add(L2.wk(g, x, ns, y), SK(M.krm(ks, b), g, ns, y)) : Nat}:
  match ks:
    case Nil{}:
      Arr.C1.Bool.clash.ft({0n == Nat.add(L2.wk(g, x, ns, y), 0n) : Nat}, Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_some(&2, Nat, z), None{}, Some{x}, h))
    case Con{Fs.Kid{+m, +i}, +t}:
      SKR.b(String.eq(m, b), m, i, t, b, x, g, ns, y, h, +h2 => SK_RM(t, b, x, g, ns, y, h2))

def INJ.m(m: Maybe<&2, Nat>, +b: String, +t: List<&2, String>, +ks: List<&2, Fs.Kid>, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat,
    +hm: {M.kfind(ks, b) == m : Maybe<&2, Nat>}, +hs: {M.sfresh(t, b) == True{} : Bool},
    ih: @+ks2: List<&2, Fs.Kid> -> {Nat.is_lt(RS(t, ks2, g, ns, y), 1n+SK(ks2, g, ns, y)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RG(m, g, ns, y), RS(t, ks, g, ns, y)), 1n+SK(ks, g, ns, y)) == True{} : Bool}:
  match m:
    case None{}:
      ih(ks)
    case Some{+x}:
      +W = L2.wk(g, x, ns, y)
      +K2 = M.krm(ks, b)
      L2.LE_RW(Nat.add(W, RS(t, ks, g, ns, y)), Nat.add(W, RS(t, K2, g, ns, y)), SK(ks, g, ns, y), Nat.add(W, SK(K2, g, ns, y)),
        Equal.cong(Nat, Nat, z => Nat.add(W, z), RS(t, ks, g, ns, y), RS(t, K2, g, ns, y), Equal.sym(Nat, RS(t, K2, g, ns, y), RS(t, ks, g, ns, y), RS_RM(t, ks, b, g, ns, y, hs))),
        SK_RM(ks, b, x, g, ns, y, hm),
        Nt.add.le(W, RS(t, K2, g, ns, y), W, SK(K2, g, ns, y), Nt.le.refl(W), ih(K2)))

# INJ: distinct roots name distinct kids
def INJ(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +g: Nat, +ns: List<&2, Fs.Node>, +y: Nat, +h: {dst(roots) == True{} : Bool})
    -> {Nat.is_lt(RS(roots, ks, g, ns, y), 1n+SK(ks, g, ns, y)) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +ht = F1.andr(M.sfresh(t, b), dst(t), h)
      INJ.m(M.kfind(ks, b), b, t, ks, g, ns, y, {==}, F1.andl(M.sfresh(t, b), dst(t), h), +ks2 => INJ(t, ks2, g, ns, y, ht))

# L1
# --

# every inode y: the root walk meets it at most nlink(y) times
def L1_BOUND(+roots: List<&2, String>, +w: Fs.World, +h: {M.rt_ok(w, roots) == True{} : Bool}, +y: Nat)
    -> {Nat.is_lt(L1.ec(L1.evr(roots, w), y), 1n+M.nlink(Fs.nodes(w), y)) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +N = M.nlen(ns)
  +c = Fs.cwd(w)
  +rt = Fs.root(w)
  +ks = M.kids_of(M.nget(ns, c))
  +nr = M.nget(ns, rt)
  +ncw = M.nget(ns, c)
  +F = M.fs_ok(w)
  +hro = F1.andr(Bool.and(F, M.ids_ok(w)), M.roots_ok(roots, ks), h)
  +hF = F1.andl(F, M.ids_ok(w), F1.andl(Bool.and(F, M.ids_ok(w)), M.roots_ok(roots, ks), h))
  +D = Bool.and(M.is_dir(nr), M.is_dir(ncw))
  +V = Bool.and(M.vfull(N, M.subkids(nr), ns), M.vfull(N, M.subkids(ncw), ns))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, rt), V)
  +hB = F1.andr(D, B, hF)
  +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), V, hB)
  +hvc = F1.andr(M.vfull(N, M.subkids(nr), ns), M.vfull(N, M.subkids(ncw), ns), F1.andr(M.nodes_ok(ns, ns, 0n, rt), V, hB))
  +E = L1.ec(L1.evr(roots, w), y)
  +S = SK(ks, N, ns, y)
  +h1 = Nt.le.trans(E, RS(roots, ks, N, ns, y), S, EVR_LE(roots, w, y, hro), INJ(roots, ks, N, ns, y, RO_DST(roots, ks, hro)))
  +eS = Equal.trans(Nat, S, L2.nc(L2.dfs(1n+N, ks, ns), y), L2.nc(L2.dfs(1n+N, M.ksort(ks), ns), y), SK_NC(ks, N, ns, y),
    Equal.sym(Nat, L2.nc(L2.dfs(1n+N, M.ksort(ks), ns), y), L2.nc(L2.dfs(1n+N, ks, ns), y), L2.DK_KSORT(N, ks, ns, y)))
  +h2 = L2.LE_RW(S, L2.nc(L2.dfs(1n+N, L2.sk(ns, c), ns), y), M.nlink(ns, y), M.nlink(ns, y), eS, {==}, BOUND(N, c, ns, y, Q(N, c, ns, rt, N, hno, hvc)))
  Nt.le.trans(E, S, M.nlink(ns, y), h1, h2)

def CNT_ALL(ys: List<&2, L1.Ev>, +roots: List<&2, String>, +w: Fs.World, +h: {M.rt_ok(w, roots) == True{} : Bool}) -> {L1.cnt(ys, L1.evr(roots, w), Fs.nodes(w)) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{L1.Ev{+y, py}, +t}:
      +E = L1.ec(L1.evr(roots, w), y)
      +nl = M.nlink(Fs.nodes(w), y)
      L1.AND_TT(Bool.not(Nat.is_lt(nl, E)), L1.cnt(t, L1.evr(roots, w), Fs.nodes(w)),
        Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(nl, E), False{}, Nt.le.flip(E, nl, L1_BOUND(roots, w, h, y))),
        CNT_ALL(t, roots, w, h))

# L1: under rt_ok, the countdown walk (entries) and the plain walk (view)
# give the same entries, owner names included
def L1(+roots: List<&2, String>, +w: Fs.World, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {M.va_xs(M.vroots(roots, True{}, w, M.Va{[], []})) == M.va_xs(M.vroots(roots, False{}, w, M.Va{[], []})) : List<&2, Fs.Xe>}:
  L1.L1_EV(roots, w, CNT_ALL(L1.evr(roots, w), roots, w, h))
