# bridge-cli L8 (a): tar c's archive file F in the model. F (a good name
# missing from the current directory) resolves, following symlinks, to a
# miss in w (MISS) and to the new node L = nlen(nodes w) in
# W1 = M.mknode(w, cwd, F, NReg{m0, d0}) (HIT); so tar c's QPut of F makes
# W1 with new_meta(w, 438) and no data (WPUT0), and each QAppend extends
# F's data in place (WAPP). Worlds are taken apart (World{ns, ..}) so
# cwd/nodes/now compute.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../core.bend as Tar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./fsm1.bend as F1
import ./cl9.bend as C9
import ./cl11.bend as C11
import ./cl12.bend as C12

# resolving a good single name from d, either follow flag: the lookup in d
def RESG.c(+w: Fs.World, +d: Nat, +x: U32, +t: String, +fo: Bool, +h: {M.cname_ok(SCon{Chr{x}, t}) == True{} : Bool})
    -> {M.res(w, d, SCon{Chr{x}, t}, fo) == M.resolve(M.sym_fuel(), [SCon{Chr{x}, t}], M.lk(Fs.nodes(w), Fs.root(w), d, SCon{Chr{x}, t}), Fs.nodes(w), Fs.root(w), d, ".", d, fo) : M.Rv}:
  -V = M.Rv
  -L = List<&2, String>
  +S = {SCon{Chr{x}, t} : String}
  +ns = Fs.nodes(w)
  +rt = Fs.root(w)
  +SF = M.sym_fuel()
  +A = M.abs_start(M.is_ch(S, 47), rt, d)
  +hb = F1.cn_cb(S, h)
  +eA = Equal.cong(Bool, Nat, b => M.abs_start(b, rt, d), M.is_ch(S, 47), False{}, F1.cb_sl(x, t, hb))
  +e2 = Equal.cong(Nat, V, z => M.resolve(SF, M.comps(S), M.lk_head(ns, rt, z, M.comps(S)), ns, rt, z, ".", z, fo), A, d, eA)
  +e3 = Equal.cong(L, V, z => M.resolve(SF, z, M.lk_head(ns, rt, d, z), ns, rt, d, ".", d, fo), M.comps(S), [S], F1.comps1(S, hb, F1.cn_ne(S, h)))
  Equal.trans(V, M.res(w, d, S, fo), M.resolve(SF, M.comps(S), M.lk_head(ns, rt, d, M.comps(S)), ns, rt, d, ".", d, fo), M.resolve(SF, [S], M.lk(ns, rt, d, S), ns, rt, d, ".", d, fo), e2, e3)

def RESG(+w: Fs.World, +d: Nat, c: String, +fo: Bool, +h: {M.cname_ok(c) == True{} : Bool})
    -> {M.res(w, d, c, fo) == M.resolve(M.sym_fuel(), [c], M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c), Fs.nodes(w)), Fs.nodes(w), Fs.root(w), d, ".", d, fo) : M.Rv}:
  match c:
    case SNil{}:
      Arr.C1.Bool.clash.ft({M.res(w, d, SNil{}, fo) == M.resolve(M.sym_fuel(), [SNil{}], M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), SNil{}), Fs.nodes(w)), Fs.nodes(w), Fs.root(w), d, ".", d, fo) : M.Rv}, h)
    case SCon{Chr{+x}, +t}:
      +S = {SCon{Chr{x}, t} : String}
      +ns = Fs.nodes(w)
      +rt = Fs.root(w)
      Equal.trans(M.Rv, M.res(w, d, S, fo), M.resolve(M.sym_fuel(), [S], M.lk(ns, rt, d, S), ns, rt, d, ".", d, fo), M.resolve(M.sym_fuel(), [S], M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), S), ns), ns, rt, d, ".", d, fo),
        RESG.c(w, d, x, t, fo, h),
        Equal.cong(M.Lk, M.Rv, l => M.resolve(M.sym_fuel(), [S], l, ns, rt, d, ".", d, fo), M.lk(ns, rt, d, S), M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), S), ns), F1.LK(ns, rt, d, S, h)))

# F appended to kids that miss it is found at the end
def KFS(ks: List<&2, Fs.Kid>, +b: String, +L: Nat, +h: {M.kfind(ks, b) == None{} : Maybe<&2, Nat>}) -> {M.kfind(M.kapp(ks, Fs.Kid{b, L}), b) == Some{L} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{L}, M.kfind(Nil{}, b)), String.eq(b, b), True{}, F1.seq(b))
    case Con{Fs.Kid{+m, +i}, +t}:
      +e1 = C12.KFN1(String.eq(m, b), i, t, b, h)
      +e2 = C12.KFN2(String.eq(m, b), i, t, b, h)
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, b), Some{i}, M.kfind(M.kapp(t, Fs.Kid{b, L}), b)), M.kfind(M.kapp(t, Fs.Kid{b, L}), b), Some{L},
        Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{i}, M.kfind(M.kapp(t, Fs.Kid{b, L}), b)), String.eq(m, b), False{}, e1),
        KFS(t, b, L, e2))

# F misses in w
def MISS(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +F: String, +hc: {M.cname_ok(F) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), F)) == True{} : Bool})
    -> {M.res(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, wc, F, True{}) == M.VMiss{wc, F} : M.Rv}:
  +W : Fs.World = Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}
  +K = M.kfind(M.kids_of(M.nget(ns, wc)), F)
  Equal.trans(M.Rv, M.res(W, wc, F, True{}), M.resolve(M.sym_fuel(), [F], M.lk_find(K, ns), ns, wr, wc, ".", wc, True{}), M.VMiss{wc, F},
    RESG(W, wc, F, True{}, hc),
    Equal.cong(Maybe<&2, Nat>, M.Rv, k => M.resolve(M.sym_fuel(), [F], M.lk_find(k, ns), ns, wr, wc, ".", wc, True{}), K, None{}, C12.ISN(K, hf)))

# F is the new node L in W1
def HIT(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +hc: {M.cname_ok(F) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), F)) == True{} : Bool},
    +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> {M.res(Fs.World{C9.ns1(ns, wc, F, nw, m0, d0), wr, wc, us, gs, eu, eg, um, nw}, wc, F, True{}) == M.VHit{wc, F, M.nlen(ns)} : M.Rv}:
  +N1 = C9.ns1(ns, wc, F, nw, m0, d0)
  +W : Fs.World = Fs.World{N1, wr, wc, us, gs, eu, eg, um, nw}
  +L = M.nlen(ns)
  -K = Maybe<&2, Nat>
  +ks = M.kids_of(M.nget(ns, wc))
  +ek = Equal.trans(K, M.kfind(M.kids_of(M.nget(N1, wc)), F), M.kfind(M.kapp(ks, Fs.Kid{F, L}), F), Some{L},
    Equal.cong(List<&2, Fs.Kid>, K, z => M.kfind(z, F), M.kids_of(M.nget(N1, wc)), M.kapp(ks, Fs.Kid{F, L}), C11.KID1(ns, wc, F, nw, m0, d0, hd)),
    KFS(ks, F, L, C12.ISN(M.kfind(ks, F), hf)))
  +en = C12.NGL(ns, wc, F, nw, m0, d0, hd)
  Equal.trans(M.Rv, M.res(W, wc, F, True{}), M.resolve(M.sym_fuel(), [F], M.lk_find(M.kfind(M.kids_of(M.nget(N1, wc)), F), N1), N1, wr, wc, ".", wc, True{}), M.VHit{wc, F, L},
    RESG(W, wc, F, True{}, hc),
    Equal.trans(M.Rv, M.resolve(M.sym_fuel(), [F], M.lk_find(M.kfind(M.kids_of(M.nget(N1, wc)), F), N1), N1, wr, wc, ".", wc, True{}), M.resolve(M.sym_fuel(), [F], M.lk_node(M.nget(N1, L), L), N1, wr, wc, ".", wc, True{}), M.VHit{wc, F, L},
      Equal.cong(K, M.Rv, k => M.resolve(M.sym_fuel(), [F], M.lk_find(k, N1), N1, wr, wc, ".", wc, True{}), M.kfind(M.kids_of(M.nget(N1, wc)), F), Some{L}, ek),
      Equal.cong(Fs.Node, M.Rv, n => M.resolve(M.sym_fuel(), [F], M.lk_node(n, L), N1, wr, wc, ".", wc, True{}), M.nget(N1, L), Fs.NReg{m0, d0}, en)))

# tar c's QPut of F: W1 with new_meta(w, 438), no data
def WPUT0(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +F: String, +hc: {M.cname_ok(F) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), F)) == True{} : Bool})
    -> {Tar.wput(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, F, [], False{}) == C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, F, M.new_meta(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, 438), []) : Fs.World}:
  +W : Fs.World = Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}
  Equal.cong(M.Rv, Fs.World, r => Tar.wp_rv(r, W, [], False{}), M.res(W, wc, F, True{}), M.VMiss{wc, F}, MISS(ns, wr, wc, us, gs, eu, eg, um, nw, F, hc, hf))

# appending past c's update: the update at the end commutes
def NSA(xs: List<&2, Fs.Node>, +x0: Fs.Node, +x1: Fs.Node) -> {M.nset(M.napp(xs, [x0]), M.nlen(xs), x1) == M.napp(xs, [x1]) : List<&2, Fs.Node>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => h <> z, M.nset(M.napp(t, [x0]), M.nlen(t), x1), M.napp(t, [x1]), NSA(t, x0, x1))

def NSW(xs: List<&2, Fs.Node>, c: Nat, +a: Fs.Node, +x0: Fs.Node, +x1: Fs.Node, +h: {Nat.is_lt(c, M.nlen(xs)) == True{} : Bool})
    -> {M.nset(M.nset(M.napp(xs, [x0]), c, a), M.nlen(xs), x1) == M.nset(M.napp(xs, [x1]), c, a) : List<&2, Fs.Node>}:
  match xs c:
    case Nil{} c:
      Nt.clash.lt0({M.nset(M.nset(M.napp(Nil{}, [x0]), c, a), M.nlen(Nil{}), x1) == M.nset(M.napp(Nil{}, [x1]), c, a) : List<&2, Fs.Node>}, c, h)
    case Con{hd, t} 0n:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => a <> z, M.nset(M.napp(t, [x0]), M.nlen(t), x1), M.napp(t, [x1]), NSA(t, x0, x1))
    case Con{+hd, t} 1n+p:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => hd <> z, M.nset(M.nset(M.napp(t, [x0]), p, a), M.nlen(t), x1), M.nset(M.napp(t, [x1]), p, a), NSW(t, p, a, x0, x1, h))

# W1's node list with F's data replaced
def NS1D(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +d1: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool})
    -> {M.nset(C9.ns1(ns, c, F, t, m0, d0), M.nlen(ns), Fs.NReg{m0, d1}) == C9.ns1(ns, c, F, t, m0, d1) : List<&2, Fs.Node>}:
  +k : Fs.Kid = Fs.Kid{F, M.nlen(ns)}
  +x0 : Fs.Node = Fs.NReg{m0, d0}
  +x1 : Fs.Node = Fs.NReg{m0, d1}
  -N = List<&2, Fs.Node>
  +a0 = M.n_addkid(M.nget(M.napp(ns, [x0]), c), t, k)
  +a1 = M.n_addkid(M.nget(M.napp(ns, [x1]), c), t, k)
  +ea = Equal.trans(Fs.Node, a0, M.n_addkid(M.nget(ns, c), t, k), a1,
    Equal.cong(Fs.Node, Fs.Node, z => M.n_addkid(z, t, k), M.nget(M.napp(ns, [x0]), c), M.nget(ns, c), C12.EG(ns, c, m0, d0, hd)),
    Equal.cong(Fs.Node, Fs.Node, z => M.n_addkid(z, t, k), M.nget(ns, c), M.nget(M.napp(ns, [x1]), c), Equal.sym(Fs.Node, M.nget(M.napp(ns, [x1]), c), M.nget(ns, c), C12.EG(ns, c, m0, d1, hd))))
  Equal.trans(N, M.nset(M.nset(M.napp(ns, [x0]), c, a0), M.nlen(ns), x1), M.nset(M.napp(ns, [x1]), c, a0), M.nset(M.napp(ns, [x1]), c, a1),
    NSW(ns, c, a0, x0, x1, C12.CLT(ns, c, hd)),
    Equal.cong(Fs.Node, N, z => M.nset(M.napp(ns, [x1]), c, z), a0, a1, ea))

# tar c's QAppend to F: F's data extended
def WAPP(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +bs: List<&2, U32>, +hc: {M.cname_ok(F) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), F)) == True{} : Bool},
    +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> {Tar.wput(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, F, m0, d0), F, bs, True{}) == C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, F, m0, List.append(&2, U32, d0, bs)) : Fs.World}:
  +N1 = C9.ns1(ns, wc, F, nw, m0, d0)
  +W : Fs.World = Fs.World{N1, wr, wc, us, gs, eu, eg, um, nw}
  +L = M.nlen(ns)
  +d1 = List.append(&2, U32, d0, bs)
  Equal.trans(Fs.World, Tar.wput(W, F, bs, True{}), Tar.wp_node(M.nget(N1, L), W, L, bs, True{}), Fs.World{C9.ns1(ns, wc, F, nw, m0, d1), wr, wc, us, gs, eu, eg, um, nw},
    Equal.cong(M.Rv, Fs.World, r => Tar.wp_rv(r, W, bs, True{}), M.res(W, wc, F, True{}), M.VHit{wc, F, L}, HIT(ns, wr, wc, us, gs, eu, eg, um, nw, F, m0, d0, hc, hf, hd)),
    Equal.trans(Fs.World, Tar.wp_node(M.nget(N1, L), W, L, bs, True{}), Fs.World{M.nset(N1, L, Fs.NReg{m0, d1}), wr, wc, us, gs, eu, eg, um, nw}, Fs.World{C9.ns1(ns, wc, F, nw, m0, d1), wr, wc, us, gs, eu, eg, um, nw},
      Equal.cong(Fs.Node, Fs.World, n => Tar.wp_node(n, W, L, bs, True{}), M.nget(N1, L), Fs.NReg{m0, d0}, C12.NGL(ns, wc, F, nw, m0, d0, hd)),
      Equal.cong(List<&2, Fs.Node>, Fs.World, z => Fs.World{z, wr, wc, us, gs, eu, eg, um, nw}, M.nset(N1, L, Fs.NReg{m0, d1}), C9.ns1(ns, wc, F, nw, m0, d1), NS1D(ns, wc, F, nw, m0, d0, d1, hd))))
