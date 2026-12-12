# bridge-cli L10, part 4: the roots' views in tar c's world with its
# archive F, W1 = M.mknode(w, cwd, F, NReg{m0, d0}), are w's: entries,
# view and expect at W1 equal those at w (rt_ok(w, roots); nothing about
# F needed: the roots are found in cwd's old names, so the appended name
# changes no lookup). vroots is vw over rk(roots, cwd's kids) at fuel
# 1 + nlen (fsm23 VROOTS_VW); at W1: nlen one more (NL1), cwd's kids
# gained Kid{F, nlen} (KID1), rk unchanged (RKA); cl8.FRAME + cl9.AGV +
# cl10.AVW move the walk from ns1 to ns at fuel 2 + nlen; fsm8 VWF/VFU +
# fsm23 VF_RK drop the extra level.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./fsm1.bend as F1
import ./fsm7.bend as F7
import ./fsm8.bend as F8
import ./fsm11.bend as F11
import ./fsm23.bend as F23
import ./cl8.bend as C8
import ./cl9.bend as C9
import ./cl10.bend as C10

def ADD1(x: Nat) -> {Nat.add(x, 1n) == 1n+x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %ADD1(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

def NAPP_LEN(xs: List<&2, Fs.Node>, +n: Fs.Node) -> {M.nlen(M.napp(xs, [n])) == 1n+M.nlen(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(M.napp(t, [n])), 1n+M.nlen(t), NAPP_LEN(t, n))

def NSET_LEN(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node) -> {M.nlen(M.nset(xs, i, n)) == M.nlen(xs) : Nat}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, +t}, 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, M.nlen(M.nset(t, p, n)), M.nlen(t), NSET_LEN(t, p, n))

def NGS(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node, +h: {M.is_dir(M.nget(xs, i)) == True{} : Bool}) -> {M.nget(M.nset(xs, i, n), i) == n : Fs.Node}:
  match xs, i:
    case Nil{}, i:
      Arr.C1.Bool.clash.ft({Fs.NFree{} == n : Fs.Node}, h)
    case Con{h0, t}, 0n:
      {==}
    case Con{h0, t}, 1n+p:
      NGS(t, p, n, h)

def DNF(y: Fs.Node, +h: {M.is_dir(y) == True{} : Bool}) -> {M.is_free(y) == False{} : Bool}:
  match y:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NReg{m, d}) == False{} : Bool}, h)
    case Fs.NSym{m, s}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NSym{m, s}) == False{} : Bool}, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NFifo{m}) == False{} : Bool}, h)
    case Fs.NDev{m, b, x, z}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NDev{m, b, x, z}) == False{} : Bool}, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.is_free(Fs.NFree{}) == False{} : Bool}, h)

def KA(y: Fs.Node, +t: U64.U64, +k: Fs.Kid, +h: {M.is_dir(y) == True{} : Bool}) -> {M.kids_of(M.n_addkid(y, t, k)) == M.kapp(M.kids_of(y), k) : List<&2, Fs.Kid>}:
  match y:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.kids_of(Fs.NReg{m, d}) == M.kapp([], k) : List<&2, Fs.Kid>}, h)
    case Fs.NSym{m, s}:
      Arr.C1.Bool.clash.ft({M.kids_of(Fs.NSym{m, s}) == M.kapp([], k) : List<&2, Fs.Kid>}, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.kids_of(Fs.NFifo{m}) == M.kapp([], k) : List<&2, Fs.Kid>}, h)
    case Fs.NDev{m, b, x, z}:
      Arr.C1.Bool.clash.ft({M.kids_of(Fs.NDev{m, b, x, z}) == M.kapp([], k) : List<&2, Fs.Kid>}, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.kids_of(Fs.NFree{}) == M.kapp([], k) : List<&2, Fs.Kid>}, h)

# ns1 has one node more
def NL1(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>) -> {M.nlen(C9.ns1(ns, c, F, t, m0, d0)) == 1n+M.nlen(ns) : Nat}:
  +xs = M.napp(ns, [Fs.NReg{m0, d0}])
  Equal.trans(Nat, M.nlen(M.nset(xs, c, M.n_addkid(M.nget(xs, c), t, Fs.Kid{F, M.nlen(ns)}))), M.nlen(xs), 1n+M.nlen(ns),
    NSET_LEN(xs, c, M.n_addkid(M.nget(xs, c), t, Fs.Kid{F, M.nlen(ns)})), NAPP_LEN(ns, Fs.NReg{m0, d0}))

# c's kids in ns1: F appended
def KID1(+ns: List<&2, Fs.Node>, +c: Nat, +F: String, +t: U64.U64, +m0: Fs.Meta, +d0: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, c)) == True{} : Bool})
    -> {M.kids_of(M.nget(C9.ns1(ns, c, F, t, m0, d0), c)) == M.kapp(M.kids_of(M.nget(ns, c)), Fs.Kid{F, M.nlen(ns)}) : List<&2, Fs.Kid>}:
  +xs = M.napp(ns, [Fs.NReg{m0, d0}])
  +k : Fs.Kid = Fs.Kid{F, M.nlen(ns)}
  +eg = C9.G2(ns, [Fs.NReg{m0, d0}], c, C10.NF_LT(ns, c, DNF(M.nget(ns, c), hd)))
  +hd2 = Equal.trans(Bool, M.is_dir(M.nget(xs, c)), M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), M.nget(xs, c), M.nget(ns, c), eg), hd)
  Equal.trans(List<&2, Fs.Kid>, M.kids_of(M.nget(M.nset(xs, c, M.n_addkid(M.nget(xs, c), t, k)), c)), M.kids_of(M.n_addkid(M.nget(xs, c), t, k)), M.kapp(M.kids_of(M.nget(ns, c)), k),
    Equal.cong(Fs.Node, List<&2, Fs.Kid>, z => M.kids_of(z), M.nget(M.nset(xs, c, M.n_addkid(M.nget(xs, c), t, k)), c), M.n_addkid(M.nget(xs, c), t, k), NGS(xs, c, M.n_addkid(M.nget(xs, c), t, k), hd2)),
    Equal.trans(List<&2, Fs.Kid>, M.kids_of(M.n_addkid(M.nget(xs, c), t, k)), M.kids_of(M.n_addkid(M.nget(ns, c), t, k)), M.kapp(M.kids_of(M.nget(ns, c)), k),
      Equal.cong(Fs.Node, List<&2, Fs.Kid>, z => M.kids_of(M.n_addkid(z, t, k)), M.nget(xs, c), M.nget(ns, c), eg),
      KA(M.nget(ns, c), t, k, hd)))

def KFA.c(c: Bool, +i: Nat, +t: List<&2, Fs.Kid>, +k: Fs.Kid, +b: String, +h: {Maybe.is_some(&2, Nat, Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(t, b))) == True{} : Bool},
    ih: @+h2: {Maybe.is_some(&2, Nat, M.kfind(t, b)) == True{} : Bool} -> {M.kfind(M.kapp(t, k), b) == M.kfind(t, b) : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(M.kapp(t, k), b)) == Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(t, b)) : Maybe<&2, Nat>}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih(h)

# a name found in ks is found the same past an appended kid
def KFA(ks: List<&2, Fs.Kid>, +b: String, +k: Fs.Kid, +h: {Maybe.is_some(&2, Nat, M.kfind(ks, b)) == True{} : Bool}) -> {M.kfind(M.kapp(ks, k), b) == M.kfind(ks, b) : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.kfind(M.kapp([], k), b) == M.kfind([], b) : Maybe<&2, Nat>}, h)
    case Con{Fs.Kid{+m, +i}, +t}:
      KFA.c(String.eq(m, b), i, t, k, b, h, +h2 => KFA(t, b, k, h2))

# the roots' kids are the same past an appended kid
def RKA(roots: List<&2, String>, +ks: List<&2, Fs.Kid>, +k: Fs.Kid, +h: {M.roots_ok(roots, ks) == True{} : Bool}) -> {F23.rk(roots, M.kapp(ks, k)) == F23.rk(roots, ks) : List<&2, Fs.Kid>}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +S = Maybe.is_some(&2, Nat, M.kfind(ks, b))
      +A = Bool.and(M.cname_ok(b), S)
      +B = Bool.and(M.sfresh(t, b), M.roots_ok(t, ks))
      -L = List<&2, Fs.Kid>
      Equal.trans(L, F23.rk_c(M.kfind(M.kapp(ks, k), b), b, F23.rk(t, M.kapp(ks, k))), F23.rk_c(M.kfind(ks, b), b, F23.rk(t, M.kapp(ks, k))), F23.rk_c(M.kfind(ks, b), b, F23.rk(t, ks)),
        Equal.cong(Maybe<&2, Nat>, L, z => F23.rk_c(z, b, F23.rk(t, M.kapp(ks, k))), M.kfind(M.kapp(ks, k), b), M.kfind(ks, b), KFA(ks, b, k, F1.andr(M.cname_ok(b), S, F1.andl(A, B, h)))),
        Equal.cong(L, L, z => F23.rk_c(M.kfind(ks, b), b, z), F23.rk(t, M.kapp(ks, k)), F23.rk(t, ks), RKA(t, ks, k, F1.andr(M.sfresh(t, b), M.roots_ok(t, ks), F1.andr(A, B, h)))))

def ALLCN_RO(rs: List<&2, String>, +ks: List<&2, Fs.Kid>, +h: {M.roots_ok(rs, ks) == True{} : Bool}) -> {F7.all_cn(rs) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+r, +t}:
      +A = Bool.and(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)))
      +B = Bool.and(M.sfresh(t, r), M.roots_ok(t, ks))
      F11.ANDT(M.cname_ok(r), F7.all_cn(t), F1.andl(M.cname_ok(r), Maybe.is_some(&2, Nat, M.kfind(ks, r)), F1.andl(A, B, h)),
        ALLCN_RO(t, ks, F1.andr(M.sfresh(t, r), M.roots_ok(t, ks), F1.andr(A, B, h))))

# VIEWS: the roots' walk in W1 (nodes ns1) is the walk in w
def VIEWS(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +cd: Bool, +acc: M.Va,
    +h: {M.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool})
    -> {M.vroots(roots, cd, Fs.World{C9.ns1(ns, wc, F, nw, m0, d0), wr, wc, us, gs, eu, eg, um, nw}, acc) == M.vroots(roots, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc) : M.Va}:
  +W : Fs.World = Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}
  +N1 = C9.ns1(ns, wc, F, nw, m0, d0)
  +W1 : Fs.World = Fs.World{N1, wr, wc, us, gs, eu, eg, um, nw}
  +L = M.nlen(ns)
  +nr = M.nget(ns, wr)
  +nc = M.nget(ns, wc)
  +ks = M.kids_of(nc)
  +R = F23.rk(roots, ks)
  -K = List<&2, Fs.Kid>
  +A = Bool.and(M.is_dir(nr), M.is_dir(nc))
  +V = Bool.and(M.vfull(L, M.subkids(nr), ns), M.vfull(L, M.subkids(nc), ns))
  +B = Bool.and(M.nodes_ok(ns, ns, 0n, wr), V)
  +RO = M.roots_ok(roots, ks)
  +hfs = F1.andl(M.fs_ok(W), M.ids_ok(W), F1.andl(Bool.and(M.fs_ok(W), M.ids_ok(W)), RO, h))
  +hro = F1.andr(Bool.and(M.fs_ok(W), M.ids_ok(W)), RO, h)
  +hd = F1.andr(M.is_dir(nr), M.is_dir(nc), F1.andl(A, B, hfs))
  +hvc = F1.andr(M.vfull(L, M.subkids(nr), ns), M.vfull(L, M.subkids(nc), ns), F1.andr(M.nodes_ok(ns, ns, 0n, wr), V, F1.andr(A, B, hfs)))
  +hcn = ALLCN_RO(roots, ks, hro)
  +hcn1 = ALLCN_RO(roots, ks, hro)
  # W1: VROOTS_VW, then fuel 2 + L and the old kids
  +e1 = F23.VROOTS_VW(roots, cd, W1, acc, hcn)
  +eL = NL1(ns, wc, F, nw, m0, d0)
  +eK = Equal.trans(K, F23.rk(roots, M.kids_of(M.nget(N1, wc))), F23.rk(roots, M.kapp(ks, Fs.Kid{F, L})), R,
    Equal.cong(K, K, z => F23.rk(roots, z), M.kids_of(M.nget(N1, wc)), M.kapp(ks, Fs.Kid{F, L}), KID1(ns, wc, F, nw, m0, d0, hd)),
    RKA(roots, ks, Fs.Kid{F, L}, hro))
  +e2 = Equal.trans(M.Va, M.vw(1n+M.nlen(N1), F23.rk(roots, M.kids_of(M.nget(N1, wc))), cd, W1, "", acc), M.vw(1n+(1n+L), F23.rk(roots, M.kids_of(M.nget(N1, wc))), cd, W1, "", acc), M.vw(1n+(1n+L), R, cd, W1, "", acc),
    Equal.cong(Nat, M.Va, z => M.vw(1n+z, F23.rk(roots, M.kids_of(M.nget(N1, wc))), cd, W1, "", acc), M.nlen(N1), 1n+L, eL),
    Equal.cong(K, M.Va, z => M.vw(1n+(1n+L), z, cd, W1, "", acc), F23.rk(roots, M.kids_of(M.nget(N1, wc))), R, eK))
  # the frame: ns1 -> ns
  +e3 = C8.FRAME(1n+(1n+L), R, cd, "", acc, ns, N1, wr, wc, us, gs, eu, eg, um, nw, C9.AGV(1n+(1n+L), R, ns, wc, F, nw, m0, d0, C10.AVW(1n+(1n+L), W, roots, h)))
  # w: one level less
  +hv0 = F23.VF_RK(roots, ns, wc, hd, hvc)
  +hv1 = Equal.trans(Bool, M.vfull(1n+L, R, ns), M.vfull(Nat.add(L, 1n), R, ns), True{},
    Equal.cong(Nat, Bool, z => M.vfull(z, R, ns), 1n+L, Nat.add(L, 1n), Equal.sym(Nat, Nat.add(L, 1n), 1n+L, ADD1(L))), F8.VFU(L, R, 1n, ns, hv0))
  +e4 = Equal.trans(M.Va, M.vw(1n+(1n+L), R, cd, W, "", acc), M.vw(Nat.add(1n+L, 1n), R, cd, W, "", acc), M.vw(1n+L, R, cd, W, "", acc),
    Equal.cong(Nat, M.Va, z => M.vw(z, R, cd, W, "", acc), 1n+(1n+L), Nat.add(1n+L, 1n), Equal.sym(Nat, Nat.add(1n+L, 1n), 1n+(1n+L), ADD1(1n+L))),
    F8.VWF(1n+L, R, 1n, cd, W, "", acc, hv1))
  +e5 = Equal.sym(M.Va, M.vroots(roots, cd, W, acc), M.vw(1n+L, R, cd, W, "", acc), F23.VROOTS_VW(roots, cd, W, acc, hcn1))
  Equal.trans(M.Va, M.vroots(roots, cd, W1, acc), M.vw(1n+M.nlen(N1), F23.rk(roots, M.kids_of(M.nget(N1, wc))), cd, W1, "", acc), M.vroots(roots, cd, W, acc), e1,
    Equal.trans(M.Va, M.vw(1n+M.nlen(N1), F23.rk(roots, M.kids_of(M.nget(N1, wc))), cd, W1, "", acc), M.vw(1n+(1n+L), R, cd, W1, "", acc), M.vroots(roots, cd, W, acc), e2,
      Equal.trans(M.Va, M.vw(1n+(1n+L), R, cd, W1, "", acc), M.vw(1n+(1n+L), R, cd, W, "", acc), M.vroots(roots, cd, W, acc), e3,
        Equal.trans(M.Va, M.vw(1n+(1n+L), R, cd, W, "", acc), M.vw(1n+L, R, cd, W, "", acc), M.vroots(roots, cd, W, acc), e4, e5))))

# tar c's world with its archive F (in the current directory, data d0, metadata m0)
def W1(+w: Fs.World, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>) -> Fs.World:
  M.mknode(w, Fs.cwd(w), F, Fs.NReg{m0, d0})

def VW1(w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +cd: Bool, +acc: M.Va, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {M.vroots(roots, cd, W1(w, F, m0, d0), acc) == M.vroots(roots, cd, w, acc) : M.Va}:
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      VIEWS(ns, wr, wc, us, gs, eu, eg, um, nw, roots, F, m0, d0, cd, acc, h)

def ENT(+w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {M.entries(W1(w, F, m0, d0), roots) == M.entries(w, roots) : List<&2, Fs.Xe>}:
  Equal.cong(M.Va, List<&2, Fs.Xe>, z => List.reverse(&2, Fs.Xe, M.va_xs(z)), M.vroots(roots, True{}, W1(w, F, m0, d0), M.Va{[], []}), M.vroots(roots, True{}, w, M.Va{[], []}), VW1(w, roots, F, m0, d0, True{}, M.Va{[], []}, h))

def VIEW(+w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {M.view(W1(w, F, m0, d0), roots) == M.view(w, roots) : List<&2, Fs.Ent>}:
  Equal.cong(M.Va, List<&2, Fs.Ent>, z => M.ents(M.va_xs(z), []), M.vroots(roots, False{}, W1(w, F, m0, d0), M.Va{[], []}), M.vroots(roots, False{}, w, M.Va{[], []}), VW1(w, roots, F, m0, d0, False{}, M.Va{[], []}, h))

def EXP.w(w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +e: {M.view(W1(w, F, m0, d0), roots) == M.view(w, roots) : List<&2, Fs.Ent>})
    -> {M.expect(W1(w, F, m0, d0), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}:
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      -E = List<&2, Fs.Ent>
      Equal.cong(E, E, z => Bool.pick(E, U32.is_eq(eu, 0), z, M.ekx(M.unpriv_ents(z, eu, eg, []), M.acct_name(us, eu), M.acct_name(gs, eg))),
        M.view(W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, F, m0, d0), roots), M.view(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots), e)

def EXP(+w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +d0: List<&2, U32>, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {M.expect(W1(w, F, m0, d0), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}:
  EXP.w(w, roots, F, m0, d0, VIEW(w, roots, F, m0, d0, h))
