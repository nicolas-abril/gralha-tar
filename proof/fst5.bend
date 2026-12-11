# all_inside, the replay's steps: each request the machine makes, replayed
# on the model, keeps the ghost handles walking to their directories and
# logs only changes inside, none followed.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fst4.bend as G
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

# A safe name resolves by lookup
# ------------------------------

def ORR(a: Bool, +b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == False{} : Bool}, h)
    case False{}:
      h

def ns_sl(+x: U32, +t: String, +h: {T.nslnul(SCon{Chr{x}, t}) == True{} : Bool}) -> {U32.is_eq(x, 47) == False{} : Bool}:
  +a = Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))
  ORR(U32.is_eq(x, 0), U32.is_eq(x, 47), G.NOTT(a, F1.andl(Bool.not(a), T.nslnul(t), h)))

def ns_tl(+x: U32, +t: String, +h: {T.nslnul(SCon{Chr{x}, t}) == True{} : Bool}) -> {T.nslnul(t) == True{} : Bool}:
  F1.andr(Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))), T.nslnul(t), h)

def sp1s(s: String, +cur: String, +acc: List<&2, String>, +h: {T.nslnul(s) == True{} : Bool}) -> {M.sp(s, cur, acc) == List.reverse(&2, String, M.push(M.srev(s, cur), acc)) : List<&2, String>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      F1.sp_go(x, t, cur, acc, ns_sl(x, t, h), sp1s(t, SCon{Chr{x}, cur}, acc, ns_tl(x, t, h)))

def comps1s(s: String, +h: {T.nslnul(s) == True{} : Bool}, +hn: {String.is_empty(s) == False{} : Bool}) -> {M.comps(s) == [s] : List<&2, String>}:
  match s:
    case SNil{}:
      Arr.C1.Bool.clash.tf({M.comps(SNil{}) == [SNil{}] : List<&2, String>}, hn)
    case SCon{+c, +t}:
      -L = List<&2, String>
      +S = {SCon{c, t} : String}
      +R = M.srev(t, SCon{c, ""})
      +e1 = sp1s(S, "", [], h)
      +e2 = F1.push_ne(R, [], F1.srev_ne(t, c, ""))
      +e3 = Equal.trans(String, M.srev(R, ""), M.srev("", String.append(S, "")), S, F1.srev2(S, "", ""), F1.sapp0(S))
      Equal.trans(L, M.sp(S, "", []), List.reverse(&2, String, M.push(R, [])), [S], e1,
        Equal.trans(L, List.reverse(&2, String, M.push(R, [])), List.reverse(&2, String, [M.srev(R, "")]), [S],
          Equal.cong(L, L, z => List.reverse(&2, String, z), M.push(R, []), [M.srev(R, "")], e2),
          Equal.cong(String, L, z => [z], M.srev(R, ""), S, e3)))

def sc_ne(+s: String, +h: {T.safe_c(s) == True{} : Bool}) -> {String.is_empty(s) == False{} : Bool}:
  G.NOTT(String.is_empty(s), F1.andl(Bool.not(String.is_empty(s)), T.nslnul(s), F1.andl(Bool.and(Bool.not(String.is_empty(s)), T.nslnul(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))), h)))

def sc_nl(+s: String, +h: {T.safe_c(s) == True{} : Bool}) -> {T.nslnul(s) == True{} : Bool}:
  F1.andr(Bool.not(String.is_empty(s)), T.nslnul(s), F1.andl(Bool.and(Bool.not(String.is_empty(s)), T.nslnul(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))), h))

def sc_dots(+s: String, +h: {T.safe_c(s) == True{} : Bool}) -> {Bool.or(M.is_dot(s), M.is_dotdot(s)) == False{} : Bool}:
  G.NOTT(Bool.or(M.is_dot(s), M.is_dotdot(s)), F1.andr(Bool.and(Bool.not(String.is_empty(s)), T.nslnul(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))), h))

def RESs.c(+w: Fs.World, +d: Nat, +x: U32, +t: String, +h: {T.safe_c(SCon{Chr{x}, t}) == True{} : Bool}) -> {M.res(w, d, SCon{Chr{x}, t}, False{}) == F1.rv_lk(M.lk(Fs.nodes(w), Fs.root(w), d, SCon{Chr{x}, t}), d, SCon{Chr{x}, t}) : M.Rv}:
  -V = M.Rv
  -L = List<&2, String>
  +S = {SCon{Chr{x}, t} : String}
  +ns = Fs.nodes(w)
  +rt = Fs.root(w)
  +F = M.sym_fuel()
  +A = M.abs_start(M.is_ch(S, 47), rt, d)
  +hb = sc_nl(S, h)
  +eA = Equal.cong(Bool, Nat, b => M.abs_start(b, rt, d), M.is_ch(S, 47), False{}, ns_sl(x, t, hb))
  +e2 = Equal.cong(Nat, V, z => M.resolve(F, M.comps(S), M.lk_head(ns, rt, z, M.comps(S)), ns, rt, z, ".", z, False{}), A, d, eA)
  +e3 = Equal.cong(L, V, z => M.resolve(F, z, M.lk_head(ns, rt, d, z), ns, rt, d, ".", d, False{}), M.comps(S), [S], comps1s(S, hb, sc_ne(S, h)))
  Equal.trans(V, M.res(w, d, S, False{}), M.resolve(F, M.comps(S), M.lk_head(ns, rt, d, M.comps(S)), ns, rt, d, ".", d, False{}), F1.rv_lk(M.lk(ns, rt, d, S), d, S), e2,
    Equal.trans(V, M.resolve(F, M.comps(S), M.lk_head(ns, rt, d, M.comps(S)), ns, rt, d, ".", d, False{}), M.resolve(F, [S], M.lk(ns, rt, d, S), ns, rt, d, ".", d, False{}), F1.rv_lk(M.lk(ns, rt, d, S), d, S), e3,
      F1.RS1(M.lk(ns, rt, d, S), ns, rt, d, S)))

def RESs(+w: Fs.World, +d: Nat, c: String, +h: {T.safe_c(c) == True{} : Bool}) -> {M.res(w, d, c, False{}) == F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), c), Fs.nodes(w)), d, c) : M.Rv}:
  match c:
    case SNil{}:
      Arr.C1.Bool.clash.ft({M.res(w, d, SNil{}, False{}) == F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), d)), SNil{}), Fs.nodes(w)), d, SNil{}) : M.Rv}, h)
    case SCon{Chr{+x}, +t}:
      +S = {SCon{Chr{x}, t} : String}
      +ns = Fs.nodes(w)
      Equal.trans(M.Rv, M.res(w, d, S, False{}), F1.rv_lk(M.lk(ns, Fs.root(w), d, S), d, S), F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), S), ns), d, S), RESs.c(w, d, x, t, h),
        Equal.cong(M.Lk, M.Rv, l => F1.rv_lk(l, d, S), M.lk(ns, Fs.root(w), d, S), M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), S), ns), F1.LKN(M.is_dot(S), M.is_dotdot(S), ns, Fs.root(w), d, S, sc_dots(S, h))))

def ATRs(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +hc: {T.safe_c(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}) -> {M.at(ps, D, c, False{}) == F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c), Fs.nodes(M.ps_w(ps))), d, c) : M.Rv}:
  Equal.trans(M.Rv, M.at(ps, D, c, False{}), M.res(M.ps_w(ps), d, c, False{}), F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c), Fs.nodes(M.ps_w(ps))), d, c),
    F2.AT(ps, D, d, c, False{}, hD), RESs(M.ps_w(ps), d, c, hc))

# The model's changes keep the ghost handles
# ------------------------------------------

def GW_MKN(w: Fs.World, +fds: List<&2, M.Fd>, +D: Nat, +nm: String, +n: Fs.Node, +gs: List<&2, T.Gh>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.Ps{M.mknode(w, D, nm, n), fds}) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}:
      +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
      +W1 = {Fs.World{M.napp(ns, [n]), r, cw, us, gs2, u, g, k, t} : Fs.World}
      +h1 = G.GW(G.CApp{n}, W0, fds, gs, {==}, G.GPRE(G.CApp{n}, gs, M.Ps{W0, fds}, {==}), h)
      +ch = {G.CAdd{D, t, Fs.Kid{nm, M.nlen(ns)}} : G.Chg}
      G.GW(ch, W1, fds, gs, {==}, G.GPRE(ch, gs, M.Ps{W1, fds}, {==}), h1)

def GW_ADD(w: Fs.World, +fds: List<&2, M.Fd>, +D: Nat, +nm: String, +i: Nat, +gs: List<&2, T.Gh>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.Ps{M.addkid(w, D, nm, i), fds}) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}:
      +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
      +ch = {G.CAdd{D, t, Fs.Kid{nm, i}} : G.Chg}
      G.GW(ch, W0, fds, gs, {==}, G.GPRE(ch, gs, M.Ps{W0, fds}, {==}), h)

def GW_META(ps: M.Ps, +i: Nat, +gs: List<&2, T.Gh>, +ch: Bool, +uid: U32, +gid: U32, +cm: Bool, +md: U32, +mt: U64.U64, +ns2: U32, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.meta_at(ps, i, ch, uid, gid, cm, md, mt, ns2))) == True{} : Bool}:
  match ps:
    case M.Ps{w, +fds}:
      match w:
        case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}:
          +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
          +n = M.nget(ns, i)
          +c = {G.CMeta{i, M.meta_set(M.meta_of(n), M.is_root(W0), ch, uid, gid, Bool.and(cm, Bool.not(M.is_sym(n))), md, mt, ns2)} : G.Chg}
          G.GW(c, W0, fds, gs, {==}, G.GPRE(c, gs, M.Ps{W0, fds}, {==}), h)

def P_NEWAT(ps: M.Ps, rv: M.Rv, +n: Fs.Node, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.new_at(rv, ps, n))) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      match rv:
        case M.VHit{a, b, c}:
          h
        case M.VMiss{+D, +nm}:
          GW_MKN(w, fds, D, nm, n, gs, h)
        case M.VErr{e}:
          h

def P_MKNOD(dn: Bool, +rv: M.Rv, +ps: M.Ps, +n: Fs.Node, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.mknod_go(dn, rv, ps, n))) == True{} : Bool}:
  match dn:
    case True{}:
      h
    case False{}:
      P_NEWAT(ps, rv, n, gs, h)

def P_LNEW(ps: M.Ps, rv: M.Rv, +i: Nat, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.lnk_new(rv, ps, i))) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      match rv:
        case M.VHit{a, b, c}:
          h
        case M.VMiss{+D, +nm}:
          GW_ADD(w, fds, D, nm, i, gs, h)
        case M.VErr{e}:
          h

def P_LOLD(dir: Bool, +rv: M.Rv, +ps: M.Ps, +i: Nat, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.lnk_old(dir, rv, ps, i))) == True{} : Bool}:
  match dir:
    case True{}:
      h
    case False{}:
      P_LNEW(ps, rv, i, gs, h)

def P_LINK(ov: M.Rv, +nv: M.Rv, +ps: M.Ps, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.lnk_rv(ov, nv, ps))) == True{} : Bool}:
  match ov:
    case M.VHit{a, b, +i}:
      P_LOLD(M.is_dir(M.nget(Fs.nodes(M.ps_w(ps)), i)), nv, ps, i, gs, h)
    case M.VMiss{a, b}:
      h
    case M.VErr{e}:
      h

def P_LMETA(rv: M.Rv, +ps: M.Ps, +gs: List<&2, T.Gh>, +ch: Bool, +uid: U32, +gid: U32, +cm: Bool, +md: U32, +mt: U64.U64, +ns2: U32, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.lm_rv(rv, ps, ch, uid, gid, cm, md, mt, ns2))) == True{} : Bool}:
  match rv:
    case M.VHit{a, b, +i}:
      GW_META(ps, i, gs, ch, uid, gid, cm, md, mt, ns2, h)
    case M.VMiss{a, b}:
      h
    case M.VErr{e}:
      h

def P_FMETA(f: M.Fd, +ps: M.Ps, +gs: List<&2, T.Gh>, +ch: Bool, +uid: U32, +gid: U32, +md: U32, +mt: U64.U64, +ns2: U32, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.fm_fd(f, ps, ch, uid, gid, md, mt, ns2))) == True{} : Bool}:
  match f:
    case M.FdOpen{+i, wr, off}:
      GW_META(ps, i, gs, ch, uid, gid, True{}, md, mt, ns2, h)
    case M.FdNone{}:
      h

def P_WR(ps: M.Ps, f: M.Fd, +fd: Nat, +bs: List<&2, U32>, +gs: List<&2, T.Gh>, +hn: {T.gnot(gs, fd) == True{} : Bool}, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.wr_fd(f, ps, fd, bs))) == True{} : Bool}:
  match ps:
    case M.Ps{w, +fds}:
      match w:
        case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}:
          match f:
            case M.FdOpen{+i, True{}, +off}:
              +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
              +c = {G.CWr{i, t, off, bs} : G.Chg}
              +W1 = {Fs.World{M.nset(ns, i, M.wr_node(M.nget(ns, i), t, off, bs)), r, cw, us, gs2, u, g, k, t} : Fs.World}
              G.GW_FSET(W1, fds, fd, M.FdOpen{i, True{}, Nat.add(off, List.length(&2, U32, bs))}, gs, hn,
                G.GW(c, W0, fds, gs, {==}, G.GPRE(c, gs, M.Ps{W0, fds}, {==}), h))
            case M.FdOpen{i, False{}, off}:
              h
            case M.FdNone{}:
              h

def P_CLOSE(ps: M.Ps, +fd: Nat, +gs: List<&2, T.Gh>, +hn: {T.gnot(gs, fd) == True{} : Bool}, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.close(ps, fd))) == True{} : Bool}:
  match ps:
    case M.Ps{+w, +fds}:
      G.GW_FSET(w, fds, fd, M.FdNone{}, gs, hn, h)

def P_OMISS(ps: M.Ps, fl: M.Fl, +D: Nat, +nm: String, +mode: U32, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.op_miss(ps, fl, D, nm, mode))) == True{} : Bool}:
  match ps, fl:
    case M.Ps{+w, +fds}, M.Fl{rd, +wr, True{}, ex, nf, False{}}:
      +W = M.mknode(w, D, nm, Fs.NReg{M.new_meta(w, mode), []})
      G.GW_FADD(W, fds, M.FdOpen{M.nlen(Fs.nodes(w)), wr, 0n}, gs, GW_MKN(w, fds, D, nm, Fs.NReg{M.new_meta(w, mode), []}, gs, h))
    case M.Ps{w, fds}, M.Fl{rd, wr, True{}, ex, nf, True{}}:
      h
    case M.Ps{w, fds}, M.Fl{rd, wr, False{}, ex, nf, dr}:
      h

# an O_CREAT|O_EXCL open
def P_ONEW(rv: M.Rv, +ps: M.Ps, +gs: List<&2, T.Gh>, +h: {T.gw(gs, ps) == True{} : Bool}) -> {T.gw(gs, M.pr_ps(M.op_rv(ps, M.fl_new(), rv, 384))) == True{} : Bool}:
  match rv:
    case M.VHit{a, b, i}:
      h
    case M.VMiss{+D, +nm}:
      P_OMISS(ps, M.fl_new(), D, nm, 384, gs, h)
    case M.VErr{e}:
      h

# Removal
# -------

def gpush(d: M.Dir, +p: List<&2, String>, +R: List<&2, T.Gh>) -> List<&2, T.Gh>:
  match d:
    case M.DCwd{}:
      R
    case M.DFd{x}:
      T.Gh{x, p} <> R

def NSOME(-A: Type, +i: Nat, +e: {None{} == Some{i} : Maybe<&2, Nat>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, Nat>, Bool, m => G.mok(m), None{}, Some{i}, e))

def DNI.b(b: Bool, +ns: List<&2, Fs.Node>, +D: Nat, +i: Nat, +c: String, +hb: {Nat.is_eq(D, i) == b : Bool}, +hK: {M.kfind(M.kids_of(M.nget(ns, D)), c) == Some{i} : Maybe<&2, Nat>}, +hkn: {G.knil(M.kids_of(M.nget(ns, i))) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +Di = Pk.eq.true(D, i, hb)
      +kn = G.KNIL(M.kids_of(M.nget(ns, i)), hkn)
      +E = {
        %Equal.sym(Nat, D, i, Di) : {M.kfind(M.kids_of(M.nget(ns, _)), c) == None{} : Maybe<&2, Nat>}
        %Equal.sym(List<&2, Fs.Kid>, M.kids_of(M.nget(ns, i)), [], kn) : {M.kfind(_, c) == None{} : Maybe<&2, Nat>}
        {==}
      : {M.kfind(M.kids_of(M.nget(ns, D)), c) == None{} : Maybe<&2, Nat>}}
      NSOME({True{} == False{} : Bool}, i, Equal.trans(Maybe<&2, Nat>, None{}, M.kfind(M.kids_of(M.nget(ns, D)), c), Some{i}, Equal.sym(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, D)), c), None{}, E), hK))
    case False{}:
      {==}

def GW_RMK(w: Fs.World, +fds: List<&2, M.Fd>, d: M.Dir, +p: List<&2, String>, +c: String, +D: Nat, +i: Nat, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +hkn: {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}, +h: {T.gw(gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gpush(d, p, []), M.Ps{M.rmkid(w, D, c), fds}) == True{} : Bool}:
  match w, d:
    case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}, M.DCwd{}:
      +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
      +ch = {G.CRm{D, t, c, i} : G.Chg}
      +hm = {
        %Equal.sym(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, D)), c), Some{i}, hK) : {T.meq(_, i) == True{} : Bool}
        Pk.eq.refl(i)
      : {T.meq(M.kfind(M.kids_of(M.nget(ns, D)), c), i) == True{} : Bool}}
      +hok = G.AND(T.meq(M.kfind(M.kids_of(M.nget(ns, D)), c), i), G.knil(M.kids_of(M.nget(ns, i))), hm, hkn)
      G.GW(ch, W0, fds, [], hok, {==}, h)
    case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}, M.DFd{+x}:
      +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
      +ch = {G.CRm{D, t, c, i} : G.Chg}
      +hm = {
        %Equal.sym(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, D)), c), Some{i}, hK) : {T.meq(_, i) == True{} : Bool}
        Pk.eq.refl(i)
      : {T.meq(M.kfind(M.kids_of(M.nget(ns, D)), c), i) == True{} : Bool}}
      +hok = G.AND(T.meq(M.kfind(M.kids_of(M.nget(ns, D)), c), i), G.knil(M.kids_of(M.nget(ns, i))), hm, hkn)
      +ne = DNI.b(Nat.is_eq(D, i), ns, D, i, c, {==}, hK, hkn)
      +hp = {
        %Equal.sym(M.Dr, M.dres(M.Ps{W0, fds}, M.DFd{x}), M.DOk{D}, hD) : {Bool.and(G.dpre(ch, _), True{}) == True{} : Bool}
        %Equal.sym(Bool, Nat.is_eq(D, i), False{}, ne) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
        {==}
      : {G.gpre(ch, [T.Gh{x, p}], M.Ps{W0, fds}) == True{} : Bool}}
      G.GW(ch, W0, fds, [T.Gh{x, p}], hok, hp, h)

def U.node(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +D: Nat, +i: Nat, n: Fs.Node, rm: Bool, +hn: {M.nget(Fs.nodes(w), i) == n : Fs.Node}, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +h: {T.gw(gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gpush(d, p, []), M.pr_ps(M.unl_node(rm, n, M.Ps{w, fds}, D, c))) == True{} : Bool}:
  match n, rm:
    case Fs.NDir{m, Nil{}}, True{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDir{m, []}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMK(w, fds, d, p, c, D, i, hD, hK, hk, h)
    case Fs.NDir{m, Con{x, t}}, True{}:
      h
    case Fs.NDir{m, ks}, False{}:
      h
    case Fs.NReg{m, dt}, True{}:
      h
    case Fs.NReg{m, dt}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{m, dt}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMK(w, fds, d, p, c, D, i, hD, hK, hk, h)
    case Fs.NSym{m, tg}, True{}:
      h
    case Fs.NSym{m, tg}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NSym{m, tg}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMK(w, fds, d, p, c, D, i, hD, hK, hk, h)
    case Fs.NFifo{m}, True{}:
      h
    case Fs.NFifo{m}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFifo{m}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMK(w, fds, d, p, c, D, i, hD, hK, hk, h)
    case Fs.NDev{m, b, x, y}, True{}:
      h
    case Fs.NDev{m, b, x, y}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDev{m, b, x, y}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMK(w, fds, d, p, c, D, i, hD, hK, hk, h)
    case Fs.NFree{}, True{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFree{}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      h
    case Fs.NFree{}, False{}:
      +hk = {
        %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFree{}, hn) : {G.knil(M.kids_of(_)) == True{} : Bool}
        {==}
      : {G.knil(M.kids_of(M.nget(Fs.nodes(w), i))) == True{} : Bool}}
      GW_RMK(w, fds, d, p, c, D, i, hD, hK, hk, h)

def U.hit(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +D: Nat, +i: Nat, +rm: Bool, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {T.safe_c(c) == True{} : Bool}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +h: {T.gw(gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gpush(d, p, []), M.pr_ps(M.unl_rv(M.VHit{D, c, i}, rm, M.Ps{w, fds}))) == True{} : Bool}:
  %Equal.sym(Bool, Bool.or(M.is_dot(c), M.is_dotdot(c)), False{}, sc_dots(c, hc)) : {T.gw(gpush(d, p, []), M.pr_ps(M.unl_hit(_, rm, M.Ps{w, fds}, D, c, i))) == True{} : Bool}
  U.node(w, fds, d, p, c, D, i, M.nget(Fs.nodes(w), i), rm, {==}, hD, hK, h)

def U.n(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +D: Nat, +i: Nat, +rm: Bool, n: Fs.Node, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {T.safe_c(c) == True{} : Bool}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +h: {T.gw(gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gpush(d, p, []), M.pr_ps(M.unl_rv(F1.rv_lk(M.lk_node(n, i), D, c), rm, M.Ps{w, fds}))) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      h
    case Fs.NDir{m, ks}:
      U.hit(w, fds, d, p, c, D, i, rm, hD, hc, hK, h)
    case Fs.NReg{m, dt}:
      U.hit(w, fds, d, p, c, D, i, rm, hD, hc, hK, h)
    case Fs.NSym{m, tg}:
      U.hit(w, fds, d, p, c, D, i, rm, hD, hc, hK, h)
    case Fs.NFifo{m}:
      U.hit(w, fds, d, p, c, D, i, rm, hD, hc, hK, h)
    case Fs.NDev{m, b, x, y}:
      U.hit(w, fds, d, p, c, D, i, rm, hD, hc, hK, h)

def U.k(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +D: Nat, +rm: Bool, K: Maybe<&2, Nat>, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == K : Maybe<&2, Nat>}, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {T.safe_c(c) == True{} : Bool}, +h: {T.gw(gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gpush(d, p, []), M.pr_ps(M.unl_rv(F1.rv_lk(M.lk_find(K, Fs.nodes(w)), D, c), rm, M.Ps{w, fds}))) == True{} : Bool}:
  match K:
    case None{}:
      h
    case Some{+i}:
      U.n(w, fds, d, p, c, D, i, rm, M.nget(Fs.nodes(w), i), hD, hc, hK, h)

# unlinkat of a safe name in the held directory (no other ghost handle)
def P_UNL(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +rm: Bool, +D: Nat, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {T.safe_c(c) == True{} : Bool}, +h: {T.gw(gpush(d, p, []), M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gpush(d, p, []), M.pr_ps(M.unlinkat(M.Ps{w, fds}, d, c, rm))) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +K = M.kfind(M.kids_of(M.nget(ns, D)), c)
  %Equal.sym(M.Rv, M.at(M.Ps{w, fds}, d, c, False{}), F1.rv_lk(M.lk_find(K, ns), D, c), ATRs(M.Ps{w, fds}, d, D, c, hc, hD)) : {T.gw(gpush(d, p, []), M.pr_ps(M.unl_rv(_, rm, M.Ps{w, fds}))) == True{} : Bool}
  U.k(w, fds, d, p, c, D, rm, K, {==}, hD, hc, h)

# Opening a directory
# -------------------

def GL.r(+f: Nat, +p: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, dr: M.Dr, +hd: {M.dfd(M.fget(fds, f), Fs.nodes(w)) == dr : M.Dr}, +h: {T.gok(p, w, dr) == True{} : Bool}) -> {Bool.not(Nat.is_eq(f, M.flen(fds))) == True{} : Bool}:
  match dr:
    case M.DBad{y}:
      Arr.C1.Bool.clash.ft({Bool.not(Nat.is_eq(f, M.flen(fds))) == True{} : Bool}, h)
    case M.DOk{+e}:
      +ne = F3.LT_NE(f, M.flen(fds), F3.FD_LT(fds, f, Fs.nodes(w), e, hd))
      %Equal.sym(Bool, Nat.is_eq(f, M.flen(fds)), False{}, ne) : {Bool.not(_) == True{} : Bool}
      {==}

# a new descriptor is no ghost handle's
def GNOT_LEN(+w: Fs.World, +fds: List<&2, M.Fd>, gs: List<&2, T.Gh>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gnot(gs, M.flen(fds)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, +p}, +rest}:
      +a = T.gok(p, w, M.dfd(M.fget(fds, f), Fs.nodes(w)))
      +b = T.gnot(rest, f)
      +c = T.gw(rest, M.Ps{w, fds})
      +hab = F1.andl(Bool.and(a, b), c, h)
      G.AND(Bool.not(Nat.is_eq(f, M.flen(fds))), T.gnot(rest, M.flen(fds)), GL.r(f, p, w, fds, M.dfd(M.fget(fds, f), Fs.nodes(w)), {==}, F1.andl(a, b, hab)), GNOT_LEN(w, fds, rest, F1.andr(Bool.and(a, b), c, h)))

# after an O_DIRECTORY|O_NOFOLLOW open of name c from a directory reached by p
def og(+P: M.Pr, +p: List<&2, String>, +c: String, +gs: List<&2, T.Gh>) -> Bool:
  T.gw(T.gopen(True{}, T.a_rs(T.ma_a(T.ma_pr(P))), Some{p}, c, gs), T.ma_ps(T.ma_pr(P)))

def O.dir(+w: Fs.World, +fds: List<&2, M.Fd>, +p: List<&2, String>, +c: String, +D: Nat, +i: Nat, +m: Fs.Meta, +ks: List<&2, Fs.Kid>, +gs: List<&2, T.Gh>, +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{m, ks} : Fs.Node}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +hw: {T.walk(p, Fs.nodes(w), Fs.cwd(w)) == Some{D} : Maybe<&2, Nat>}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {og(M.fd_new(M.Ps{w, fds}, i, False{}), p, c, gs) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +X = {M.FdOpen{i, False{}, 0n} : M.Fd}
  +F = M.flen(fds)
  +g1 = {
    %Equal.sym(M.Fd, M.fget(M.fadd(fds, X), F), X, F3.FGA_EQ(fds, X)) : {T.gok(c <> p, w, M.dfd(_, ns)) == True{} : Bool}
    %Equal.sym(Fs.Node, M.nget(ns, i), Fs.NDir{m, ks}, hn) : {T.gok(c <> p, w, Bool.pick(M.Dr, M.is_dir(_), M.DOk{i}, M.DBad{M.ENotDir{}})) == True{} : Bool}
    %Equal.sym(Maybe<&2, Nat>, T.walk(p, ns, Fs.cwd(w)), Some{D}, hw) : {T.meq(T.wstep(_, ns, c), i) == True{} : Bool}
    %Equal.sym(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(ns, D)), c), Some{i}, hK) : {T.meq(_, i) == True{} : Bool}
    Pk.eq.refl(i)
  : {T.gok(c <> p, w, M.dfd(M.fget(M.fadd(fds, X), F), ns)) == True{} : Bool}}
  G.AND(Bool.and(T.gok(c <> p, w, M.dfd(M.fget(M.fadd(fds, X), F), ns)), T.gnot(gs, F)), T.gw(gs, M.Ps{w, M.fadd(fds, X)}),
    G.AND(T.gok(c <> p, w, M.dfd(M.fget(M.fadd(fds, X), F), ns)), T.gnot(gs, F), g1, GNOT_LEN(w, fds, gs, h)),
    G.GW_FADD(w, fds, X, gs, h))

def O.n(+w: Fs.World, +fds: List<&2, M.Fd>, +p: List<&2, String>, +c: String, +D: Nat, +i: Nat, n: Fs.Node, +gs: List<&2, T.Gh>, +hn: {M.nget(Fs.nodes(w), i) == n : Fs.Node}, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == Some{i} : Maybe<&2, Nat>}, +hw: {T.walk(p, Fs.nodes(w), Fs.cwd(w)) == Some{D} : Maybe<&2, Nat>}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {og(M.op_rv(M.Ps{w, fds}, M.fl_dir(), F1.rv_lk(M.lk_node(n, i), D, c), 0), p, c, gs) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      h
    case Fs.NDir{+m, +ks}:
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDir{m, ks}, hn) : {og(M.op_hit(M.Ps{w, fds}, M.fl_dir(), _, i), p, c, gs) == True{} : Bool}
      O.dir(w, fds, p, c, D, i, m, ks, gs, hn, hK, hw, h)
    case Fs.NReg{+m, +dt}:
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{m, dt}, hn) : {og(M.op_hit(M.Ps{w, fds}, M.fl_dir(), _, i), p, c, gs) == True{} : Bool}
      h
    case Fs.NSym{+m, +tg}:
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NSym{m, tg}, hn) : {og(M.op_hit(M.Ps{w, fds}, M.fl_dir(), _, i), p, c, gs) == True{} : Bool}
      h
    case Fs.NFifo{+m}:
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NFifo{m}, hn) : {og(M.op_hit(M.Ps{w, fds}, M.fl_dir(), _, i), p, c, gs) == True{} : Bool}
      h
    case Fs.NDev{+m, +b, +x, +y}:
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDev{m, b, x, y}, hn) : {og(M.op_hit(M.Ps{w, fds}, M.fl_dir(), _, i), p, c, gs) == True{} : Bool}
      h

def O.k(+w: Fs.World, +fds: List<&2, M.Fd>, +p: List<&2, String>, +c: String, +D: Nat, K: Maybe<&2, Nat>, +gs: List<&2, T.Gh>, +hK: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), D)), c) == K : Maybe<&2, Nat>}, +hw: {T.walk(p, Fs.nodes(w), Fs.cwd(w)) == Some{D} : Maybe<&2, Nat>}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {og(M.op_rv(M.Ps{w, fds}, M.fl_dir(), F1.rv_lk(M.lk_find(K, Fs.nodes(w)), D, c), 0), p, c, gs) == True{} : Bool}:
  match K:
    case None{}:
      h
    case Some{+i}:
      O.n(w, fds, p, c, D, i, M.nget(Fs.nodes(w), i), gs, {==}, hK, hw, h)

# an O_DIRECTORY|O_NOFOLLOW open of a safe name in a directory p walks to:
# on success the new descriptor's ghost path c <> p walks to what it opened
def P_ODIR(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +p: List<&2, String>, +c: String, +D: Nat, +gs: List<&2, T.Gh>, +hD: {M.dres(M.Ps{w, fds}, d) == M.DOk{D} : M.Dr}, +hc: {T.safe_c(c) == True{} : Bool}, +hw: {T.walk(p, Fs.nodes(w), Fs.cwd(w)) == Some{D} : Maybe<&2, Nat>}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {og(M.openat(M.Ps{w, fds}, d, c, M.fl_dir(), 0), p, c, gs) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +K = M.kfind(M.kids_of(M.nget(ns, D)), c)
  %Equal.sym(M.Rv, M.at(M.Ps{w, fds}, d, c, False{}), F1.rv_lk(M.lk_find(K, ns), D, c), ATRs(M.Ps{w, fds}, d, D, c, hc, hD)) : {og(M.op_rv(M.Ps{w, fds}, M.fl_dir(), _, 0), p, c, gs) == True{} : Bool}
  O.k(w, fds, p, c, D, K, gs, {==}, hw, h)
