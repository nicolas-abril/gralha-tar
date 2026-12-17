# tar t of an archive FILE, part 12: DEFER0F, ls12 DEFER0's twin at the
# world of run_list(B, gz, f, th) for a file f: arch_put(w_empty, f, B),
# which is wr4 APW's C11.W1(w_empty, F, new_meta(w_empty, 438), B) (the
# root directory with one kid F, node 1, a regular file holding B), no
# descriptors (OqY answers the opens). A directory member's fstatat (ls4's
# sdir) never answers "directory" there, so ls4 K53's dxs(sdir(ps0F, x,
# last), mc, x) is x: nothing is deferred.
#   W0F(F, B):  that world; ps0F(F, B) = Ps{W0F(F, B), []}.
#   h1(rv):     rv hits node 1 (the file), misses, or is an error.
#   RES0F:      resolving components from the root: a component that is
#               not "." or ".." names F (node 1, a file: the last one hits
#               it, else ENOTDIR) or nothing; dots stay at the root.
#   RESNF/ATNF: res / at for a non-empty name whose comps are not all dots.
#   NH1:        such a stat answer defers nothing (node 1's type is 1).
#   DEFER0F:    dxs(sdir(ps0F(F, B), x, last), mc, x) == x (last non-empty,
#               its comps not all dots: ls23 LHE / LHA).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./cl11.bend as C11
import ./ls4.bend as L4
import ./ls12.bend as L12
import ../../bend2-libs/proof-kit/array.bend as Arr

def W0F(+F: String, +B: List<&2, U32>) -> Fs.World:
  C11.W1(Tar.w_empty(), F, M.new_meta(Tar.w_empty(), 438), B)

def ps0F(+F: String, +B: List<&2, U32>) -> M.Ps:
  M.Ps{W0F(F, B), []}

# a hit on node 1, a miss, or an error
def h1(rv: M.Rv) -> Bool:
  match rv:
    case M.VHit{d, nm, i}:
      Nat.is_eq(i, 1n)
    case M.VMiss{d, nm}:
      True{}
    case M.VErr{e}:
      True{}

# the last component looked up in the root: F (node 1, a file) or nothing
def RFK(e: Bool, +F: String, +B: List<&2, U32>, +p: Nat, +c: String, rest: List<&2, String>, +pd: Nat, +pn: String, +fol: Bool,
    +he: {String.eq(F, c) == e : Bool})
    -> {h1(M.resolve(1n+p, Con{c, rest}, M.lk_find(Bool.pick(Maybe<&2, Nat>, e, Some{1n}, None{}), Fs.nodes(W0F(F, B))), Fs.nodes(W0F(F, B)), 0n, pd, pn, 0n, fol)) == True{} : Bool}:
  match e, rest:
    case True{}, Nil{}:
      {==}
    case True{}, Con{r, t}:
      {==}
    case False{}, Nil{}:
      {==}
    case False{}, Con{r, t}:
      {==}

def RES0F.c(+F: String, +B: List<&2, U32>, +p: Nat, d1: Bool, d2: Bool, +c: String, rest: List<&2, String>, +pd: Nat, +pn: String, +fol: Bool,
    h: {Bool.and(Bool.or(d1, d2), L12.alld(rest)) == False{} : Bool},
    ih: @hh: {L12.alld(rest) == False{} : Bool} -> {h1(M.resolve(1n+p, rest, M.lk_head(Fs.nodes(W0F(F, B)), 0n, 0n, rest), Fs.nodes(W0F(F, B)), 0n, 0n, c, 0n, fol)) == True{} : Bool})
    -> {h1(M.resolve(1n+p, Con{c, rest}, M.lk_name(d1, d2, Fs.nodes(W0F(F, B)), 0n, 0n, c), Fs.nodes(W0F(F, B)), 0n, pd, pn, 0n, fol)) == True{} : Bool}:
  match d1, d2:
    case True{}, y:
      ih(h)
    case False{}, True{}:
      ih(h)
    case False{}, False{}:
      RFK(String.eq(F, c), F, B, p, c, rest, pd, pn, fol, {==})

def RES0F(+F: String, +B: List<&2, U32>, +p: Nat, cs: List<&2, String>, +pd: Nat, +pn: String, +fol: Bool, h: {L12.alld(cs) == False{} : Bool})
    -> {h1(M.resolve(1n+p, cs, M.lk_head(Fs.nodes(W0F(F, B)), 0n, 0n, cs), Fs.nodes(W0F(F, B)), 0n, pd, pn, 0n, fol)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.tf({h1(M.resolve(1n+p, [], M.lk_head(Fs.nodes(W0F(F, B)), 0n, 0n, []), Fs.nodes(W0F(F, B)), 0n, pd, pn, 0n, fol)) == True{} : Bool}, h)
    case Con{+c, +rest}:
      RES0F.c(F, B, p, M.is_dot(c), M.is_dotdot(c), c, rest, pd, pn, fol, h, hh => RES0F(F, B, p, rest, 0n, c, fol, hh))

def RESNF(+F: String, +B: List<&2, U32>, +s: String, +he: {String.is_empty(s) == False{} : Bool}, +ha: {L12.alld(M.comps(s)) == False{} : Bool})
    -> {h1(M.res(W0F(F, B), 0n, s, False{})) == True{} : Bool}:
  %Equal.sym(Bool, String.is_empty(s), False{}, he) : {h1(M.res_go(_, W0F(F, B), 0n, s, False{})) == True{} : Bool}
  %Equal.sym(Nat, M.abs_start(M.is_ch(s, 47), 0n, 0n), 0n, L12.ABS(M.is_ch(s, 47))) : {h1(M.resolve(40n, M.comps(s), M.lk_head(Fs.nodes(W0F(F, B)), 0n, _, M.comps(s)), Fs.nodes(W0F(F, B)), 0n, _, ".", _, False{})) == True{} : Bool}
  RES0F(F, B, 39n, M.comps(s), 0n, ".", False{}, ha)

def ATNF(+F: String, +B: List<&2, U32>, d: M.Dir, +s: String, +he: {String.is_empty(s) == False{} : Bool}, +ha: {L12.alld(M.comps(s)) == False{} : Bool})
    -> {h1(M.at(ps0F(F, B), d, s, False{})) == True{} : Bool}:
  match d:
    case M.DCwd{}:
      RESNF(F, B, s, he, ha)
    case M.DFd{k}:
      {==}

def NH1.i(+F: String, +B: List<&2, U32>, +d: Nat, +nm: String, i: Nat, +mc: Tar.Mc, +x: Tar.Xs, h: {Nat.is_eq(i, 1n) == True{} : Bool})
    -> {L4.dxs(Tar.st_ans(M.st_rv(M.VHit{d, nm, i}, Fs.nodes(W0F(F, B)))), mc, x) == x : Tar.Xs}:
  match i:
    case 0n:
      Arr.C1.Bool.clash.ft({L4.dxs(Tar.st_ans(M.st_rv(M.VHit{d, nm, 0n}, Fs.nodes(W0F(F, B)))), mc, x) == x : Tar.Xs}, h)
    case 1n+q:
      match q:
        case 0n:
          {==}
        case 1n+r:
          Arr.C1.Bool.clash.ft({L4.dxs(Tar.st_ans(M.st_rv(M.VHit{d, nm, 2n+r}, Fs.nodes(W0F(F, B)))), mc, x) == x : Tar.Xs}, h)

def NH1(+F: String, +B: List<&2, U32>, rv: M.Rv, +mc: Tar.Mc, +x: Tar.Xs, h: {h1(rv) == True{} : Bool})
    -> {L4.dxs(Tar.st_ans(M.st_rv(rv, Fs.nodes(W0F(F, B)))), mc, x) == x : Tar.Xs}:
  match rv:
    case M.VHit{+d, +nm, i}:
      NH1.i(F, B, d, nm, i, mc, x, h)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      L12.NH.e(e, mc, x)

# the stat ls4's sdir asks, at any directory word t
def SDF(+F: String, +B: List<&2, U32>, +t: U32, +last: String, +mc: Tar.Mc, +x: Tar.Xs, +he: {String.is_empty(last) == False{} : Bool}, +ha: {L12.alld(M.comps(last)) == False{} : Bool})
    -> {L4.dxs(Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(last), Bool.not(U32.is_eq(t, 4294967295))), ps0F(F, B), t, last, Tar.u_nz(0))), mc, x) == x : Tar.Xs}:
  %Equal.sym(Bool, String.is_empty(last), False{}, he) : {L4.dxs(Tar.st_ans(Tar.m_stat(Bool.and(_, Bool.not(U32.is_eq(t, 4294967295))), ps0F(F, B), t, last, Tar.u_nz(0))), mc, x) == x : Tar.Xs}
  %Equal.sym(Bool, String.is_empty(last), False{}, he) : {L4.dxs(Tar.st_ans(M.st_rv(Bool.pick(M.Rv, _, M.at(ps0F(F, B), Tar.m_dir(t), ".", Tar.u_nz(0)), M.at(ps0F(F, B), Tar.m_dir(t), last, Tar.u_nz(0))), Fs.nodes(W0F(F, B)))), mc, x) == x : Tar.Xs}
  NH1(F, B, M.at(ps0F(F, B), Tar.m_dir(t), last, Tar.u_nz(0)), mc, x, ATNF(F, B, Tar.m_dir(t), last, he, ha))

def DEFER0F(+F: String, +B: List<&2, U32>, +x: Tar.Xs, +last: String, +mc: Tar.Mc, +he: {String.is_empty(last) == False{} : Bool}, +ha: {L12.alld(M.comps(last)) == False{} : Bool})
    -> {L4.dxs(L4.sdir(ps0F(F, B), x, last), mc, x) == x : Tar.Xs}:
  SDF(F, B, Tar.xs_top(x), last, mc, x, he, ha)
