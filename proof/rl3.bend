# bridge-real, layer 3: WRITE_CHUNKS. tar x writes a member's data in
# chunks (one QWrite per window piece); the model (fsm's x_reg_fd) writes
# it in one call. On a descriptor open for writing at the end of a regular
# file, writes at the descriptor's offset concatenate: the state after
# writing a then b is the state after writing a ++ b (W1: one write's
# state, WR2: two writes, WRITE_CHUNKS: any list of chunks after a first).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

# Lists of bytes
# --------------

def TL(xs: List<&2, U32>) -> {List.take(&2, U32, xs, List.length(&2, U32, xs)) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => h <> z, List.take(&2, U32, t, List.length(&2, U32, t)), t, TL(t))

def DN(xs: List<&2, U32>, +k: Nat) -> {List.drop(&2, U32, xs, Nat.add(List.length(&2, U32, xs), k)) == [] : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      DN(t, k)

def AN(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => h <> z, List.append(&2, U32, t, []), t, AN(t))

def AA(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => h <> z, List.append(&2, U32, List.append(&2, U32, t, b), c), List.append(&2, U32, t, List.append(&2, U32, b, c)), AA(t, b, c))

def LA(a: List<&2, U32>, +b: List<&2, U32>) -> {List.length(&2, U32, List.append(&2, U32, a, b)) == Nat.add(List.length(&2, U32, a), List.length(&2, U32, b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, t, b)), Nat.add(List.length(&2, U32, t), List.length(&2, U32, b)), LA(t, b))

# Worlds, nodes, descriptors
# --------------------------

def WN(w: Fs.World, +ns: List<&2, Fs.Node>) -> {Fs.nodes(M.w_nodes(w, ns)) == ns : List<&2, Fs.Node>}:
  match w:
    case Fs.World{o, r, c, us, gs, u, g, k, t}:
      {==}

def WT(w: Fs.World, +ns: List<&2, Fs.Node>) -> {Fs.now(M.w_nodes(w, ns)) == Fs.now(w) : U64.U64}:
  match w:
    case Fs.World{o, r, c, us, gs, u, g, k, t}:
      {==}

def WW(w: Fs.World, +a: List<&2, Fs.Node>, +b: List<&2, Fs.Node>) -> {M.w_nodes(M.w_nodes(w, a), b) == M.w_nodes(w, b) : Fs.World}:
  match w:
    case Fs.World{o, r, c, us, gs, u, g, k, t}:
      {==}

def NSS(xs: List<&2, Fs.Node>, i: Nat, +x: Fs.Node, +y: Fs.Node) -> {M.nset(M.nset(xs, i, x), i, y) == M.nset(xs, i, y) : List<&2, Fs.Node>}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, t}, 1n+p:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => h <> z, M.nset(M.nset(t, p, x), p, y), M.nset(t, p, y), NSS(t, p, x, y))

def FSS(fds: List<&2, M.Fd>, i: Nat, +x: M.Fd, +y: M.Fd) -> {M.fset(M.fset(fds, i, x), i, y) == M.fset(fds, i, y) : List<&2, M.Fd>}:
  match fds, i:
    case Nil{}, i:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{h, t}, 1n+p:
      Equal.cong(List<&2, M.Fd>, List<&2, M.Fd>, z => h <> z, M.fset(M.fset(t, p, x), p, y), M.fset(t, p, y), FSS(t, p, x, y))

# a node that is not free is inside the list: setting it reads back
def NGE(xs: List<&2, Fs.Node>, i: Nat, +x: Fs.Node, +h: {M.is_free(M.nget(xs, i)) == False{} : Bool}) -> {M.nget(M.nset(xs, i, x), i) == x : Fs.Node}:
  match xs, i:
    case Nil{}, i:
      Arr.C1.Bool.clash.tf({Fs.NFree{} == x : Fs.Node}, h)
    case Con{a, t}, 0n:
      {==}
    case Con{a, t}, 1n+p:
      NGE(t, p, x, h)

def fd_open(f: M.Fd) -> Bool:
  match f:
    case M.FdNone{}:
      False{}
    case M.FdOpen{i, wr, off}:
      True{}

# an open descriptor is inside the list: setting it reads back
def FGE(fds: List<&2, M.Fd>, i: Nat, +x: M.Fd, +h: {fd_open(M.fget(fds, i)) == True{} : Bool}) -> {M.fget(M.fset(fds, i, x), i) == x : M.Fd}:
  match fds, i:
    case Nil{}, i:
      Arr.C1.Bool.clash.ft({M.FdNone{} == x : M.Fd}, h)
    case Con{a, t}, 0n:
      {==}
    case Con{a, t}, 1n+p:
      FGE(t, p, x, h)

def NF(+xs: List<&2, Fs.Node>, +i: Nat, +m: Fs.Meta, +d: List<&2, U32>, +h: {M.nget(xs, i) == Fs.NReg{m, d} : Fs.Node}) -> {M.is_free(M.nget(xs, i)) == False{} : Bool}:
  %Equal.sym(Fs.Node, M.nget(xs, i), Fs.NReg{m, d}, h) : {M.is_free(_) == False{} : Bool}
  {==}

def FO(+fds: List<&2, M.Fd>, +i: Nat, +j: Nat, +wr: Bool, +off: Nat, +h: {M.fget(fds, i) == M.FdOpen{j, wr, off} : M.Fd}) -> {fd_open(M.fget(fds, i)) == True{} : Bool}:
  %Equal.sym(M.Fd, M.fget(fds, i), M.FdOpen{j, wr, off}, h) : {fd_open(_) == True{} : Bool}
  {==}

# Writes at the end of a regular file
# -----------------------------------

def nreg0(+w: Fs.World, +md: U32, +u: U32, +g: U32, +d: List<&2, U32>) -> Fs.Node:
  Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, d}

def fdw(+i: Nat, +d: List<&2, U32>) -> M.Fd:
  M.FdOpen{i, True{}, List.length(&2, U32, d)}

# the state after writing d's last bytes: node i is a regular file of
# data d, mtime now (ns 0), descriptor fd at its end
def wend(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +u: U32, +g: U32, +d: List<&2, U32>) -> M.Ps:
  M.Ps{M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, d})), M.fset(fds, fd, M.FdOpen{i, True{}, List.length(&2, U32, d)})}

# one write at the end of the file
def W1(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +data: List<&2, U32>, +a: List<&2, U32>,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t, x, u, g}, data} : Fs.Node})
    -> {M.pr_ps(M.write(M.Ps{w, fds}, fd, a)) == wend(w, fds, fd, i, md, u, g, List.append(&2, U32, data, a)) : M.Ps}:
  +L = List.length(&2, U32, data)
  +A = List.length(&2, U32, a)
  +R = wend(w, fds, fd, i, md, u, g, List.append(&2, U32, data, a))
  %Equal.sym(M.Fd, M.fget(fds, fd), M.FdOpen{i, True{}, L}, hf) : {M.pr_ps(M.wr_fd(_, M.Ps{w, fds}, fd, a)) == R : M.Ps}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{Fs.Meta{md, t, x, u, g}, data}, hn) : {M.Ps{M.w_nodes(w, M.nset(Fs.nodes(w), i, M.wr_node(_, Fs.now(w), L, a))), M.fset(fds, fd, M.FdOpen{i, True{}, Nat.add(L, A)})} == R : M.Ps}
  %Equal.sym(List<&2, U32>, List.take(&2, U32, data, L), data, TL(data)) : {M.Ps{M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, List.append(&2, U32, _, List.append(&2, U32, a, List.drop(&2, U32, data, Nat.add(L, A))))})), M.fset(fds, fd, M.FdOpen{i, True{}, Nat.add(L, A)})} == R : M.Ps}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, data, Nat.add(L, A)), [], DN(data, A)) : {M.Ps{M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, List.append(&2, U32, data, List.append(&2, U32, a, _))})), M.fset(fds, fd, M.FdOpen{i, True{}, Nat.add(L, A)})} == R : M.Ps}
  %Equal.sym(List<&2, U32>, List.append(&2, U32, a, []), a, AN(a)) : {M.Ps{M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, List.append(&2, U32, data, _)})), M.fset(fds, fd, M.FdOpen{i, True{}, Nat.add(L, A)})} == R : M.Ps}
  %LA(data, a) : {M.Ps{M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, List.append(&2, U32, data, a)})), M.fset(fds, fd, M.FdOpen{i, True{}, _})} == R : M.Ps}
  {==}

# wend over a state that already had node i and descriptor fd set
def WEND(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +z: Fs.Node, +f: M.Fd, +md: U32, +u: U32, +g: U32, +d: List<&2, U32>)
    -> {wend(M.w_nodes(w, M.nset(Fs.nodes(w), i, z)), M.fset(fds, fd, f), fd, i, md, u, g, d) == wend(w, fds, fd, i, md, u, g, d) : M.Ps}:
  +X = M.nset(Fs.nodes(w), i, z)
  +N = nreg0(w, md, u, g, d)
  +Y = M.nset(Fs.nodes(w), i, N)
  +F = fdw(i, d)
  +R = wend(w, fds, fd, i, md, u, g, d)
  %Equal.sym(List<&2, Fs.Node>, Fs.nodes(M.w_nodes(w, X)), X, WN(w, X)) : {M.Ps{M.w_nodes(M.w_nodes(w, X), M.nset(_, i, Fs.NReg{Fs.Meta{md, Fs.now(M.w_nodes(w, X)), 0, u, g}, d})), M.fset(M.fset(fds, fd, f), fd, F)} == R : M.Ps}
  %Equal.sym(U64.U64, Fs.now(M.w_nodes(w, X)), Fs.now(w), WT(w, X)) : {M.Ps{M.w_nodes(M.w_nodes(w, X), M.nset(X, i, Fs.NReg{Fs.Meta{md, _, 0, u, g}, d})), M.fset(M.fset(fds, fd, f), fd, F)} == R : M.Ps}
  %Equal.sym(List<&2, Fs.Node>, M.nset(X, i, N), Y, NSS(Fs.nodes(w), i, z, N)) : {M.Ps{M.w_nodes(M.w_nodes(w, X), _), M.fset(M.fset(fds, fd, f), fd, F)} == R : M.Ps}
  %Equal.sym(Fs.World, M.w_nodes(M.w_nodes(w, X), Y), M.w_nodes(w, Y), WW(w, X, Y)) : {M.Ps{_, M.fset(M.fset(fds, fd, f), fd, F)} == R : M.Ps}
  %Equal.sym(List<&2, M.Fd>, M.fset(M.fset(fds, fd, f), fd, F), M.fset(fds, fd, F), FSS(fds, fd, f, F)) : {M.Ps{M.w_nodes(w, Y), _} == R : M.Ps}
  {==}

# two writes at the end of the file are one write of both
def WR2(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +data: List<&2, U32>, +a: List<&2, U32>, +b: List<&2, U32>,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t, x, u, g}, data} : Fs.Node})
    -> {M.pr_ps(M.write(M.pr_ps(M.write(M.Ps{w, fds}, fd, a)), fd, b)) == M.pr_ps(M.write(M.Ps{w, fds}, fd, List.append(&2, U32, a, b))) : M.Ps}:
  +da = List.append(&2, U32, data, a)
  +ab = List.append(&2, U32, a, b)
  +N1 = nreg0(w, md, u, g, da)
  +F1 = fdw(i, da)
  +X = M.nset(Fs.nodes(w), i, N1)
  +w1 = M.w_nodes(w, X)
  +fds1 = M.fset(fds, fd, F1)
  +hf1 = FGE(fds, fd, F1, FO(fds, fd, i, True{}, List.length(&2, U32, data), hf))
  +hn0 = NGE(Fs.nodes(w), i, N1, NF(Fs.nodes(w), i, Fs.Meta{md, t, x, u, g}, data, hn))
  +hn1 = Equal.trans(Fs.Node, M.nget(Fs.nodes(w1), i), M.nget(X, i), N1, Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, i), Fs.nodes(w1), X, WN(w, X)), hn0)
  %Equal.sym(M.Ps, M.pr_ps(M.write(M.Ps{w, fds}, fd, a)), wend(w, fds, fd, i, md, u, g, da), W1(w, fds, fd, i, md, t, x, u, g, data, a, hf, hn)) : {M.pr_ps(M.write(_, fd, b)) == M.pr_ps(M.write(M.Ps{w, fds}, fd, ab)) : M.Ps}
  %Equal.sym(M.Ps, M.pr_ps(M.write(M.Ps{w, fds}, fd, ab)), wend(w, fds, fd, i, md, u, g, List.append(&2, U32, data, ab)), W1(w, fds, fd, i, md, t, x, u, g, data, ab, hf, hn)) : {M.pr_ps(M.write(M.Ps{w1, fds1}, fd, b)) == _ : M.Ps}
  %Equal.sym(M.Ps, M.pr_ps(M.write(M.Ps{w1, fds1}, fd, b)), wend(w1, fds1, fd, i, md, u, g, List.append(&2, U32, da, b)), W1(w1, fds1, fd, i, md, Fs.now(w), 0, u, g, da, b, hf1, hn1)) : {_ == wend(w, fds, fd, i, md, u, g, List.append(&2, U32, data, ab)) : M.Ps}
  %Equal.sym(M.Ps, wend(w1, fds1, fd, i, md, u, g, List.append(&2, U32, da, b)), wend(w, fds, fd, i, md, u, g, List.append(&2, U32, da, b)), WEND(w, fds, fd, i, N1, F1, md, u, g, List.append(&2, U32, da, b))) : {_ == wend(w, fds, fd, i, md, u, g, List.append(&2, U32, data, ab)) : M.Ps}
  %Equal.sym(List<&2, U32>, List.append(&2, U32, da, b), List.append(&2, U32, data, ab), AA(data, a, b)) : {wend(w, fds, fd, i, md, u, g, _) == wend(w, fds, fd, i, md, u, g, List.append(&2, U32, data, ab)) : M.Ps}
  {==}

# the chunks written one by one, in order
def wr_all(cs: List<&2, List<&2, U32>>, +ps: M.Ps, +fd: Nat) -> M.Ps:
  match cs:
    case Nil{}:
      ps
    case Con{c, t}:
      wr_all(t, M.pr_ps(M.write(ps, fd, c)), fd)

# a first write, then the chunks: one write of all of them
def WRITE_CHUNKS(cs: List<&2, List<&2, U32>>, +w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +data: List<&2, U32>, +a: List<&2, U32>,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t, x, u, g}, data} : Fs.Node})
    -> {wr_all(cs, M.pr_ps(M.write(M.Ps{w, fds}, fd, a)), fd) == M.pr_ps(M.write(M.Ps{w, fds}, fd, List.append(&2, U32, a, List.concat(&2, U32, cs)))) : M.Ps}:
  match cs:
    case Nil{}:
      %Equal.sym(List<&2, U32>, List.append(&2, U32, a, []), a, AN(a)) : {M.pr_ps(M.write(M.Ps{w, fds}, fd, a)) == M.pr_ps(M.write(M.Ps{w, fds}, fd, _)) : M.Ps}
      {==}
    case Con{+c, +r}:
      +ac = List.append(&2, U32, a, c)
      +K = List.concat(&2, U32, r)
      +RHS = M.pr_ps(M.write(M.Ps{w, fds}, fd, List.append(&2, U32, a, List.append(&2, U32, c, K))))
      %Equal.sym(M.Ps, M.pr_ps(M.write(M.pr_ps(M.write(M.Ps{w, fds}, fd, a)), fd, c)), M.pr_ps(M.write(M.Ps{w, fds}, fd, ac)), WR2(w, fds, fd, i, md, t, x, u, g, data, a, c, hf, hn)) : {wr_all(r, _, fd) == RHS : M.Ps}
      %Equal.sym(M.Ps, wr_all(r, M.pr_ps(M.write(M.Ps{w, fds}, fd, ac)), fd), M.pr_ps(M.write(M.Ps{w, fds}, fd, List.append(&2, U32, ac, K))), WRITE_CHUNKS(r, w, fds, fd, i, md, t, x, u, g, data, ac, hf, hn)) : {_ == RHS : M.Ps}
      %Equal.sym(List<&2, U32>, List.append(&2, U32, ac, K), List.append(&2, U32, a, List.append(&2, U32, c, K)), AA(a, c, K)) : {M.pr_ps(M.write(M.Ps{w, fds}, fd, _)) == RHS : M.Ps}
      {==}
