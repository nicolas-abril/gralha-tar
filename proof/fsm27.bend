# The simulation's frame: a step of the extraction below a target
# directory td changes td and appends nodes, nothing else of the old
# list. Stated as one list equation
#   ntake(nlen NS, NS2) == nset(NS, td, nget(NS2, td))
# (FR_* lemmas: reflexive, a new node or name in td (FR_MK, FR_ADD), two
# steps at one td (FR_TR), a child directory's whole subtree (FR_CHILD));
# slices above td are kept (FR_SL).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm14.bend as F14
import ./fsm17.bend as F17
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# Lists of nodes
# --------------

def NT_NSET(N: Nat, xs: List<&2, Fs.Node>, d: Nat, +x: Fs.Node) -> {F14.ntake(N, M.nset(xs, d, x)) == M.nset(F14.ntake(N, xs), d, x) : List<&2, Fs.Node>}:
  match N, xs, d:
    case 0n, xs, d:
      {==}
    case 1n+p, Nil{}, d:
      {==}
    case 1n+p, Con{h, t}, 0n:
      {==}
    case 1n+p, Con{+h, t}, 1n+q:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => h <> z, F14.ntake(p, M.nset(t, q, x)), M.nset(F14.ntake(p, t), q, x), NT_NSET(p, t, q, x))

def NSET_NSET(xs: List<&2, Fs.Node>, d: Nat, +a: Fs.Node, +b: Fs.Node) -> {M.nset(M.nset(xs, d, a), d, b) == M.nset(xs, d, b) : List<&2, Fs.Node>}:
  match xs, d:
    case Nil{}, d:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{+h, t}, 1n+q:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => h <> z, M.nset(M.nset(t, q, a), q, b), M.nset(t, q, b), NSET_NSET(t, q, a, b))

def NSET_SELF(xs: List<&2, Fs.Node>, d: Nat) -> {M.nset(xs, d, M.nget(xs, d)) == xs : List<&2, Fs.Node>}:
  match xs, d:
    case Nil{}, d:
      {==}
    case Con{h, t}, 0n:
      {==}
    case Con{+h, +t}, 1n+q:
      Equal.cong(List<&2, Fs.Node>, List<&2, Fs.Node>, z => h <> z, M.nset(t, q, M.nget(t, q)), t, NSET_SELF(t, q))

def LT_SUC(a: Nat, N: Nat, +h: {Nat.is_lt(a, N) == True{} : Bool}) -> {Nat.is_lt(a, 1n+N) == True{} : Bool}:
  match a, N:
    case a, 0n:
      Nt.clash.lt0({Nat.is_lt(a, 1n) == True{} : Bool}, a, h)
    case 0n, 1n+q:
      {==}
    case 1n+p, 1n+q:
      LT_SUC(p, q, h)

def NLT_SUC(a: Nat) -> {Nat.is_lt(1n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      NLT_SUC(p)

# The frame equation
# ------------------

def FR_REFL(+NS: List<&2, Fs.Node>, +td: Nat) -> {F14.ntake(M.nlen(NS), NS) == M.nset(NS, td, M.nget(NS, td)) : List<&2, Fs.Node>}:
  Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(NS), NS), NS, M.nset(NS, td, M.nget(NS, td)), F17.NT_ALL(NS), Equal.sym(List<&2, Fs.Node>, M.nset(NS, td, M.nget(NS, td)), NS, NSET_SELF(NS, td)))

# td set in a list xs extending NS
def FR_SETX(+xs: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +td: Nat, +Y: Fs.Node,
    +e: {F14.ntake(M.nlen(NS), xs) == NS : List<&2, Fs.Node>}, +hlt: {Nat.is_lt(td, M.nlen(xs)) == True{} : Bool})
    -> {F14.ntake(M.nlen(NS), M.nset(xs, td, Y)) == M.nset(NS, td, M.nget(M.nset(xs, td, Y), td)) : List<&2, Fs.Node>}:
  -L = List<&2, Fs.Node>
  +N = M.nlen(NS)
  Equal.trans(L, F14.ntake(N, M.nset(xs, td, Y)), M.nset(F14.ntake(N, xs), td, Y), M.nset(NS, td, M.nget(M.nset(xs, td, Y), td)), NT_NSET(N, xs, td, Y),
    Equal.trans(L, M.nset(F14.ntake(N, xs), td, Y), M.nset(NS, td, Y), M.nset(NS, td, M.nget(M.nset(xs, td, Y), td)),
      Equal.cong(L, L, z => M.nset(z, td, Y), F14.ntake(N, xs), NS, e),
      Equal.cong(Fs.Node, L, z => M.nset(NS, td, z), Y, M.nget(M.nset(xs, td, Y), td), Equal.sym(Fs.Node, M.nget(M.nset(xs, td, Y), td), Y, F1.ngs_eq(xs, td, Y, hlt)))))

def NT_NAPP(+NS: List<&2, Fs.Node>, +n: Fs.Node) -> {F14.ntake(M.nlen(NS), M.napp(NS, [n])) == NS : List<&2, Fs.Node>}:
  Equal.trans(List<&2, Fs.Node>, F14.ntake(M.nlen(NS), M.napp(NS, [n])), F14.ntake(M.nlen(NS), NS), NS, F14.NT_APP(M.nlen(NS), NS, [n], F3.NLT_REFL(M.nlen(NS))), F17.NT_ALL(NS))

def NLEN_NAPP_LT(+NS: List<&2, Fs.Node>, +n: Fs.Node, +td: Nat, +h: {Nat.is_lt(td, M.nlen(NS)) == True{} : Bool}) -> {Nat.is_lt(td, M.nlen(M.napp(NS, [n]))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(td, M.nlen(M.napp(NS, [n]))), Nat.is_lt(td, 1n+M.nlen(NS)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(td, z), M.nlen(M.napp(NS, [n])), 1n+M.nlen(NS), F1.nlen_app(NS, n)), LT_SUC(td, M.nlen(NS), h))

# a new node named in td
def FR_MK(+NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +c: String, +n: Fs.Node, +hlt: {Nat.is_lt(td, M.nlen(NS)) == True{} : Bool})
    -> {F14.ntake(M.nlen(NS), Fs.nodes(F4.mk(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, c, n))) == M.nset(NS, td, M.nget(Fs.nodes(F4.mk(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, c, n)), td)) : List<&2, Fs.Node>}:
  FR_SETX(M.napp(NS, [n]), NS, td, M.n_addkid(M.nget(NS, td), tn, Fs.Kid{c, M.nlen(NS)}), NT_NAPP(NS, n), NLEN_NAPP_LT(NS, n, td, hlt))

# a name added in td
def FR_ADD(+NS: List<&2, Fs.Node>, +r: Nat, +c0: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +td: Nat, +c: String, +j: Nat, +hlt: {Nat.is_lt(td, M.nlen(NS)) == True{} : Bool})
    -> {F14.ntake(M.nlen(NS), Fs.nodes(M.addkid(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, c, j))) == M.nset(NS, td, M.nget(Fs.nodes(M.addkid(Fs.World{NS, r, c0, us, gs, eu, eg, um, tn}, td, c, j)), td)) : List<&2, Fs.Node>}:
  FR_SETX(NS, NS, td, M.n_addkid(M.nget(NS, td), tn, Fs.Kid{c, j}), F17.NT_ALL(NS), hlt)

# two steps at the same directory
def FR_TR(+NS1: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +NS3: List<&2, Fs.Node>, +td: Nat, +hl: {Nat.is_lt(M.nlen(NS2), M.nlen(NS1)) == False{} : Bool},
    +h1: {F14.ntake(M.nlen(NS1), NS2) == M.nset(NS1, td, M.nget(NS2, td)) : List<&2, Fs.Node>},
    +h2: {F14.ntake(M.nlen(NS2), NS3) == M.nset(NS2, td, M.nget(NS3, td)) : List<&2, Fs.Node>})
    -> {F14.ntake(M.nlen(NS1), NS3) == M.nset(NS1, td, M.nget(NS3, td)) : List<&2, Fs.Node>}:
  -L = List<&2, Fs.Node>
  +N1 = M.nlen(NS1)
  +N2 = M.nlen(NS2)
  +x2 = M.nget(NS2, td)
  +x3 = M.nget(NS3, td)
  Equal.trans(L, F14.ntake(N1, NS3), F14.ntake(N1, F14.ntake(N2, NS3)), M.nset(NS1, td, x3),
    Equal.sym(L, F14.ntake(N1, F14.ntake(N2, NS3)), F14.ntake(N1, NS3), F17.NT_TT(N1, N2, NS3, hl)),
    Equal.trans(L, F14.ntake(N1, F14.ntake(N2, NS3)), F14.ntake(N1, M.nset(NS2, td, x3)), M.nset(NS1, td, x3),
      Equal.cong(L, L, z => F14.ntake(N1, z), F14.ntake(N2, NS3), M.nset(NS2, td, x3), h2),
      Equal.trans(L, F14.ntake(N1, M.nset(NS2, td, x3)), M.nset(F14.ntake(N1, NS2), td, x3), M.nset(NS1, td, x3), NT_NSET(N1, NS2, td, x3),
        Equal.trans(L, M.nset(F14.ntake(N1, NS2), td, x3), M.nset(M.nset(NS1, td, x2), td, x3), M.nset(NS1, td, x3),
          Equal.cong(L, L, z => M.nset(z, td, x3), F14.ntake(N1, NS2), M.nset(NS1, td, x2), h1),
          NSET_NSET(NS1, td, x2, x3)))))

# a step at td, then a subtree below L >= nlen NS0 > td
def FR_CHILD(+NS0: List<&2, Fs.Node>, +NS1: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +td: Nat, +L: Nat,
    +hN: {Nat.is_lt(M.nlen(NS1), M.nlen(NS0)) == False{} : Bool}, +hL: {Nat.is_lt(L, M.nlen(NS0)) == False{} : Bool}, +htd: {Nat.is_lt(td, M.nlen(NS0)) == True{} : Bool},
    +h01: {F14.ntake(M.nlen(NS0), NS1) == M.nset(NS0, td, M.nget(NS1, td)) : List<&2, Fs.Node>},
    +h12: {F14.ntake(M.nlen(NS1), NS2) == M.nset(NS1, L, M.nget(NS2, L)) : List<&2, Fs.Node>})
    -> {F14.ntake(M.nlen(NS0), NS2) == M.nset(NS0, td, M.nget(NS2, td)) : List<&2, Fs.Node>}:
  -L2 = List<&2, Fs.Node>
  +N0 = M.nlen(NS0)
  +N1 = M.nlen(NS1)
  +eT = Equal.trans(L2, F14.ntake(N0, NS2), F14.ntake(N0, F14.ntake(N1, NS2)), F14.ntake(N0, NS1),
    Equal.sym(L2, F14.ntake(N0, F14.ntake(N1, NS2)), F14.ntake(N0, NS2), F17.NT_TT(N0, N1, NS2, hN)),
    Equal.trans(L2, F14.ntake(N0, F14.ntake(N1, NS2)), F14.ntake(N0, M.nset(NS1, L, M.nget(NS2, L))), F14.ntake(N0, NS1),
      Equal.cong(L2, L2, z => F14.ntake(N0, z), F14.ntake(N1, NS2), M.nset(NS1, L, M.nget(NS2, L)), h12),
      F14.NT_SET(N0, NS1, L, M.nget(NS2, L), hL)))
  +eg = F14.NTG(NS2, NS1, td, N0, eT, htd)
  Equal.trans(L2, F14.ntake(N0, NS2), F14.ntake(N0, NS1), M.nset(NS0, td, M.nget(NS2, td)), eT,
    Equal.trans(L2, F14.ntake(N0, NS1), M.nset(NS0, td, M.nget(NS1, td)), M.nset(NS0, td, M.nget(NS2, td)), h01,
      Equal.cong(Fs.Node, L2, z => M.nset(NS0, td, z), M.nget(NS1, td), M.nget(NS2, td), Equal.sym(Fs.Node, M.nget(NS2, td), M.nget(NS1, td), eg))))

# slices above td within the old list are kept
def FR_SL(+NS1: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +td: Nat, +A: Nat, +B: Nat, +hA: {Nat.is_lt(td, A) == True{} : Bool}, +hB: {Nat.is_lt(M.nlen(NS1), B) == False{} : Bool},
    +h: {F14.ntake(M.nlen(NS1), NS2) == M.nset(NS1, td, M.nget(NS2, td)) : List<&2, Fs.Node>})
    -> {F17.sl(A, B, NS2) == F17.sl(A, B, NS1) : List<&2, Fs.Node>}:
  -L = List<&2, Fs.Node>
  +N1 = M.nlen(NS1)
  +x = M.nget(NS2, td)
  Equal.trans(L, F17.ndrop(A, F14.ntake(B, NS2)), F17.ndrop(A, F14.ntake(B, F14.ntake(N1, NS2))), F17.ndrop(A, F14.ntake(B, NS1)),
    Equal.cong(L, L, z => F17.ndrop(A, z), F14.ntake(B, NS2), F14.ntake(B, F14.ntake(N1, NS2)), Equal.sym(L, F14.ntake(B, F14.ntake(N1, NS2)), F14.ntake(B, NS2), F17.NT_TT(B, N1, NS2, hB))),
    Equal.trans(L, F17.ndrop(A, F14.ntake(B, F14.ntake(N1, NS2))), F17.ndrop(A, F14.ntake(B, M.nset(NS1, td, x))), F17.ndrop(A, F14.ntake(B, NS1)),
      Equal.cong(L, L, z => F17.ndrop(A, F14.ntake(B, z)), F14.ntake(N1, NS2), M.nset(NS1, td, x), h),
      F17.SL_LO(A, B, NS1, td, x, hA)))

# below the old list, every node other than td is kept
def FR_GET(+NS1: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +td: Nat, +j: Nat, +hj: {Nat.is_lt(j, M.nlen(NS1)) == True{} : Bool}, +hne: {Nat.is_eq(td, j) == False{} : Bool},
    +h: {F14.ntake(M.nlen(NS1), NS2) == M.nset(NS1, td, M.nget(NS2, td)) : List<&2, Fs.Node>})
    -> {M.nget(NS2, j) == M.nget(NS1, j) : Fs.Node}:
  +N1 = M.nlen(NS1)
  +x = M.nget(NS2, td)
  Equal.trans(Fs.Node, M.nget(NS2, j), M.nget(F14.ntake(N1, NS2), j), M.nget(NS1, j), Equal.sym(Fs.Node, M.nget(F14.ntake(N1, NS2), j), M.nget(NS2, j), F14.NTK(N1, NS2, j, hj)),
    Equal.trans(Fs.Node, M.nget(F14.ntake(N1, NS2), j), M.nget(M.nset(NS1, td, x), j), M.nget(NS1, j),
      Equal.cong(List<&2, Fs.Node>, Fs.Node, z => M.nget(z, j), F14.ntake(N1, NS2), M.nset(NS1, td, x), h),
      F1.ngs_ne(NS1, td, j, x, hne)))
