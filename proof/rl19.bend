# bridge-real, layer 19: a member's plan against the held stack (core's
# mc_plan). With N = pd_names(stk, []) (the held names, outermost first)
# and P the member's parents, c = common(N, P) names are shared, the
# k = lnat(ldrop(c, N)) innermost held ones are closed (POPS) and
# ldrop(c, P) are opened (PAR). For a valid stack (rl4 stk_d Some d0,
# rl18 sdec below flen(fds)) whose parents resolve from the cwd (tame:
# tres(P) == Some td), STK_PLAN gives:
#   - k <= slen(stk) (POPS's hk),
#   - after the closes (sdrop/fcl) the stack is still valid, on d1, its
#     words below flen(fcl(..)) (= flen(fds), FCL_LEN),
#   - the parents still to open resolve from d1 to td (tres; fsm3 CP via
#     CPB_CP/TRES_CPB),
# KEEP: the kept stack's names are ltake(c, N) (= ltake(c, P): CM).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl17.bend as RL17
import ./rl18.bend as RL18
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# Lists of names
# --------------

def ltake(n: Nat, +xs: List<&2, String>) -> List<&2, String>:
  match n, xs:
    case 0n, r:
      []
    case 1n+p, Nil{}:
      []
    case 1n+p, Con{h, t}:
      h <> ltake(p, t)

def ltail(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def TD(n: Nat, +xs: List<&2, String>) -> {List.append(&2, String, ltake(n, xs), Tar.ldrop(n, xs)) == xs : List<&2, String>}:
  match n, xs:
    case 0n, r:
      {==}
    case 1n+p, Nil{}:
      {==}
    case 1n+p, Con{+h, +t}:
      Equal.cong(List<&2, String>, List<&2, String>, z => h <> z, List.append(&2, String, ltake(p, t), Tar.ldrop(p, t)), t, TD(p, t))

def CM.c(e: Bool, +x: String, +y: String, +s: List<&2, String>, +t: List<&2, String>, +he: {String.eq(x, y) == e : Bool},
    +ih: {ltake(Tar.common(s, t), s) == ltake(Tar.common(s, t), t) : List<&2, String>})
    -> {ltake(Bool.pick(Nat, e, (1n + Tar.common(s, t) : Nat), 0n), x <> s) == ltake(Bool.pick(Nat, e, (1n + Tar.common(s, t) : Nat), 0n), y <> t) : List<&2, String>}:
  match e:
    case True{}:
      +k = Tar.common(s, t)
      Equal.trans(List<&2, String>, x <> ltake(k, s), x <> ltake(k, t), y <> ltake(k, t),
        Equal.cong(List<&2, String>, List<&2, String>, z => x <> z, ltake(k, s), ltake(k, t), ih),
        Equal.cong(String, List<&2, String>, z => z <> ltake(k, t), x, y, F1.seqs(x, y, he)))
    case False{}:
      {==}

# the shared prefix is the same on both sides
def CM(a: List<&2, String>, +b: List<&2, String>) -> {ltake(Tar.common(a, b), a) == ltake(Tar.common(a, b), b) : List<&2, String>}:
  match a, b:
    case Nil{}, y:
      {==}
    case Con{+x, +s}, Nil{}:
      {==}
    case Con{+x, +s}, Con{+y, +t}:
      CM.c(String.eq(x, y), x, y, s, t, {==}, CM(s, t))

def RR(R: List<&2, String>, +a: List<&2, String>, +b: List<&2, String>) -> {List.reverse.go(&2, String, List.reverse.go(&2, String, R, a), b) == List.reverse.go(&2, String, a, List.append(&2, String, R, b)) : List<&2, String>}:
  match R:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RR(t, h <> a, b)

def APPN(a: List<&2, String>) -> {List.append(&2, String, a, []) == a : List<&2, String>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, String>, List<&2, String>, z => h <> z, List.append(&2, String, t, []), t, APPN(t))

def RG2S(s: List<&2, String>, +out: List<&2, String>, +acc: List<&2, String>) -> {List.reverse.go(&2, String, List.append(&2, String, s, out), acc) == List.reverse.go(&2, String, out, List.reverse.go(&2, String, s, acc)) : List<&2, String>}:
  match s:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RG2S(t, out, h <> acc)

def RGAS(xs: List<&2, String>, +a: List<&2, String>, +y: List<&2, String>) -> {List.reverse.go(&2, String, xs, List.append(&2, String, a, y)) == List.append(&2, String, List.reverse.go(&2, String, xs, a), y) : List<&2, String>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RGAS(t, h <> a, y)

def DS(m: Nat, +Z: List<&2, String>) -> {Tar.ldrop(1n+m, Z) == ltail(Tar.ldrop(m, Z)) : List<&2, String>}:
  match m, Z:
    case 0n, Nil{}:
      {==}
    case 0n, Con{h, t}:
      {==}
    case 1n+(+q), Nil{}:
      {==}
    case 1n+(+q), Con{h, +t}:
      DS(q, t)

def LDR(D: List<&2, String>, +X: List<&2, String>) -> {Tar.ldrop(Tar.lnat(D), List.reverse.go(&2, String, D, X)) == X : List<&2, String>}:
  match D:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +Y = List.reverse.go(&2, String, t, h <> X)
      Equal.trans(List<&2, String>, Tar.ldrop(1n+Tar.lnat(t), Y), ltail(Tar.ldrop(Tar.lnat(t), Y)), X, DS(Tar.lnat(t), Y),
        Equal.cong(List<&2, String>, List<&2, String>, z => ltail(z), Tar.ldrop(Tar.lnat(t), Y), h <> X, LDR(t, h <> X)))

def RVL(D: List<&2, String>, +Y: List<&2, String>) -> {Tar.lnat(List.reverse.go(&2, String, D, Y)) == Nat.add(Tar.lnat(D), Tar.lnat(Y)) : Nat}:
  match D:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Tar.lnat(List.reverse.go(&2, String, t, h <> Y)), Nat.add(Tar.lnat(t), (1n + Tar.lnat(Y) : Nat)), 1n+Nat.add(Tar.lnat(t), Tar.lnat(Y)),
        RVL(t, h <> Y), Arr.C4.Nat.add_succ(Tar.lnat(t), Tar.lnat(Y)))

# The stack's names
# -----------------

# innermost first
def sn(stk: List<&2, Tar.Pd>) -> List<&2, String>:
  match stk:
    case Nil{}:
      []
    case Con{Tar.Pd{n, fd}, t}:
      n <> sn(t)

def PDN(stk: List<&2, Tar.Pd>, +acc: List<&2, String>) -> {Tar.pd_names(stk, acc) == List.reverse.go(&2, String, sn(stk), acc) : List<&2, String>}:
  match stk:
    case Nil{}:
      {==}
    case Con{p, +t}:
      match p:
        case Tar.Pd{+n, fd}:
          PDN(t, n <> acc)

def LSN(stk: List<&2, Tar.Pd>) -> {Tar.lnat(sn(stk)) == RL13.slen(stk) : Nat}:
  match stk:
    case Nil{}:
      {==}
    case Con{p, +t}:
      match p:
        case Tar.Pd{n, fd}:
          Equal.cong(Nat, Nat, z => 1n+z, Tar.lnat(sn(t)), RL13.slen(t), LSN(t))

def SND(k: Nat, +stk: List<&2, Tar.Pd>) -> {sn(RL13.sdrop(k, stk)) == Tar.ldrop(k, sn(stk)) : List<&2, String>}:
  match k, stk:
    case 0n, s:
      {==}
    case 1n+(+q), Nil{}:
      {==}
    case 1n+(+q), Con{p, +t}:
      match p:
        case Tar.Pd{n, fd}:
          SND(q, t)

def SNV(+stk: List<&2, Tar.Pd>) -> {sn(stk) == List.reverse.go(&2, String, Tar.pd_names(stk, []), []) : List<&2, String>}:
  +S = sn(stk)
  Equal.sym(List<&2, String>, List.reverse.go(&2, String, Tar.pd_names(stk, []), []), S,
    Equal.trans(List<&2, String>, List.reverse.go(&2, String, Tar.pd_names(stk, []), []), List.reverse.go(&2, String, List.reverse.go(&2, String, S, []), []), S,
      Equal.cong(List<&2, String>, List<&2, String>, z => List.reverse.go(&2, String, z, []), Tar.pd_names(stk, []), List.reverse.go(&2, String, S, []), PDN(stk, [])),
      Equal.trans(List<&2, String>, List.reverse.go(&2, String, List.reverse.go(&2, String, S, []), []), List.append(&2, String, S, []), S, RR(S, [], []), APPN(S))))

# the plan's names
def pn(+stk: List<&2, Tar.Pd>) -> List<&2, String>:
  Tar.pd_names(stk, [])

def pc(+stk: List<&2, Tar.Pd>, +P: List<&2, String>) -> Nat:
  Tar.common(pn(stk), P)

def pk(+stk: List<&2, Tar.Pd>, +P: List<&2, String>) -> Nat:
  Tar.lnat(Tar.ldrop(pc(stk, P), pn(stk)))

# sn(stk) split at c: the dropped part reversed onto the kept part reversed
def SNS(+stk: List<&2, Tar.Pd>, +c: Nat)
    -> {sn(stk) == List.reverse.go(&2, String, Tar.ldrop(c, pn(stk)), List.reverse.go(&2, String, ltake(c, pn(stk)), [])) : List<&2, String>}:
  +N = pn(stk)
  +T = ltake(c, N)
  +D = Tar.ldrop(c, N)
  Equal.trans(List<&2, String>, sn(stk), List.reverse.go(&2, String, N, []), List.reverse.go(&2, String, D, List.reverse.go(&2, String, T, [])), SNV(stk),
    Equal.trans(List<&2, String>, List.reverse.go(&2, String, N, []), List.reverse.go(&2, String, List.append(&2, String, T, D), []), List.reverse.go(&2, String, D, List.reverse.go(&2, String, T, [])),
      Equal.cong(List<&2, String>, List<&2, String>, z => List.reverse.go(&2, String, z, []), N, List.append(&2, String, T, D), Equal.sym(List<&2, String>, List.append(&2, String, T, D), N, TD(c, N))),
      RG2S(T, D, [])))

# the kept stack's names
def KEEP(+stk: List<&2, Tar.Pd>, +c: Nat) -> {Tar.pd_names(RL13.sdrop(Tar.lnat(Tar.ldrop(c, pn(stk))), stk), []) == ltake(c, pn(stk)) : List<&2, String>}:
  +N = pn(stk)
  +T = ltake(c, N)
  +D = Tar.ldrop(c, N)
  +k = Tar.lnat(D)
  +Y = List.reverse.go(&2, String, T, [])
  +S2 = RL13.sdrop(k, stk)
  +eS = Equal.trans(List<&2, String>, sn(S2), Tar.ldrop(k, sn(stk)), Y, SND(k, stk),
    Equal.trans(List<&2, String>, Tar.ldrop(k, sn(stk)), Tar.ldrop(k, List.reverse.go(&2, String, D, Y)), Y,
      Equal.cong(List<&2, String>, List<&2, String>, z => Tar.ldrop(k, z), sn(stk), List.reverse.go(&2, String, D, Y), SNS(stk, c)),
      LDR(D, Y)))
  Equal.trans(List<&2, String>, Tar.pd_names(S2, []), List.reverse.go(&2, String, sn(S2), []), T, PDN(S2, []),
    Equal.trans(List<&2, String>, List.reverse.go(&2, String, sn(S2), []), List.reverse.go(&2, String, Y, []), T,
      Equal.cong(List<&2, String>, List<&2, String>, z => List.reverse.go(&2, String, z, []), sn(S2), Y, eS),
      Equal.trans(List<&2, String>, List.reverse.go(&2, String, Y, []), List.append(&2, String, T, []), T, RR(T, [], []), APPN(T))))

# no more closes than held parents (POPS's hk)
def HK(+stk: List<&2, Tar.Pd>, +c: Nat) -> {Nat.is_lt(RL13.slen(stk), Tar.lnat(Tar.ldrop(c, pn(stk)))) == False{} : Bool}:
  +N = pn(stk)
  +D = Tar.ldrop(c, N)
  +Y = List.reverse.go(&2, String, ltake(c, N), [])
  +eL = Equal.trans(Nat, RL13.slen(stk), Tar.lnat(sn(stk)), Nat.add(Tar.lnat(D), Tar.lnat(Y)), Equal.sym(Nat, Tar.lnat(sn(stk)), RL13.slen(stk), LSN(stk)),
    Equal.trans(Nat, Tar.lnat(sn(stk)), Tar.lnat(List.reverse.go(&2, String, D, Y)), Nat.add(Tar.lnat(D), Tar.lnat(Y)),
      Equal.cong(List<&2, String>, Nat, z => Tar.lnat(z), sn(stk), List.reverse.go(&2, String, D, Y), SNS(stk, c)), RVL(D, Y)))
  Equal.trans(Bool, Nat.is_lt(RL13.slen(stk), Tar.lnat(D)), Nat.is_lt(Nat.add(Tar.lnat(D), Tar.lnat(Y)), Tar.lnat(D)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Tar.lnat(D)), RL13.slen(stk), Nat.add(Tar.lnat(D), Tar.lnat(Y)), eL),
    Nt.le.nlt(Tar.lnat(D), Nat.add(Tar.lnat(D), Tar.lnat(Y)), Nt.le.addr(Tar.lnat(D), Tar.lnat(Y))))

# Resolution along a split path
# -----------------------------

def tm(m: Maybe<&2, Nat>, +b: List<&2, String>, +ns: List<&2, Fs.Node>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+e}:
      F16.tres(b, ns, e)

def TA.c(C: Bool, +t: List<&2, String>, +b: List<&2, String>, +ns: List<&2, Fs.Node>, +X: Nat,
    +ih: {F16.tres(List.append(&2, String, t, b), ns, X) == tm(F16.tres(t, ns, X), b, ns) : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, C, F16.tres(List.append(&2, String, t, b), ns, X), None{}) == tm(Bool.pick(Maybe<&2, Nat>, C, F16.tres(t, ns, X), None{}), b, ns) : Maybe<&2, Nat>}:
  match C:
    case True{}:
      ih
    case False{}:
      {==}

def TRES_APP(a: List<&2, String>, +b: List<&2, String>, +ns: List<&2, Fs.Node>, +d: Nat) -> {F16.tres(List.append(&2, String, a, b), ns, d) == tm(F16.tres(a, ns, d), b, ns) : Maybe<&2, Nat>}:
  match a:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +K = M.kfind(M.kids_of(M.nget(ns, d)), c)
      +X = M.mdef(K, 0n)
      TA.c(Bool.and(Bool.and(Maybe.is_some(&2, Nat, K), M.cname_ok(c)), M.is_dir(M.nget(ns, X))), t, b, ns, X, TRES_APP(t, b, ns, X))

def STK_TRES.c(+t: List<&2, Tar.Pd>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat,
    ih: @+d2: Nat -> @+em: {RL4.stk_d(t, fds, ns, cwd) == Some{d2} : Maybe<&2, Nat>} -> {F16.tres(Tar.pd_names(t, []), ns, cwd) == Some{d2} : Maybe<&2, Nat>},
    r: RL18.ST(t, n, fd, fds, ns, cwd, d))
    -> {F16.tres(Tar.pd_names(Con{Tar.Pd{n, fd}, t}, []), ns, cwd) == Some{d} : Maybe<&2, Nat>}:
  match r:
    case (+d2, r1):
      match r1:
        case (+em, +h2):
          +eT = RL18.FA_SOME(F16.tres([n], ns, d2), fd, fds, d, h2)
          +NT = Tar.pd_names(t, [])
          +L = List.reverse.go(&2, String, sn(t), [])
          +eP = Equal.trans(List<&2, String>, Tar.pd_names(t, [n]), List.reverse.go(&2, String, sn(t), [n]), List.append(&2, String, NT, [n]), PDN(t, [n]),
            Equal.trans(List<&2, String>, List.reverse.go(&2, String, sn(t), [n]), List.append(&2, String, L, [n]), List.append(&2, String, NT, [n]), RGAS(sn(t), [], [n]),
              Equal.cong(List<&2, String>, List<&2, String>, z => List.append(&2, String, z, [n]), L, NT, Equal.sym(List<&2, String>, NT, L, PDN(t, [])))))
          Equal.trans(Maybe<&2, Nat>, F16.tres(Tar.pd_names(t, [n]), ns, cwd), F16.tres(List.append(&2, String, NT, [n]), ns, cwd), Some{d},
            Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, ns, cwd), Tar.pd_names(t, [n]), List.append(&2, String, NT, [n]), eP),
            Equal.trans(Maybe<&2, Nat>, F16.tres(List.append(&2, String, NT, [n]), ns, cwd), tm(F16.tres(NT, ns, cwd), [n], ns), Some{d}, TRES_APP(NT, [n], ns, cwd),
              Equal.trans(Maybe<&2, Nat>, tm(F16.tres(NT, ns, cwd), [n], ns), tm(Some{d2}, [n], ns), Some{d},
                Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => tm(z, [n], ns), F16.tres(NT, ns, cwd), Some{d2}, ih(d2, em)), eT)))

# a valid stack's names lead from the cwd to its directory
def STK_TRES(stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat, +h: {RL4.stk_d(stk, fds, ns, cwd) == Some{d} : Maybe<&2, Nat>})
    -> {F16.tres(Tar.pd_names(stk, []), ns, cwd) == Some{d} : Maybe<&2, Nat>}:
  match stk:
    case Nil{}:
      h
    case Con{p, +t}:
      match p:
        case Tar.Pd{+n, +fd}:
          STK_TRES.c(t, n, fd, fds, ns, cwd, d, +d2 => +em => STK_TRES(t, fds, ns, cwd, d2, em), RL18.STK_T(t, n, fd, fds, ns, cwd, d, h))

# The closes
# ----------

def SS(+k: Nat, +stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat) -> Type:
  Sigma<&1, &1, Nat, d1 => {RL4.stk_d(RL13.sdrop(k, stk), fds, ns, cwd) == Some{d1} : Maybe<&2, Nat>}>

def SSD.c(+q: Nat, +t: List<&2, Tar.Pd>, +n: String, +fd: U32, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat,
    ih: @+d2: Nat -> @+em: {RL4.stk_d(t, fds, ns, cwd) == Some{d2} : Maybe<&2, Nat>} -> SS(q, t, fds, ns, cwd),
    r: RL18.ST(t, n, fd, fds, ns, cwd, d)) -> SS(1n+q, Con{Tar.Pd{n, fd}, t}, fds, ns, cwd):
  match r:
    case (+d2, r1):
      match r1:
        case (+em, h2):
          ih(d2, em)

# a valid stack's kept part is valid
def STK_SDROP(k: Nat, +stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d: Nat, +h: {RL4.stk_d(stk, fds, ns, cwd) == Some{d} : Maybe<&2, Nat>})
    -> SS(k, stk, fds, ns, cwd):
  match k, stk:
    case 0n, s:
      (d, h)
    case 1n+(+q), Nil{}:
      (cwd, {==})
    case 1n+(+q), Con{p, +t}:
      match p:
        case Tar.Pd{+n, +fd}:
          SSD.c(q, t, n, fd, fds, ns, cwd, d, +d2 => +em => STK_SDROP(q, t, fds, ns, cwd, d2, em), RL18.STK_T(t, n, fd, fds, ns, cwd, d, h))

# the bound below the kept words: the last closed word (B if none)
def sbound(k: Nat, +stk: List<&2, Tar.Pd>, +B: Nat) -> Nat:
  match k, stk:
    case 0n, s:
      B
    case 1n+(+q), Nil{}:
      B
    case 1n+(+q), Con{Tar.Pd{n, fd}, t}:
      sbound(q, t, U32.to_nat(fd))

def NT.c(b: Bool, +a: Nat, +B: Nat, +S: Nat, +hb: {Nat.is_lt(B, S) == b : Bool}, +h1: {Nat.is_lt(a, B) == True{} : Bool}, +h2: {Nat.is_lt(a, S) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(a, S), False{}, Equal.sym(Bool, Nat.is_lt(a, S), True{}, RL18.LT_TRANS(a, B, S, h1, hb)), h2))
    case False{}:
      {==}

def SB_LE(k: Nat, +stk: List<&2, Tar.Pd>, +B: Nat, +h: {RL4.sdec(stk, B) == True{} : Bool}) -> {Nat.is_lt(B, sbound(k, stk, B)) == False{} : Bool}:
  match k, stk:
    case 0n, s:
      F3.NLT_REFL(B)
    case 1n+(+q), Nil{}:
      F3.NLT_REFL(B)
    case 1n+(+q), Con{p, +t}:
      match p:
        case Tar.Pd{n, +fd}:
          +a = U32.to_nat(fd)
          +h1 = RL17.AND_L(Nat.is_lt(a, B), RL4.sdec(t, a), h)
          +h2 = RL17.AND_R(Nat.is_lt(a, B), RL4.sdec(t, a), h)
          +S = sbound(q, t, a)
          NT.c(Nat.is_lt(B, S), a, B, S, {==}, h1, SB_LE(q, t, a, h2))

def SDEC_DROP(k: Nat, +stk: List<&2, Tar.Pd>, +B: Nat, +h: {RL4.sdec(stk, B) == True{} : Bool}) -> {RL4.sdec(RL13.sdrop(k, stk), sbound(k, stk, B)) == True{} : Bool}:
  match k, stk:
    case 0n, s:
      h
    case 1n+(+q), Nil{}:
      {==}
    case 1n+(+q), Con{p, +t}:
      match p:
        case Tar.Pd{n, +fd}:
          +a = U32.to_nat(fd)
          SDEC_DROP(q, t, a, RL17.AND_R(Nat.is_lt(a, B), RL4.sdec(t, a), h))

def FCL_LEN(k: Nat, +stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>) -> {M.flen(RL13.fcl(k, stk, fds)) == M.flen(fds) : Nat}:
  match k, stk:
    case 0n, s:
      {==}
    case 1n+(+q), Nil{}:
      {==}
    case 1n+(+q), Con{p, +t}:
      match p:
        case Tar.Pd{n, +fd}:
          +F2 = M.fset(fds, U32.to_nat(fd), M.FdNone{})
          Equal.trans(Nat, M.flen(RL13.fcl(q, t, F2)), M.flen(F2), M.flen(fds), FCL_LEN(q, t, F2), F3.FLS(fds, U32.to_nat(fd), M.FdNone{}))

# the closes keep the kept stack's resolution
def STK_FCL(k: Nat, +stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +B: Nat, +h: {RL4.sdec(stk, B) == True{} : Bool})
    -> {RL4.stk_d(RL13.sdrop(k, stk), RL13.fcl(k, stk, fds), ns, cwd) == RL4.stk_d(RL13.sdrop(k, stk), fds, ns, cwd) : Maybe<&2, Nat>}:
  match k, stk:
    case 0n, s:
      {==}
    case 1n+(+q), Nil{}:
      {==}
    case 1n+(+q), Con{p, +t}:
      match p:
        case Tar.Pd{n, +fd}:
          +a = U32.to_nat(fd)
          +h2 = RL17.AND_R(Nat.is_lt(a, B), RL4.sdec(t, a), h)
          +F2 = M.fset(fds, a, M.FdNone{})
          +S2 = RL13.sdrop(q, t)
          Equal.trans(Maybe<&2, Nat>, RL4.stk_d(S2, RL13.fcl(q, t, F2), ns, cwd), RL4.stk_d(S2, F2, ns, cwd), RL4.stk_d(S2, fds, ns, cwd),
            STK_FCL(q, t, F2, ns, cwd, a, h2),
            RL18.STK_FR_SET(S2, fds, a, M.FdNone{}, ns, cwd, sbound(q, t, a), SDEC_DROP(q, t, a, h2), SB_LE(q, t, a, h2)))

# The plan
# --------

def ptodo(+stk: List<&2, Tar.Pd>, +P: List<&2, String>) -> List<&2, String>:
  Tar.ldrop(pc(stk, P), P)

def PL(+stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +P: List<&2, String>, +td: Nat) -> Type:
  Sigma<&1, &1, {Nat.is_lt(RL13.slen(stk), pk(stk, P)) == False{} : Bool}, h0 => Sigma<&1, &1, Nat, d1 =>
    Sigma<&1, &1, {RL4.stk_d(RL13.sdrop(pk(stk, P), stk), RL13.fcl(pk(stk, P), stk, fds), ns, cwd) == Some{d1} : Maybe<&2, Nat>}, h1 =>
    Sigma<&1, &1, {RL4.sdec(RL13.sdrop(pk(stk, P), stk), M.flen(RL13.fcl(pk(stk, P), stk, fds))) == True{} : Bool}, h2 =>
    {F16.tres(ptodo(stk, P), ns, d1) == Some{td} : Maybe<&2, Nat>}>>>>

def STK_PLAN.c(+stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +P: List<&2, String>, +td: Nat,
    +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool}, +hP: {F16.tres(P, ns, cwd) == Some{td} : Maybe<&2, Nat>}, r: SS(pk(stk, P), stk, fds, ns, cwd))
    -> PL(stk, fds, ns, cwd, P, td):
  match r:
    case (+d1, +e1):
      +c = pc(stk, P)
      +k = pk(stk, P)
      +B = M.flen(fds)
      +S2 = RL13.sdrop(k, stk)
      +F2 = RL13.fcl(k, stk, fds)
      +T = ltake(c, P)
      +todo = Tar.ldrop(c, P)
      +h1 = Equal.trans(Maybe<&2, Nat>, RL4.stk_d(S2, F2, ns, cwd), RL4.stk_d(S2, fds, ns, cwd), Some{d1}, STK_FCL(k, stk, fds, ns, cwd, B, hQ), e1)
      +hl = Equal.trans(Bool, Nat.is_lt(M.flen(F2), sbound(k, stk, B)), Nat.is_lt(B, sbound(k, stk, B)), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, sbound(k, stk, B)), M.flen(F2), B, FCL_LEN(k, stk, fds)), SB_LE(k, stk, B, hQ))
      +h2 = RL18.SDEC_MONO(S2, sbound(k, stk, B), M.flen(F2), SDEC_DROP(k, stk, B, hQ), hl)
      +eK = Equal.trans(List<&2, String>, Tar.pd_names(S2, []), ltake(c, pn(stk)), T, KEEP(stk, c), CM(pn(stk), P))
      +eT = Equal.trans(Maybe<&2, Nat>, F16.tres(T, ns, cwd), F16.tres(Tar.pd_names(S2, []), ns, cwd), Some{d1},
        Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, ns, cwd), T, Tar.pd_names(S2, []), Equal.sym(List<&2, String>, Tar.pd_names(S2, []), T, eK)),
        STK_TRES(S2, fds, ns, cwd, d1, e1))
      +h3 = Equal.trans(Maybe<&2, Nat>, tm(Some{d1}, todo, ns), tm(F16.tres(T, ns, cwd), todo, ns), Some{td},
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => tm(z, todo, ns), Some{d1}, F16.tres(T, ns, cwd), Equal.sym(Maybe<&2, Nat>, F16.tres(T, ns, cwd), Some{d1}, eT)),
        Equal.trans(Maybe<&2, Nat>, tm(F16.tres(T, ns, cwd), todo, ns), F16.tres(List.append(&2, String, T, todo), ns, cwd), Some{td},
          Equal.sym(Maybe<&2, Nat>, F16.tres(List.append(&2, String, T, todo), ns, cwd), tm(F16.tres(T, ns, cwd), todo, ns), TRES_APP(T, todo, ns, cwd)),
          Equal.trans(Maybe<&2, Nat>, F16.tres(List.append(&2, String, T, todo), ns, cwd), F16.tres(P, ns, cwd), Some{td},
            Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, ns, cwd), List.append(&2, String, T, todo), P, TD(c, P)), hP)))
      (HK(stk, c), (d1, (h1, (h2, h3))))

# a member's plan against a valid stack, its parents resolving to td
def STK_PLAN(+stk: List<&2, Tar.Pd>, +fds: List<&2, M.Fd>, +ns: List<&2, Fs.Node>, +cwd: Nat, +d0: Nat, +P: List<&2, String>, +td: Nat,
    +hS: {RL4.stk_d(stk, fds, ns, cwd) == Some{d0} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool}, +hP: {F16.tres(P, ns, cwd) == Some{td} : Maybe<&2, Nat>})
    -> PL(stk, fds, ns, cwd, P, td):
  STK_PLAN.c(stk, fds, ns, cwd, P, td, hQ, hP, STK_SDROP(pk(stk, P), stk, fds, ns, cwd, d0, hS))
