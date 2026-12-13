# bridge-real, layer 16: tar x's name splitting is fsm's. core's comps
# (components '/'-separated, "" and "." dropped, read with a reversed
# current component) equals fsm's no_dots(comps s) for every name
# (COMPS_EQ), so a name fs_apply cleans to Some cs is split by tar x into
# cs (CLEAN_CS). Also FX_UDEV: a device member as non-root is skipped at
# x_own (a message, the member bad), the world unchanged (fsm5 EDEV_U).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./rl7.bend as RL7
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr

# A device as non-root
# --------------------

def FX_UDEV(+p: Nat, +k: U32, +hk: {Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52)) == True{} : Bool}, +mc: Tar.Mc, +x: Tar.Xs, +ps: M.Ps)
    -> {RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_udev(Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52)), mc, x), ps}) == RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_bad(x)}, ps}) : RL7.Fz}:
  %Equal.sym(Bool, Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52)), True{}, hk) : {RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_udev(_, mc, x), ps}) == RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_bad(x)}, ps}) : RL7.Fz}
  {==}

# Names
# -----

def SREV(s: String, +acc: String) -> {Ustar.srev(s, acc) == M.srev(s, acc) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      SREV(t, SCon{h, acc})

def SRNE(s: String, +h0: Char, +a0: String) -> {String.eq(M.srev(s, SCon{h0, a0}), "") == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      SRNE(t, h, SCon{h0, a0})

def CPB(b: Bool, +W: String, +A: List<&2, String>) -> {Bool.pick(List<&2, String>, Bool.or(False{}, b), A, W <> A) == M.sapp(Bool.pick(List<&2, String>, b, [], [W]), A) : List<&2, String>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def CPUSH(cur: String, +a: List<&2, String>) -> {Tar.cpush(cur, M.no_dots(a)) == M.no_dots(M.push(cur, a)) : List<&2, String>}:
  match cur:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      +W = M.srev(SCon{h, t}, "")
      +A = M.no_dots(a)
      +R = M.sapp(Bool.pick(List<&2, String>, String.eq(W, "."), [], [W]), A)
      %Equal.sym(String, Ustar.srev(SCon{h, t}, ""), W, SREV(SCon{h, t}, "")) : {Bool.pick(List<&2, String>, Bool.or(String.eq(_, ""), String.eq(_, ".")), A, _ <> A) == R : List<&2, String>}
      %Equal.sym(Bool, String.eq(W, ""), False{}, SRNE(t, h, "")) : {Bool.pick(List<&2, String>, Bool.or(_, String.eq(W, ".")), A, W <> A) == R : List<&2, String>}
      CPB(String.eq(W, "."), W, A)

def NDR2(b: Bool, +c: String, +T: List<&2, String>, +A2: List<&2, String>)
    -> {List.reverse.go(&2, String, T, M.sapp(Bool.pick(List<&2, String>, b, [], [c]), A2)) == List.reverse.go(&2, String, M.sapp(Bool.pick(List<&2, String>, b, [], [c]), T), A2) : List<&2, String>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ND_REV(L: List<&2, String>, +A: List<&2, String>) -> {M.no_dots(List.reverse.go(&2, String, L, A)) == List.reverse.go(&2, String, M.no_dots(L), M.no_dots(A)) : List<&2, String>}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      Equal.trans(List<&2, String>, M.no_dots(List.reverse.go(&2, String, t, c <> A)), List.reverse.go(&2, String, M.no_dots(t), M.no_dots(c <> A)), List.reverse.go(&2, String, M.no_dots(Con{c, t}), M.no_dots(A)),
        ND_REV(t, c <> A), NDR2(M.is_dot(c), c, M.no_dots(t), M.no_dots(A)))

def CG.s(b: Bool, +x: U32, +t: String, +cur: String, +accM: List<&2, String>, +he: {U32.is_eq(x, 47) == b : Bool},
    ih: @+c2: String -> @+a2: List<&2, String> -> {List.reverse(&2, String, Tar.comps_go(t, c2, M.no_dots(a2), Ustar.head_is(t, 47))) == M.no_dots(M.sp(t, c2, a2)) : List<&2, String>})
    -> {List.reverse(&2, String, Tar.comps_go(SCon{Chr{x}, t}, cur, M.no_dots(accM), Ustar.head_is(SCon{Chr{x}, t}, 47))) == M.no_dots(M.sp(SCon{Chr{x}, t}, cur, accM)) : List<&2, String>}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(x, 47), True{}, he) : {List.reverse(&2, String, Tar.comps_go(SCon{Chr{x}, t}, cur, M.no_dots(accM), _)) == M.no_dots(M.sp(t, M.sp_cur(_, x, cur), M.sp_acc(_, cur, accM))) : List<&2, String>}
      %Equal.sym(List<&2, String>, Tar.cpush(cur, M.no_dots(accM)), M.no_dots(M.push(cur, accM)), CPUSH(cur, accM)) : {List.reverse(&2, String, Tar.comps_go(t, "", _, Ustar.head_is(t, 47))) == M.no_dots(M.sp(t, "", M.push(cur, accM))) : List<&2, String>}
      ih("", M.push(cur, accM))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(x, 47), False{}, he) : {List.reverse(&2, String, Tar.comps_go(SCon{Chr{x}, t}, cur, M.no_dots(accM), _)) == M.no_dots(M.sp(t, M.sp_cur(_, x, cur), M.sp_acc(_, cur, accM))) : List<&2, String>}
      ih(SCon{Chr{x}, cur}, accM)

def CG(s: String, +cur: String, +accM: List<&2, String>) -> {List.reverse(&2, String, Tar.comps_go(s, cur, M.no_dots(accM), Ustar.head_is(s, 47))) == M.no_dots(M.sp(s, cur, accM)) : List<&2, String>}:
  match s:
    case SNil{}:
      +P = M.push(cur, accM)
      %Equal.sym(List<&2, String>, Tar.cpush(cur, M.no_dots(accM)), M.no_dots(P), CPUSH(cur, accM)) : {List.reverse(&2, String, _) == M.no_dots(List.reverse(&2, String, P)) : List<&2, String>}
      Equal.sym(List<&2, String>, M.no_dots(List.reverse.go(&2, String, P, [])), List.reverse.go(&2, String, M.no_dots(P), []), ND_REV(P, []))
    case SCon{Chr{+x}, +t}:
      CG.s(U32.is_eq(x, 47), x, t, cur, accM, {==}, +c2 => +a2 => CG(t, c2, a2))

def COMPS_EQ(+s: String) -> {Tar.comps(s) == M.no_dots(M.comps(s)) : List<&2, String>}:
  CG(s, "", [])

def fsome(m: Maybe<&2, List<&2, String>>) -> List<&2, String>:
  match m:
    case Some{x}:
      x
    case None{}:
      []

def CLEAN_GO(ok: Bool, +L: List<&2, String>, +cs: List<&2, String>, +h: {M.clean_go(ok, L) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {L == cs : List<&2, String>}:
  match ok:
    case True{}:
      Equal.cong(Maybe<&2, List<&2, String>>, List<&2, String>, m => fsome(m), Some{L}, Some{cs}, h)
    case False{}:
      Arr.C1.Bool.clash.ft({L == cs : List<&2, String>}, Equal.cong(Maybe<&2, List<&2, String>>, Bool, m => Maybe.is_some(&2, List<&2, String>, m), None{}, Some{cs}, h))

# a name fs_apply cleans to cs is split by tar x into cs
def CLEAN_CS(+p: String, +cs: List<&2, String>, +h: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {Tar.comps(p) == cs : List<&2, String>}:
  +L = M.no_dots(M.comps(p))
  Equal.trans(List<&2, String>, Tar.comps(p), L, cs, COMPS_EQ(p), CLEAN_GO(M.cs_ok(L), L, cs, h))
