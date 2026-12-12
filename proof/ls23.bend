# tar t (run_list), part 23: facts for ls21's kinds 49 (hard link) and 53
# (directory).
#   LFDL / LFD0: ls4 lfd(todo, n, acc) has |todo| + |acc| elements (49's
#     walk units count |lfd(ini(comps link), .., [])| = |ini(comps link)|).
#   NSN: fsm nslnul gives sx3 nsl (no '/').
#   SPN / CMP1: fsm1 sp1 / comps1 with sx3 nsl for cbytes: a non-empty
#     name without '/' is one fsm component, M.comps(s) == [s].
#   LHE / LHA: a member's last component (lst(comps path), lnil and has_dd
#     false, mokm's) is non-empty and fsm's comps of it are not all dots
#     (ls12 DEFER0's he / ha), from sx3 LST/NAME (safe_c).
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./sx3.bend as SX3
import ./ls4.bend as L4
import ./ls12.bend as L12
import ../../bend2-libs/proof-kit/array.bend as Arr

# Hard links: lfd's length
# ------------------------

def LFDL(todo: List<&2, String>, +n: U32, +acc: List<&2, U32>)
    -> {List.length(&2, U32, L4.lfd(todo, n, acc)) == Nat.add(List.length(&2, String, todo), List.length(&2, U32, acc)) : Nat}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      Equal.trans(Nat, List.length(&2, U32, L4.lfd(t, (n + 1 : U32), Con{n, acc})), Nat.add(List.length(&2, String, t), 1n+List.length(&2, U32, acc)),
        1n+Nat.add(List.length(&2, String, t), List.length(&2, U32, acc)),
        LFDL(t, (n + 1 : U32), Con{n, acc}), Arr.C4.Nat.add_succ(List.length(&2, String, t), List.length(&2, U32, acc)))

def LFD0(+todo: List<&2, String>, +n: U32) -> {List.length(&2, U32, L4.lfd(todo, n, [])) == List.length(&2, String, todo) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, L4.lfd(todo, n, [])), Nat.add(List.length(&2, String, todo), 0n), List.length(&2, String, todo),
    LFDL(todo, n, []), Arr.C4.Nat.add_zero(List.length(&2, String, todo)))

# Directories: the last component
# -------------------------------

def NSC(a: Bool, b: Bool, +d: Bool, +h: {Bool.or(a, b) == False{} : Bool}, +hd: {d == True{} : Bool}) -> {Bool.and(Bool.not(b), d) == True{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.and(Bool.not(b), d) == True{} : Bool}, h)
    case False{}:
      match b:
        case True{}:
          Arr.C1.Bool.clash.tf({Bool.and(Bool.not(True{}), d) == True{} : Bool}, h)
        case False{}:
          hd

def NSN(s: String, +h: {M.nslnul(s) == True{} : Bool}) -> {SX3.nsl(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +h1 = F1.andl(Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))), M.nslnul(t), h)
      NSC(U32.is_eq(x, 0), U32.is_eq(x, 47), SX3.nsl(t), F1.nott(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47)), h1),
        NSN(t, F1.andr(Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))), M.nslnul(t), h)))

def SPN(s: String, +cur: String, +acc: List<&2, String>, +h: {SX3.nsl(s) == True{} : Bool}) -> {M.sp(s, cur, acc) == List.reverse(&2, String, M.push(M.srev(s, cur), acc)) : List<&2, String>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      F1.sp_go(x, t, cur, acc, F1.nott(U32.is_eq(x, 47), F1.andl(Bool.not(U32.is_eq(x, 47)), SX3.nsl(t), h)),
        SPN(t, SCon{Chr{x}, cur}, acc, F1.andr(Bool.not(U32.is_eq(x, 47)), SX3.nsl(t), h)))

def CMP1(s: String, +h: {SX3.nsl(s) == True{} : Bool}, +hn: {String.is_empty(s) == False{} : Bool}) -> {M.comps(s) == [s] : List<&2, String>}:
  match s:
    case SNil{}:
      Arr.C1.Bool.clash.tf({M.comps(SNil{}) == [SNil{}] : List<&2, String>}, hn)
    case SCon{+c, +t}:
      -L = List<&2, String>
      +S = {SCon{c, t} : String}
      +R = M.srev(t, SCon{c, ""})
      +e1 = SPN(S, "", [], h)
      +e2 = F1.push_ne(R, [], F1.srev_ne(t, c, ""))
      +e3 = Equal.trans(String, M.srev(R, ""), M.srev("", String.append(S, "")), S, F1.srev2(S, "", ""), F1.sapp0(S))
      Equal.trans(L, M.sp(S, "", []), List.reverse(&2, String, M.push(R, [])), [S], e1,
        Equal.trans(L, List.reverse(&2, String, M.push(R, [])), List.reverse(&2, String, [M.srev(R, "")]), [S],
          Equal.cong(L, L, z => List.reverse(&2, String, z), M.push(R, []), [M.srev(R, "")], e2),
          Equal.cong(String, L, z => [z], M.srev(R, ""), S, e3)))

# safe_c's parts
def SCA(+c: String, +h: {M.safe_c(c) == True{} : Bool}) -> {Bool.and(Bool.not(String.is_empty(c)), M.nslnul(c)) == True{} : Bool}:
  F1.andl(Bool.and(Bool.not(String.is_empty(c)), M.nslnul(c)), Bool.not(Bool.or(M.is_dot(c), M.is_dotdot(c))), h)

def SCE(+c: String, +h: {M.safe_c(c) == True{} : Bool}) -> {String.is_empty(c) == False{} : Bool}:
  F1.nott(String.is_empty(c), F1.andl(Bool.not(String.is_empty(c)), M.nslnul(c), SCA(c, h)))

def SCN(+c: String, +h: {M.safe_c(c) == True{} : Bool}) -> {SX3.nsl(c) == True{} : Bool}:
  NSN(c, F1.andr(Bool.not(String.is_empty(c)), M.nslnul(c), SCA(c, h)))

def SCD(+c: String, +h: {M.safe_c(c) == True{} : Bool}) -> {Bool.or(M.is_dot(c), M.is_dotdot(c)) == False{} : Bool}:
  F1.nott(Bool.or(M.is_dot(c), M.is_dotdot(c)), F1.andr(Bool.and(Bool.not(String.is_empty(c)), M.nslnul(c)), Bool.not(Bool.or(M.is_dot(c), M.is_dotdot(c))), h))

def LSAFE(+path: String, +hn: {Tar.lnil(Tar.comps(path)) == False{} : Bool}, +hd: {Tar.has_dd(Tar.comps(path)) == False{} : Bool})
    -> {M.safe_c(Tar.lst(Tar.comps(path))) == True{} : Bool}:
  SX3.LST(Tar.comps(path), SX3.NAME(path, hn, hd))

# DEFER0's he
def LHE(+path: String, +hn: {Tar.lnil(Tar.comps(path)) == False{} : Bool}, +hd: {Tar.has_dd(Tar.comps(path)) == False{} : Bool})
    -> {String.is_empty(Tar.lst(Tar.comps(path))) == False{} : Bool}:
  SCE(Tar.lst(Tar.comps(path)), LSAFE(path, hn, hd))

# DEFER0's ha
def LHA(+path: String, +hn: {Tar.lnil(Tar.comps(path)) == False{} : Bool}, +hd: {Tar.has_dd(Tar.comps(path)) == False{} : Bool})
    -> {L12.alld(M.comps(Tar.lst(Tar.comps(path)))) == False{} : Bool}:
  +c = Tar.lst(Tar.comps(path))
  +hs = LSAFE(path, hn, hd)
  Equal.trans(Bool, L12.alld(M.comps(c)), L12.alld([c]), False{},
    Equal.cong(List<&2, String>, Bool, l => L12.alld(l), M.comps(c), [c], CMP1(c, SCN(c, hs), SCE(c, hs))),
    Equal.cong(Bool, Bool, b => Bool.and(b, True{}), Bool.or(M.is_dot(c), M.is_dotdot(c)), False{}, SCD(c, hs)))
