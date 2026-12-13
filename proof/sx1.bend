# tar_safe_any on the real machine (core.bend's step), layer 1: the
# handles the machine needs are a subsequence of the trace's (sub). The
# trace's handle list (T.tstate) may hold more than the machine tracks: a
# data descriptor left open when tar x stops in a member's data (a write
# error, the archive cut, damaged gzip) and then runs its deferred pass.
# sub survives everything the machine does to the trace's handles: a push
# on both, a close of the machine's newest handle (T.hrm drops the newest
# handle of that number, which may be an untracked one: then the tracked
# one is left as untracked), forgetting a tracked handle; a tracked
# directory (written) handle is a directory (written) handle of the trace.
import Base
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ./fst4.bend as G
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

def beq(a: Bool, b: Bool) -> Bool:
  match a, b:
    case True{}, True{}:
      True{}
    case True{}, False{}:
      False{}
    case False{}, True{}:
      False{}
    case False{}, False{}:
      True{}

# a trace handle h is the tracked handle r
def hm(h: T.Hd, r: T.Hd) -> Bool:
  match h, r:
    case T.Hd{f, d, w}, T.Hd{x, e, v}:
      Bool.and(Nat.is_eq(f, x), Bool.and(beq(d, e), beq(w, v)))

# R (tracked, newest first) is a subsequence of H (the trace's)
def sub(H: List<&2, T.Hd>, R: List<&2, T.Hd>) -> Bool:
  match H, R:
    case Nil{}, Nil{}:
      True{}
    case Nil{}, Con{r, rs}:
      False{}
    case Con{h, +t}, Nil{}:
      True{}
    case Con{h, +t}, Con{+r, +rs}:
      Bool.or(Bool.and(hm(h, r), sub(t, rs)), sub(t, Con{r, rs}))

# Bool
# ----

def OR_L(a: Bool, -b: Bool, +h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.or(False{}, b) == True{} : Bool}, h)

def OR_R(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def ORE(a: Bool, +b: Bool, -P: Type, +h: {Bool.or(a, b) == True{} : Bool}, l: @ha: {a == True{} : Bool} -> P, r: @hb: {b == True{} : Bool} -> P) -> P:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def BEQ(b: Bool) -> {beq(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def BEQT(b: Bool, +h: {beq(b, True{}) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def HM(h: T.Hd) -> {hm(h, h) == True{} : Bool}:
  match h:
    case T.Hd{+f, +d, +w}:
      G.AND(Nat.is_eq(f, f), Bool.and(beq(d, d), beq(w, w)), Pk.eq.refl(f), G.AND(beq(d, d), beq(w, w), BEQ(d), BEQ(w)))

# sub
# ---

def SUB_CONS(+h: T.Hd, +H: List<&2, T.Hd>, +R: List<&2, T.Hd>, +s: {sub(H, R) == True{} : Bool}) -> {sub(h <> H, h <> R) == True{} : Bool}:
  OR_L(Bool.and(hm(h, h), sub(H, R)), sub(H, h <> R), G.AND(hm(h, h), sub(H, R), HM(h), s))

def SUB_REFL(L: List<&2, T.Hd>) -> {sub(L, L) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      SUB_CONS(h, t, t, SUB_REFL(t))

def SUB_WEAK(+h: T.Hd, +H: List<&2, T.Hd>, R: List<&2, T.Hd>, +s: {sub(H, R) == True{} : Bool}) -> {sub(h <> H, R) == True{} : Bool}:
  match R:
    case Nil{}:
      {==}
    case Con{+r, +rs}:
      OR_R(Bool.and(hm(h, r), sub(H, rs)), sub(H, r <> rs), s)

def SUB_TAIL(H: List<&2, T.Hd>, +r: T.Hd, +R: List<&2, T.Hd>, +s: {sub(H, r <> R) == True{} : Bool}) -> {sub(H, R) == True{} : Bool}:
  match H:
    case Nil{}:
      Arr.C1.Bool.clash.ft({sub(Nil{}, R) == True{} : Bool}, s)
    case Con{+h, +t}:
      ORE(Bool.and(hm(h, r), sub(t, R)), sub(t, r <> R), {sub(h <> t, R) == True{} : Bool}, s,
        a => SUB_WEAK(h, t, R, F1.andr(hm(h, r), sub(t, R), a)),
        b => SUB_WEAK(h, t, R, SUB_TAIL(t, r, R, b)))

def SUB_APP(A: List<&2, T.Hd>, +R: List<&2, T.Hd>, +H: List<&2, T.Hd>, +s: {sub(H, List.append(&2, T.Hd, A, R)) == True{} : Bool}) -> {sub(H, R) == True{} : Bool}:
  match A:
    case Nil{}:
      s
    case Con{+a, +t}:
      SUB_APP(t, R, H, SUB_TAIL(H, a, List.append(&2, T.Hd, t, R), s))

def HRM_F(+f: Nat, +d: Bool, +w: Bool, +t: List<&2, T.Hd>, +x: Nat, +e: Bool, +v: Bool, +R: List<&2, T.Hd>, +hb: {Nat.is_eq(f, x) == False{} : Bool},
    +a: {Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, e, v}), sub(t, R)) == True{} : Bool}) -> {sub(T.Hd{f, d, w} <> T.hrm(t, x), R) == True{} : Bool}:
  +m = F1.andl(Bool.and(Nat.is_eq(f, x), Bool.and(beq(d, e), beq(w, v))), sub(t, R), a)
  +k = F1.andl(Nat.is_eq(f, x), Bool.and(beq(d, e), beq(w, v)), m)
  Arr.C1.Bool.clash.ft({sub(T.Hd{f, d, w} <> T.hrm(t, x), R) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_eq(f, x), True{}, Equal.sym(Bool, Nat.is_eq(f, x), False{}, hb), k))

def DIR_A(+f: Nat, +d: Bool, +w: Bool, +t: List<&2, T.Hd>, +x: Nat, +R: List<&2, T.Hd>,
    +a: {Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, True{}, False{}}), sub(t, R)) == True{} : Bool}) -> {T.hdir(T.Hd{f, d, w} <> t, x) == True{} : Bool}:
  +m = F1.andl(Bool.and(Nat.is_eq(f, x), Bool.and(beq(d, True{}), beq(w, False{}))), sub(t, R), a)
  +k = F1.andl(Nat.is_eq(f, x), Bool.and(beq(d, True{}), beq(w, False{})), m)
  +dd = BEQT(d, F1.andl(beq(d, True{}), beq(w, False{}), F1.andr(Nat.is_eq(f, x), Bool.and(beq(d, True{}), beq(w, False{})), m)))
  OR_L(Bool.and(Nat.is_eq(f, x), d), T.hdir(t, x), G.AND(Nat.is_eq(f, x), d, k, dd))

def WR_A(+f: Nat, +d: Bool, +w: Bool, +t: List<&2, T.Hd>, +x: Nat, +R: List<&2, T.Hd>,
    +a: {Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, False{}, True{}}), sub(t, R)) == True{} : Bool}) -> {T.hwr(T.Hd{f, d, w} <> t, x) == True{} : Bool}:
  +m = F1.andl(Bool.and(Nat.is_eq(f, x), Bool.and(beq(d, False{}), beq(w, True{}))), sub(t, R), a)
  +k = F1.andl(Nat.is_eq(f, x), Bool.and(beq(d, False{}), beq(w, True{})), m)
  +ww = BEQT(w, F1.andr(beq(d, False{}), beq(w, True{}), F1.andr(Nat.is_eq(f, x), Bool.and(beq(d, False{}), beq(w, True{})), m)))
  OR_L(Bool.and(Nat.is_eq(f, x), w), T.hwr(t, x), G.AND(Nat.is_eq(f, x), w, k, ww))

# closing the newest tracked handle
def SUB_HRM.c(b: Bool, +f: Nat, +d: Bool, +w: Bool, +t: List<&2, T.Hd>, +x: Nat, +e: Bool, +v: Bool, +R: List<&2, T.Hd>,
    +hb: {Nat.is_eq(f, x) == b : Bool},
    +s: {sub(T.Hd{f, d, w} <> t, T.Hd{x, e, v} <> R) == True{} : Bool},
    ih: @+h2: {sub(t, T.Hd{x, e, v} <> R) == True{} : Bool} -> {sub(T.hrm(t, x), R) == True{} : Bool})
    -> {sub(Bool.pick(List<&2, T.Hd>, b, t, T.Hd{f, d, w} <> T.hrm(t, x)), R) == True{} : Bool}:
  match b:
    case True{}:
      ORE(Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, e, v}), sub(t, R)), sub(t, T.Hd{x, e, v} <> R), {sub(t, R) == True{} : Bool}, s,
        a => F1.andr(hm(T.Hd{f, d, w}, T.Hd{x, e, v}), sub(t, R), a),
        c => SUB_TAIL(t, T.Hd{x, e, v}, R, c))
    case False{}:
      ORE(Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, e, v}), sub(t, R)), sub(t, T.Hd{x, e, v} <> R), {sub(T.Hd{f, d, w} <> T.hrm(t, x), R) == True{} : Bool}, s,
        a => HRM_F(f, d, w, t, x, e, v, R, hb, a),
        c => SUB_WEAK(T.Hd{f, d, w}, T.hrm(t, x), R, ih(c)))

def SUB_HRM(H: List<&2, T.Hd>, +x: Nat, +e: Bool, +v: Bool, +R: List<&2, T.Hd>, +s: {sub(H, T.Hd{x, e, v} <> R) == True{} : Bool}) -> {sub(T.hrm(H, x), R) == True{} : Bool}:
  match H:
    case Nil{}:
      Arr.C1.Bool.clash.ft({sub(Nil{}, R) == True{} : Bool}, s)
    case Con{T.Hd{+f, +d, +w}, +t}:
      SUB_HRM.c(Nat.is_eq(f, x), f, d, w, t, x, e, v, R, {==}, s, c => SUB_HRM(t, x, e, v, R, c))

# a tracked directory handle is one of the trace's
def SUB_DIR(H: List<&2, T.Hd>, +x: Nat, +R: List<&2, T.Hd>, +s: {sub(H, T.Hd{x, True{}, False{}} <> R) == True{} : Bool}) -> {T.hdir(H, x) == True{} : Bool}:
  match H:
    case Nil{}:
      Arr.C1.Bool.clash.ft({T.hdir(Nil{}, x) == True{} : Bool}, s)
    case Con{T.Hd{+f, +d, +w}, +t}:
      ORE(Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, True{}, False{}}), sub(t, R)), sub(t, T.Hd{x, True{}, False{}} <> R), {T.hdir(T.Hd{f, d, w} <> t, x) == True{} : Bool}, s,
        a => DIR_A(f, d, w, t, x, R, a),
        c => OR_R(Bool.and(Nat.is_eq(f, x), d), T.hdir(t, x), SUB_DIR(t, x, R, c)))

# a tracked written handle is one of the trace's
def SUB_WR(H: List<&2, T.Hd>, +x: Nat, +R: List<&2, T.Hd>, +s: {sub(H, T.Hd{x, False{}, True{}} <> R) == True{} : Bool}) -> {T.hwr(H, x) == True{} : Bool}:
  match H:
    case Nil{}:
      Arr.C1.Bool.clash.ft({T.hwr(Nil{}, x) == True{} : Bool}, s)
    case Con{T.Hd{+f, +d, +w}, +t}:
      ORE(Bool.and(hm(T.Hd{f, d, w}, T.Hd{x, False{}, True{}}), sub(t, R)), sub(t, T.Hd{x, False{}, True{}} <> R), {T.hwr(T.Hd{f, d, w} <> t, x) == True{} : Bool}, s,
        a => WR_A(f, d, w, t, x, R, a),
        c => OR_R(Bool.and(Nat.is_eq(f, x), w), T.hwr(t, x), SUB_WR(t, x, R, c)))
