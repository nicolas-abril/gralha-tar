# bridge-real, layer 38: the member data loop's invariant, one window at
# a time, oracle-free (shared by RD_X and tar t). At a look at WData{fd,
# m, left, t, pad} over the window toArr(T) of n bytes, with B the
# source's bytes past the window (stdin: the input from base + n):
#   rw(T, t, n) ++ B == R ++ rest,   |R| == left,
# R the member's data still to write, rest = padding ++ later members.
#   S_TAKE:  a take K <= n - t, K <= |R|: R == chunk ++ drop(R, K) and
#            the window from t + K still ends in drop(R, K) ++ rest.
#   S_ALL:   K == |R|: the chunk is R, the window from t + K ends in rest.
#   S_PART:  K == n - t (t < n): B == drop(R, K) ++ rest (the refill's
#            start: nothing left in the window).
#   S_EMPTY: t >= n: B == R ++ rest.
#   S_EOF:   B == []: |R| <= n - t (a window at the input's end holds
#            all of R, so the walk never refills there).
import Base
import ./sk1.bend as SK1
import ./rl3.bend as RL3
import ./rl33.bend as RL33
import ./rl35.bend as RL35
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ../core.bend as Tar
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

# Lists
# -----

def tl(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def hd(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{h, t}:
      h

# a ++ X == R ++ rest with |a| <= |R|: a is R's prefix (CUT1), X the rest
# of R and then rest (CUT2)
def CUT1(a: List<&2, U32>, -X: List<&2, U32>, R: List<&2, U32>, -rest: List<&2, U32>,
    +h: {List.append(&2, U32, a, X) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hl: {Nat.is_lt(List.length(&2, U32, R), List.length(&2, U32, a)) == False{} : Bool})
    -> {R == List.append(&2, U32, a, List.drop(&2, U32, R, List.length(&2, U32, a))) : List<&2, U32>}:
  match a R:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, R2}:
      {==}
    case Con{x, a2} Nil{}:
      Arr.C1.Bool.clash.tf({[] == List.append(&2, U32, x <> a2, List.drop(&2, U32, [], List.length(&2, U32, x <> a2))) : List<&2, U32>}, hl)
    case Con{+x, +a2} Con{+y, +R2}:
      +ht = Equal.cong(List<&2, U32>, List<&2, U32>, z => tl(z), x <> List.append(&2, U32, a2, X), y <> List.append(&2, U32, R2, rest), h)
      +hh = Equal.cong(List<&2, U32>, U32, z => hd(z), x <> List.append(&2, U32, a2, X), y <> List.append(&2, U32, R2, rest), h)
      +e1 = CUT1(a2, X, R2, rest, ht, hl)
      Equal.trans(List<&2, U32>, y <> R2, x <> R2, x <> List.append(&2, U32, a2, List.drop(&2, U32, R2, List.length(&2, U32, a2))),
        Equal.cong(U32, List<&2, U32>, z => z <> R2, y, x, Equal.sym(U32, x, y, hh)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => x <> z, R2, List.append(&2, U32, a2, List.drop(&2, U32, R2, List.length(&2, U32, a2))), e1))

def CUT2(a: List<&2, U32>, -X: List<&2, U32>, R: List<&2, U32>, -rest: List<&2, U32>,
    +h: {List.append(&2, U32, a, X) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hl: {Nat.is_lt(List.length(&2, U32, R), List.length(&2, U32, a)) == False{} : Bool})
    -> {X == List.append(&2, U32, List.drop(&2, U32, R, List.length(&2, U32, a)), rest) : List<&2, U32>}:
  match a R:
    case Nil{} Nil{}:
      h
    case Nil{} Con{y, R2}:
      h
    case Con{x, a2} Nil{}:
      Arr.C1.Bool.clash.tf({X == List.append(&2, U32, List.drop(&2, U32, [], List.length(&2, U32, x <> a2)), rest) : List<&2, U32>}, hl)
    case Con{+x, +a2} Con{+y, +R2}:
      +ht = Equal.cong(List<&2, U32>, List<&2, U32>, z => tl(z), x <> List.append(&2, U32, a2, X), y <> List.append(&2, U32, R2, rest), h)
      CUT2(a2, X, R2, rest, ht, hl)

# R dropped by its own length is empty
def DROPALL(R: List<&2, U32>) -> {List.drop(&2, U32, R, List.length(&2, U32, R)) == [] : List<&2, U32>}:
  match R:
    case Nil{}:
      {==}
    case Con{h, t}:
      DROPALL(t)

def LEN_APP(a: List<&2, U32>, +b: List<&2, U32>) -> {List.length(&2, U32, List.append(&2, U32, a, b)) == Nat.add(List.length(&2, U32, a), List.length(&2, U32, b)) : Nat}:
  match a:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, t, b)), Nat.add(List.length(&2, U32, t), List.length(&2, U32, b)), LEN_APP(t, b))

# a + b < a is false
def GE_ADD(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(a, b), a) == False{} : Bool}:
  match a:
    case 0n:
      Arr.V.Lt.no0(b)
    case 1n+p:
      GE_ADD(p, b)

# Window bytes
# ------------

def LAL(+T: Arr.D.BT, k: Nat, +P: Nat) -> {List.length(&2, U32, SK1.LA(T, k, P)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, SK1.LA(T, p, 1n+P)), p, LAL(T, p, 1n+P))

# a take of K bytes from the window: a prefix of R (TK1), and the window
# from t + K still ends in drop(R, K) ++ rest (TK2)
def TK1(+T: Arr.D.BT, +t: U32, +n: U32, +K: U32, +B: List<&2, U32>, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), B) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hk: {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(K)) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(K)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hR: {Nat.is_lt(List.length(&2, U32, R), U32.to_nat(K)) == False{} : Bool})
    -> {R == List.append(&2, U32, RL33.wb(T, t, K), List.drop(&2, U32, R, U32.to_nat(K))) : List<&2, U32>}:
  +C = RL33.wb(T, t, K)
  +W = RL37.rw(T, (t + K : U32), n)
  +KN = U32.to_nat(K)
  +el = LAL(T, KN, U32.to_nat(t))
  +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, B), RL37.rw(T, t, n), List.append(&2, U32, C, W), RL37.RW_TAKE(T, t, n, K, hk, hb))
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, C, List.append(&2, U32, W, B)), List.append(&2, U32, List.append(&2, U32, C, W), B), List.append(&2, U32, R, rest),
    Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, C, W), B), List.append(&2, U32, C, List.append(&2, U32, W, B)), RL3.AA(C, W, B)),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, C, W), B), List.append(&2, U32, RL37.rw(T, t, n), B), List.append(&2, U32, R, rest),
      Equal.sym(List<&2, U32>, List.append(&2, U32, RL37.rw(T, t, n), B), List.append(&2, U32, List.append(&2, U32, C, W), B), e1), h))
  +hl = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, R), List.length(&2, U32, C)), Nat.is_lt(List.length(&2, U32, R), KN), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(List.length(&2, U32, R), z), List.length(&2, U32, C), KN, el), hR)
  +ed = Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, R, z), List.length(&2, U32, C), KN, el)
  Equal.trans(List<&2, U32>, R, List.append(&2, U32, C, List.drop(&2, U32, R, List.length(&2, U32, C))), List.append(&2, U32, C, List.drop(&2, U32, R, KN)), CUT1(C, List.append(&2, U32, W, B), R, rest, e2, hl),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, C, z), List.drop(&2, U32, R, List.length(&2, U32, C)), List.drop(&2, U32, R, KN), ed))

def TK2(+T: Arr.D.BT, +t: U32, +n: U32, +K: U32, +B: List<&2, U32>, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), B) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hk: {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(K)) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(K)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hR: {Nat.is_lt(List.length(&2, U32, R), U32.to_nat(K)) == False{} : Bool})
    -> {List.append(&2, U32, RL37.rw(T, (t + K : U32), n), B) == List.append(&2, U32, List.drop(&2, U32, R, U32.to_nat(K)), rest) : List<&2, U32>}:
  +C = RL33.wb(T, t, K)
  +W = RL37.rw(T, (t + K : U32), n)
  +KN = U32.to_nat(K)
  +el = LAL(T, KN, U32.to_nat(t))
  +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, B), RL37.rw(T, t, n), List.append(&2, U32, C, W), RL37.RW_TAKE(T, t, n, K, hk, hb))
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, C, List.append(&2, U32, W, B)), List.append(&2, U32, List.append(&2, U32, C, W), B), List.append(&2, U32, R, rest),
    Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, C, W), B), List.append(&2, U32, C, List.append(&2, U32, W, B)), RL3.AA(C, W, B)),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, C, W), B), List.append(&2, U32, RL37.rw(T, t, n), B), List.append(&2, U32, R, rest),
      Equal.sym(List<&2, U32>, List.append(&2, U32, RL37.rw(T, t, n), B), List.append(&2, U32, List.append(&2, U32, C, W), B), e1), h))
  +hl = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, R), List.length(&2, U32, C)), Nat.is_lt(List.length(&2, U32, R), KN), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(List.length(&2, U32, R), z), List.length(&2, U32, C), KN, el), hR)
  +ed = Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, R, z), List.length(&2, U32, C), KN, el)
  Equal.trans(List<&2, U32>, List.append(&2, U32, W, B), List.append(&2, U32, List.drop(&2, U32, R, List.length(&2, U32, C)), rest), List.append(&2, U32, List.drop(&2, U32, R, KN), rest), CUT2(C, List.append(&2, U32, W, B), R, rest, e2, hl),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, rest), List.drop(&2, U32, R, List.length(&2, U32, C)), List.drop(&2, U32, R, KN), ed))

def S_TAKE(+T: Arr.D.BT, +t: U32, +n: U32, +K: U32, +B: List<&2, U32>, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), B) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hk: {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(K)) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(K)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hR: {Nat.is_lt(List.length(&2, U32, R), U32.to_nat(K)) == False{} : Bool})
    -> Sigma<&1, &1, {R == List.append(&2, U32, RL33.wb(T, t, K), List.drop(&2, U32, R, U32.to_nat(K))) : List<&2, U32>},
         e => {List.append(&2, U32, RL37.rw(T, (t + K : U32), n), B) == List.append(&2, U32, List.drop(&2, U32, R, U32.to_nat(K)), rest) : List<&2, U32>}>:
  (TK1(T, t, n, K, B, R, rest, h, hk, hb, hR), TK2(T, t, n, K, B, R, rest, h, hk, hb, hR))

# the take is all of R: the chunk is R, the window from t + K ends in rest
def S_ALL(+T: Arr.D.BT, +t: U32, +n: U32, +K: U32, +B: List<&2, U32>, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), B) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hk: {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(K)) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(K)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hR: {List.length(&2, U32, R) == U32.to_nat(K) : Nat})
    -> Sigma<&1, &1, {RL33.wb(T, t, K) == R : List<&2, U32>}, e => {List.append(&2, U32, RL37.rw(T, (t + K : U32), n), B) == List.append(&2, U32, [], rest) : List<&2, U32>}>:
  +KN = U32.to_nat(K)
  +hR2 = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, R), KN), Nat.is_lt(KN, KN), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, KN), List.length(&2, U32, R), KN, hR), Pk.lt.irrefl(KN))
  +ed = Equal.trans(List<&2, U32>, List.drop(&2, U32, R, KN), List.drop(&2, U32, R, List.length(&2, U32, R)), [],
    Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, R, z), KN, List.length(&2, U32, R), Equal.sym(Nat, List.length(&2, U32, R), KN, hR)), DROPALL(R))
  +c1 = TK1(T, t, n, K, B, R, rest, h, hk, hb, hR2)
  +c2 = TK2(T, t, n, K, B, R, rest, h, hk, hb, hR2)
  +g1 = Equal.trans(List<&2, U32>, RL33.wb(T, t, K), List.append(&2, U32, RL33.wb(T, t, K), []), R,
    Equal.sym(List<&2, U32>, List.append(&2, U32, RL33.wb(T, t, K), []), RL33.wb(T, t, K), RL3.AN(RL33.wb(T, t, K))),
    Equal.sym(List<&2, U32>, R, List.append(&2, U32, RL33.wb(T, t, K), []),
      Equal.trans(List<&2, U32>, R, List.append(&2, U32, RL33.wb(T, t, K), List.drop(&2, U32, R, KN)), List.append(&2, U32, RL33.wb(T, t, K), []), c1,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, RL33.wb(T, t, K), z), List.drop(&2, U32, R, KN), [], ed))))
  +g2 = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T, (t + K : U32), n), B), List.append(&2, U32, List.drop(&2, U32, R, KN), rest), rest, c2,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, rest), List.drop(&2, U32, R, KN), [], ed))
  (g1, g2)

def LTU(+t: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(t), U32.to_nat(n)) == U32.is_lt(t, n) : Bool}:
  Equal.sym(Bool, U32.is_lt(t, n), Nat.is_lt(U32.to_nat(t), U32.to_nat(n)), Arr.AR.u32.lt(t, n))

# K == n - t is the room (t < n)
def RN(+t: U32, +n: U32, +K: U32, +hlt: {U32.is_lt(t, n) == True{} : Bool}, +hK: {U32.to_nat(K) == Nat.sub(U32.to_nat(n), U32.to_nat(t)) : Nat})
    -> {U32.to_nat(K) == U32.to_nat(Tar.room_at(t, n)) : Nat}:
  +hge = Arr.V.Lt.asym(U32.to_nat(t), U32.to_nat(n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat(n)), U32.is_lt(t, n), True{}, LTU(t, n), hlt))
  Equal.trans(Nat, U32.to_nat(K), Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(Tar.room_at(t, n)), hK,
    Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat((n - t : U32)), U32.to_nat(Tar.room_at(t, n)),
      Equal.sym(Nat, U32.to_nat((n - t : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Arr.BP.U.sub(n, t, hge)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), (n - t : U32), Tar.room_at(t, n), Equal.sym(U32, Tar.room_at(t, n), (n - t : U32), RL36.ROOM_T(t, n, hlt)))))

# n - (t + K) == 0 when K == n - t
def END0(+t: U32, +n: U32, +K: U32, +hlt: {U32.is_lt(t, n) == True{} : Bool}, +hK: {U32.to_nat(K) == Nat.sub(U32.to_nat(n), U32.to_nat(t)) : Nat},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(K)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Nat.sub(U32.to_nat(n), U32.to_nat((t + K : U32))) == 0n : Nat}:
  +TN = U32.to_nat(t)
  +NN = U32.to_nat(n)
  +e = Equal.trans(Bool, Nat.is_lt(TN, NN), U32.is_lt(t, n), True{}, LTU(t, n), hlt)
  +es = Equal.trans(Nat, U32.to_nat((t + K : U32)), Nat.add(TN, U32.to_nat(K)), NN, Arr.BP.U.add(t, K, hb),
    Equal.trans(Nat, Nat.add(TN, U32.to_nat(K)), Nat.add(TN, Nat.sub(NN, TN)), NN, Equal.cong(Nat, Nat, z => Nat.add(TN, z), U32.to_nat(K), Nat.sub(NN, TN), hK),
      RL36.ADDSUB(TN, NN, Arr.V.Lt.asym(TN, NN, e))))
  Equal.trans(Nat, Nat.sub(NN, U32.to_nat((t + K : U32))), Nat.sub(NN, NN), 0n, Equal.cong(Nat, Nat, z => Nat.sub(NN, z), U32.to_nat((t + K : U32)), NN, es), RL35.SS(NN))

# the take fills the window (t + K == n): B starts with what is left of R
def S_PART(+T: Arr.D.BT, +t: U32, +n: U32, +K: U32, +B: List<&2, U32>, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), B) == List.append(&2, U32, R, rest) : List<&2, U32>},
    +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hK: {U32.to_nat(K) == Nat.sub(U32.to_nat(n), U32.to_nat(t)) : Nat},
    +hR: {Nat.is_lt(List.length(&2, U32, R), U32.to_nat(K)) == False{} : Bool})
    -> Sigma<&1, &1, {R == List.append(&2, U32, RL33.wb(T, t, K), List.drop(&2, U32, R, U32.to_nat(K))) : List<&2, U32>},
         e => {B == List.append(&2, U32, List.drop(&2, U32, R, U32.to_nat(K)), rest) : List<&2, U32>}>:
  +TN = U32.to_nat(t)
  +NN = U32.to_nat(n)
  +KN = U32.to_nat(K)
  +hk = Equal.trans(Bool, Nat.is_lt(Nat.sub(NN, TN), KN), Nat.is_lt(KN, KN), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, KN), Nat.sub(NN, TN), KN, Equal.sym(Nat, KN, Nat.sub(NN, TN), hK)), Pk.lt.irrefl(KN))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(TN, KN), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(TN, U32.to_nat(Tar.room_at(t, n))), Arr.C4.Nat.up(32n, 1n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(TN, z), Arr.C4.Nat.up(32n, 1n)), KN, U32.to_nat(Tar.room_at(t, n)), RN(t, n, K, hlt, hK)), RL36.RB(t, n))
  +ez = END0(t, n, K, hlt, hK, hb)
  +ew = Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, U32.to_nat((t + K : U32))), Nat.sub(NN, U32.to_nat((t + K : U32))), 0n, ez)
  +c1 = TK1(T, t, n, K, B, R, rest, h, hk, hb, hR)
  +c2 = TK2(T, t, n, K, B, R, rest, h, hk, hb, hR)
  +g2 = Equal.trans(List<&2, U32>, B, List.append(&2, U32, RL37.rw(T, (t + K : U32), n), B), List.append(&2, U32, List.drop(&2, U32, R, KN), rest),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, B), [], RL37.rw(T, (t + K : U32), n), Equal.sym(List<&2, U32>, RL37.rw(T, (t + K : U32), n), [], ew)), c2)
  (c1, g2)

# t >= n: n - t == 0
def SUB0(n: Nat, t: Nat, h: {Nat.is_lt(t, n) == False{} : Bool}) -> {Nat.sub(n, t) == 0n : Nat}:
  match n t:
    case 0n y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({Nat.sub(1n+x, 0n) == 0n : Nat}, h)
    case 1n+x 1n+y:
      SUB0(x, y, h)

# no room (t >= n): the window adds nothing
def S_EMPTY(+T: Arr.D.BT, +t: U32, +n: U32, +B: List<&2, U32>, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), B) == List.append(&2, U32, R, rest) : List<&2, U32>}, +hlt: {U32.is_lt(t, n) == False{} : Bool})
    -> {B == List.append(&2, U32, R, rest) : List<&2, U32>}:
  +e = Equal.trans(Bool, Nat.is_lt(U32.to_nat(t), U32.to_nat(n)), U32.is_lt(t, n), False{}, LTU(t, n), hlt)
  +ez = SUB0(U32.to_nat(n), U32.to_nat(t), e)
  +ew = Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, U32.to_nat(t)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), 0n, ez)
  Equal.trans(List<&2, U32>, B, List.append(&2, U32, RL37.rw(T, t, n), B), List.append(&2, U32, R, rest),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, B), [], RL37.rw(T, t, n), Equal.sym(List<&2, U32>, RL37.rw(T, t, n), [], ew)), h)

# at the input's end (B == []), R fits in the window: |R| <= n - t
def S_EOF(+T: Arr.D.BT, +t: U32, +n: U32, +R: List<&2, U32>, +rest: List<&2, U32>,
    +h: {List.append(&2, U32, RL37.rw(T, t, n), []) == List.append(&2, U32, R, rest) : List<&2, U32>})
    -> {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(t)), List.length(&2, U32, R)) == False{} : Bool}:
  +W = RL37.rw(T, t, n)
  +NT = Nat.sub(U32.to_nat(n), U32.to_nat(t))
  +el = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, R, rest)), List.length(&2, U32, List.append(&2, U32, W, [])), NT,
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, R, rest), List.append(&2, U32, W, []), Equal.sym(List<&2, U32>, List.append(&2, U32, W, []), List.append(&2, U32, R, rest), h)),
    Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, W, [])), List.length(&2, U32, W), NT,
      Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, W, []), W, RL3.AN(W)), LAL(T, NT, U32.to_nat(t))))
  +e2 = Equal.trans(Nat, Nat.add(List.length(&2, U32, R), List.length(&2, U32, rest)), List.length(&2, U32, List.append(&2, U32, R, rest)), NT,
    Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, R, rest)), Nat.add(List.length(&2, U32, R), List.length(&2, U32, rest)), LEN_APP(R, rest)), el)
  +L = List.length(&2, U32, R)
  +S = Nat.add(L, List.length(&2, U32, rest))
  +e3 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, L), S, NT, e2)
  Equal.trans(Bool, Nat.is_lt(NT, L), Nat.is_lt(S, L), False{}, Equal.sym(Bool, Nat.is_lt(S, L), Nat.is_lt(NT, L), e3), GE_ADD(L, List.length(&2, U32, rest)))
