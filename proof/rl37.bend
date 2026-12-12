# bridge-real, layer 37: the window's bytes, oracle-free (shared by RD_X
# and tar t). rw(T, t, n) = the window toArr(T)'s bytes from t up to n
# (sk1 LA). A write of take bytes at t (rl33 wb(T, t, take)) is rw's
# prefix, and the window from t + take is the rest:
#   LA_SPLIT: LA(T, a + b, P) == LA(T, a, P) ++ LA(T, b, a + P);
#   RW_TAKE:  take <= n - t, t + take < 2^32 ->
#             rw(T, t, n) == wb(T, t, take) ++ rw(T, t + take, n);
#   RW_END:   rw(T, n, n) == [] (a full window has no bytes left).
import Base
import ./sk1.bend as SK1
import ./rl33.bend as RL33
import ./rl35.bend as RL35
import ./rl36.bend as RL36
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

def rw(+T: Arr.D.BT, +t: U32, +n: U32) -> List<&2, U32>:
  SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t))

def LA_SPLIT(+T: Arr.D.BT, a: Nat, +b: Nat, +P: Nat)
    -> {SK1.LA(T, Nat.add(a, b), P) == List.append(&2, U32, SK1.LA(T, a, P), SK1.LA(T, b, Nat.add(a, P))) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      +e1 = LA_SPLIT(T, p, b, 1n+P)
      +e2 = Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, b, z), Nat.add(p, 1n+P), 1n+Nat.add(p, P), Arr.C4.Nat.add_succ(p, P))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{SK1.BN(T, P), z}, SK1.LA(T, Nat.add(p, b), 1n+P), List.append(&2, U32, SK1.LA(T, p, 1n+P), SK1.LA(T, b, 1n+Nat.add(p, P))),
        Equal.trans(List<&2, U32>, SK1.LA(T, Nat.add(p, b), 1n+P), List.append(&2, U32, SK1.LA(T, p, 1n+P), SK1.LA(T, b, Nat.add(p, 1n+P))), List.append(&2, U32, SK1.LA(T, p, 1n+P), SK1.LA(T, b, 1n+Nat.add(p, P))),
          e1, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, SK1.LA(T, p, 1n+P), z), SK1.LA(T, b, Nat.add(p, 1n+P)), SK1.LA(T, b, 1n+Nat.add(p, P)), e2)))

# (n - t) - k == n - (t + k)
def SUBSUB(n: Nat, t: Nat, +k: Nat) -> {Nat.sub(Nat.sub(n, t), k) == Nat.sub(n, Nat.add(t, k)) : Nat}:
  match n t:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      SUBSUB(x, y, k)

def RW_TAKE(+T: Arr.D.BT, +t: U32, +n: U32, +k: U32,
    +hk: {Nat.is_lt(Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(k)) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(k)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {rw(T, t, n) == List.append(&2, U32, RL33.wb(T, t, k), rw(T, (t + k : U32), n)) : List<&2, U32>}:
  +TN = U32.to_nat(t)
  +NN = U32.to_nat(n)
  +KN = U32.to_nat(k)
  +X = Nat.sub(Nat.sub(NN, TN), KN)
  +e0 = Equal.sym(Nat, Nat.add(KN, X), Nat.sub(NN, TN), RL36.ADDSUB(KN, Nat.sub(NN, TN), hk))
  +ea = Equal.trans(Nat, U32.to_nat((t + k : U32)), Nat.add(TN, KN), Nat.add(KN, TN), Arr.BP.U.add(t, k, hb), Arr.C4.Nat.add_comm(TN, KN))
  +ex = Equal.trans(Nat, X, Nat.sub(NN, Nat.add(TN, KN)), Nat.sub(NN, U32.to_nat((t + k : U32))), SUBSUB(NN, TN, KN),
    Equal.cong(Nat, Nat, z => Nat.sub(NN, z), Nat.add(TN, KN), U32.to_nat((t + k : U32)), Equal.sym(Nat, U32.to_nat((t + k : U32)), Nat.add(TN, KN), Arr.BP.U.add(t, k, hb))))
  +e1 = Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, TN), Nat.sub(NN, TN), Nat.add(KN, X), e0)
  +e2 = LA_SPLIT(T, KN, X, TN)
  +e3 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, X, z)), Nat.add(KN, TN), U32.to_nat((t + k : U32)), Equal.sym(Nat, U32.to_nat((t + k : U32)), Nat.add(KN, TN), ea))
  +e4 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, z, U32.to_nat((t + k : U32)))), X, Nat.sub(NN, U32.to_nat((t + k : U32))), ex)
  Equal.trans(List<&2, U32>, SK1.LA(T, Nat.sub(NN, TN), TN), SK1.LA(T, Nat.add(KN, X), TN), List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, Nat.sub(NN, U32.to_nat((t + k : U32))), U32.to_nat((t + k : U32)))), e1,
    Equal.trans(List<&2, U32>, SK1.LA(T, Nat.add(KN, X), TN), List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, X, Nat.add(KN, TN))), List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, Nat.sub(NN, U32.to_nat((t + k : U32))), U32.to_nat((t + k : U32)))), e2,
      Equal.trans(List<&2, U32>, List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, X, Nat.add(KN, TN))), List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, X, U32.to_nat((t + k : U32)))), List.append(&2, U32, SK1.LA(T, KN, TN), SK1.LA(T, Nat.sub(NN, U32.to_nat((t + k : U32))), U32.to_nat((t + k : U32)))), e3, e4)))

def RW_END(+T: Arr.D.BT, +n: U32) -> {rw(T, n, n) == [] : List<&2, U32>}:
  Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, U32.to_nat(n)), Nat.sub(U32.to_nat(n), U32.to_nat(n)), 0n, RL35.SS(U32.to_nat(n)))

