# The same packed reads at byte and bit offsets, and crossing array wrap.
import Base

# a count the compiler cannot read: no loop here is unrolled
def zero(r: Array<U32> & U32) -> U32:
  (a, x) = r
  x

def var(+k: U32) -> U32:
  (k + zero(Array.get(U32, [0 : U32*1n], 0)) : U32)

def peek_hi(r: Array<U32> & U32, +lo: U32, +s: U32) -> Array<U32> & U32:
  (a, hi) = r
  (a, (U32.shrn(lo, U32.to_nat(s)) .|. U32.shln(hi, U32.to_nat((32 - s : U32))) : U32))

def peek_lo(r: Array<U32> & U32, +q: U32, +s: U32) -> Array<U32> & U32:
  (a, lo) = r
  peek_hi(Array.get(U32, a, (q + 1 : U32)), lo, s)

# the 32 bits from bit bp of a
def peek(a: Array<U32>, +bp: U32) -> Array<U32> & U32:
  peek_lo(Array.get(U32, a, (bp >> 5n : U32)), (bp >> 5n : U32), (bp .&. 31 : U32))

def mix(+acc: U32, +x: U32) -> U32:
  ((acc * 31) .^. x : U32)

type Pz is Type:
  Pz{a: Array<U32>, bp: U32, acc: U32}

def peeks.got(r: Array<U32> & U32, +bp: U32, +acc: U32) -> Pz:
  (a, x) = r
  +v = x
  Pz{a, (bp + 3 : U32), mix(acc, v)}

# peeks from bits 0, 3, 6, ...
def peeks(n: Nat, st: Pz) -> Pz:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Pz{a, bp, acc}:
      +b = bp
      peeks(p, peeks.got(peek(a, b), b, acc))

def peeks.acc(st: Pz) -> U32:
  match st:
    case Pz{a, bp, acc}:
      acc

def ramp(n: Nat, +i: U32, a: Array<U32>) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      ramp(p, (i + 1 : U32), a[i] <- (3266489917 * (i + 3) : U32))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(U32.show(peeks.acc(peeks(U32.to_nat(var(300)), Pz{ramp(U32.to_nat(var(32)), 0, [0 : U32*32n]), var(0), 0}))))
    IO.print(U32.show(peeks.acc(peeks(U32.to_nat(var(350)), Pz{ramp(U32.to_nat(var(32)), 0, [0 : U32*32n]), var(0), 0}))))

#|3561747553
#|1658267289
