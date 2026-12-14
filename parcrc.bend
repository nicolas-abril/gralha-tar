# Compress the payload and checksum it on the same worker. The prefix
# dictionary is only for matching and must never enter the gzip checksum.
import Base
import ../bend2-libs/crc32/crc32.bend as Crc32
import ../bend2-libs/deflate/deflate.bend as D

# The default configuration is the one covered by PROOF.bend.
def enabled() -> Bool:
  False{}

# Multiplication modulo the reflected IEEE polynomial. The high bit is 1.
def mul_go(n: Nat, +a: U32, +p: U32, +b: U32) -> U32:
  match n:
    case 0n:
      p
    case 1n+k:
      mul_go(k, (a << 1n : U32), (p .^. (b .&. (0 - (a >> 31n))) : U32), Crc32.bit(b))

def mul(+a: U32, +b: U32) -> U32:
  mul_go(32n, a, 0, b)

# Advance a finished CRC by len bytes before xoring the right-hand CRC.
def shift_go(n: Nat, +len: U32, +p: U32, +q: U32) -> U32:
  match n:
    case 0n:
      p
    case 1n+k:
      shift_go(k, (len >> 1n : U32), D.pick(U32.is_eq((len .&. 1 : U32), 1), mul(q, p), p), mul(q, q))

# x^(8 * 253952) for every full chunk. Only the final chunk can be short.
def factor(+size: U32, full: Bool) -> U32:
  match full:
    case True{}:
      858491035
    case False{}:
      shift_go(32n, size, 2147483648, 8388608)

# For any incoming CRC x, the outgoing CRC is mul(shift, x) xor crc.
# Composing two such functions also gives the factor for their parent.
type Batch is Type:
  Batch{parts: D.Parts, crc: U32, shift: U32}

def checked(r: Array<U32> & U32, +start: U32, +n: U32, +d: U32, last: Bool, +cf: D.Cf) -> Batch:
  (w, c) = r
  +size = (n - start : U32)
  Batch{D.OLeaf{D.ck_run_at(w, start, n, d, last, cf)}, c, factor(size, U32.is_eq(size, 253952))}

def leaf(ck: D.Ck, +cf: D.Cf) -> Batch:
  match ck:
    case D.Ck{a, +start, +n, d, last}:
      +size = (n - start : U32)
      checked(Crc32.fast(a, start, size, 0), start, n, d, last, cf)

def join(l: Batch, r: Batch) -> Batch:
  match l, r:
    case Batch{a, +x, +m}, Batch{b, +y, +n}:
      Batch{D.ONode{a, b}, (mul(n, x) .^. y : U32), mul(m, n)}

def tree(t: D.Cq, +cf: D.Cf) -> Batch:
  match t:
    case D.CLeaf{ck}:
      leaf(ck, cf)
    case D.CPair{l, r}:
      a b = leaf(l, cf) leaf(r, cf)
      join(a, b)
    case D.CNode{l, r}:
      a b = tree(l, cf) tree(r, cf)
      join(a, b)
