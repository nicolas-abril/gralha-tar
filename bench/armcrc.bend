# Optional native CRC for the parallel DEFLATE leaves.
import Base
import ../bend2-libs/crc32/crc32.bend as Crc32

# Advance the reflected IEEE register by n bits.
def advance(n: Nat, +r: U32) -> U32:
  match n:
    case 0n:
      r
    case 1n+p:
      advance(p, ((r >> 1n) .^. ((0 - (r .&. 1)) .&. 3988292384) : U32))

def hw_hi(r: Array<U32> & U32, +c: U32, +lo: U32) -> Crc32.St:
  (a, hi) = r
  Crc32.St{a, advance(32n, U32.xor(advance(32n, U32.xor(c, lo)), hi))}

def hw_lo(r: Array<U32> & U32, +c: U32, +j: U32) -> Crc32.St:
  (a, lo) = r
  hw_hi(Array.get(U32, a, (j + 1 : U32)), c, lo)

def hw_loop(n: Nat, st: Crc32.St, +j: U32) -> Crc32.St:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Crc32.St{a, c}:
      hw_loop(p, hw_lo(Array.get(U32, a, j), c, j), (j + 2 : U32))

# Deflate chunk starts are word aligned. Keep the byte tail in Bend.
def hw_crc(a: Array<U32>, +start: U32, +size: U32) -> Array<U32> & U32:
  +pairs = (size >> 3n : U32)
  st = hw_loop(U32.to_nat(pairs), Crc32.St{a, 4294967295}, (start >> 2n : U32))
  Crc32.pure_fin(Crc32.pure_go(U32.to_nat((size .&. 7 : U32)), st, (start + pairs * 8 : U32)))
