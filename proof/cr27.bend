# bridge-create 12, cr27 (phase 3 foundations): the fill's potential.
# rem(src): the bytes the source still puts in the stream (a head's len +
# its data + padding; data left + padding; pad left; zeros left); the
# fill's potential fp = 2 rem(src) + pos(ob) (a moved byte lowers it by 1).
# spos(ob): the sink's position. PS: put_str moves the position by the
# string's length (no wrap below 2^32), through package lemmas (the sink's
# array is linear: PBO/PBR/PBK hand the new sink back with its equation;
# 2^32 is a parameter U: a closed up(32n, 1n) in PS overflowed the checker).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Potential
# ---------

def spos(ob: Words.Sink) -> U32:
  match ob:
    case Words.Sink{a, cap, pos}:
      pos

def rem(src: Tar.Cs) -> Nat:
  match src:
    case Tar.CsNext{}:
      0n
    case Tar.CsHead{h, len, fd, +size, path}:
      Nat.add(U32.to_nat(len), Nat.add(U64.to_nat(size), U32.to_nat(Ustar.padding(size))))
    case Tar.CsData{fd, +size, at, path}:
      Nat.add(Nat.sub(U64.to_nat(size), U64.to_nat(at)), U32.to_nat(Ustar.padding(size)))
    case Tar.CsPad{left}:
      U32.to_nat(left)
    case Tar.CsZero{left}:
      U32.to_nat(left)
    case Tar.CsDone{}:
      0n

def fp(src: Tar.Cs, +pos: U32) -> Nat:
  Nat.add(Nat.double(rem(src)), U32.to_nat(pos))

# The sink's position
# -------------------

# the sink after ob_or, with its position
def PBO(r: Array<U32> & U32, +c: U32, +pos: U32, +p: U32, +hp: {pos == p : U32}, +b: U32) -> Sigma<&1, &1, Words.Sink, s2 => Sigma<&1, &1, {s2 == Words.ob_or(r, c, pos, b) : Words.Sink}, _ => {spos(s2) == (p + 1 : U32) : U32}>>:
  match r:
    case (a2, +w):
      (Words.Sink{Array.set(U32, a2, (pos >> 2n : U32), (w .|. U32.shln(b, U32.to_nat(((pos .&. 3) << 3n : U32))) : U32)), c, (pos + 1 : U32)}, ({==}, Equal.cong(U32, U32, z => (z + 1 : U32), pos, p, hp)))

def PBR(r: Array<U32> & U32, +pos: U32, +p: U32, +hp: {pos == p : U32}, +b: U32) -> Sigma<&1, &1, Words.Sink, s2 => Sigma<&1, &1, {s2 == Words.ob_byte_at(Words.ob_fit(r, pos), b) : Words.Sink}, _ => {spos(s2) == (p + 1 : U32) : U32}>>:
  match r:
    case (a, c):
      PBO(Array.get(U32, a, (pos >> 2n : U32)), c, pos, p, hp, b)

# put_byte: the position one on
def PBK(st: Words.Sink, +b: U32, +p: U32, +hp: {spos(st) == p : U32}) -> Sigma<&1, &1, Words.Sink, s2 => Sigma<&1, &1, {s2 == Words.put_byte(st, b) : Words.Sink}, _ => {spos(s2) == (p + 1 : U32) : U32}>>:
  match st:
    case Words.Sink{a, +cap, +pos}:
      PBR(Words.room(a, cap, (((pos + 1 : U32) >> 2n) + 4 : U32)), pos, p, hp, b)

# 1 + p does not wrap, and the rest's bound one on
def PB1(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +p: U32, +T: Nat, +hb: {Nat.is_lt(Nat.add(U32.to_nat(p), 1n+T), U) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+U32.to_nat(p) : Nat}:
  +P = U32.to_nat(p)
  +hb1 = Nt.lt.rw(1n+Nat.add(P, T), Nat.add(P, 1n+T), U, Equal.sym(Nat, Nat.add(P, 1n+T), 1n+Nat.add(P, T), Arr.C4.Nat.add_succ(P, T)), hb)
  Nt.succ.gen(p, P, {==}, Nt.to32(1n+P, U, eU, Nt.ltB(1n+P, 1n+Nat.add(P, T), U, Nt.le.addr(1n+P, T), hb1)))

def PB2(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +p: U32, +T: Nat, +hb: {Nat.is_lt(Nat.add(U32.to_nat(p), 1n+T), U) == True{} : Bool}) -> {Nat.add(U32.to_nat((p + 1 : U32)), T) == Nat.add(U32.to_nat(p), 1n+T) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat((p + 1 : U32)), T), Nat.add(1n+U32.to_nat(p), T), Nat.add(U32.to_nat(p), 1n+T), Equal.cong(Nat, Nat, z => Nat.add(z, T), U32.to_nat((p + 1 : U32)), 1n+U32.to_nat(p), PB1(U, eU, p, T, hb)), Equal.sym(Nat, Nat.add(U32.to_nat(p), 1n+T), 1n+Nat.add(U32.to_nat(p), T), Arr.C4.Nat.add_succ(U32.to_nat(p), T)))

# one byte put, the rest by rec (continuation: no mutual recursion)
def PSC(t: String, +c: U32, -st: Words.Sink, +p: U32, pk: Sigma<&1, &1, Words.Sink, s2 => Sigma<&1, &1, {s2 == Words.put_byte(st, c) : Words.Sink}, _ => {spos(s2) == (p + 1 : U32) : U32}>>, +e2: {Nat.add(U32.to_nat((p + 1 : U32)), String.length(t)) == Nat.add(U32.to_nat(p), 1n+String.length(t)) : Nat}, rec: @y: Words.Sink -> @hy: {spos(y) == (p + 1 : U32) : U32} -> {U32.to_nat(spos(Words.put_str(t, y))) == Nat.add(U32.to_nat((p + 1 : U32)), String.length(t)) : Nat}) -> {U32.to_nat(spos(Words.put_str(t, Words.put_byte(st, c)))) == Nat.add(U32.to_nat(p), 1n+String.length(t)) : Nat}:
  match pk:
    case (s2, r):
      match r:
        case (e, h2):
          %e : {U32.to_nat(spos(Words.put_str(t, _))) == Nat.add(U32.to_nat(p), 1n+String.length(t)) : Nat}
          Equal.trans(Nat, U32.to_nat(spos(Words.put_str(t, s2))), Nat.add(U32.to_nat((p + 1 : U32)), String.length(t)), Nat.add(U32.to_nat(p), 1n+String.length(t)), rec(s2, h2), e2)

# put_str: the position on by the string's length
def PS(+U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, s: String, st: Words.Sink, +p: U32, +hp: {spos(st) == p : U32}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(p), String.length(s)), U) == True{} : Bool}) -> {U32.to_nat(spos(Words.put_str(s, st))) == Nat.add(U32.to_nat(p), String.length(s)) : Nat}:
  match s:
    case SNil{}:
      Equal.trans(Nat, U32.to_nat(spos(st)), U32.to_nat(p), Nat.add(U32.to_nat(p), 0n), Equal.cong(U32, Nat, z => U32.to_nat(z), spos(st), p, hp), Equal.sym(Nat, Nat.add(U32.to_nat(p), 0n), U32.to_nat(p), Arr.C4.Nat.add_zero(U32.to_nat(p))))
    case SCon{Chr{+c}, +t}:
      +T = String.length(t)
      +e2 = PB2(U, eU, p, T, hb)
      +hb2 = Nt.lt.rw(Nat.add(U32.to_nat((p + 1 : U32)), T), Nat.add(U32.to_nat(p), 1n+T), U, e2, hb)
      PSC(t, c, st, p, PBK(st, c, p, hp), e2, y => hy => PS(U, eU, t, y, (p + 1 : U32), hy, hb2))
