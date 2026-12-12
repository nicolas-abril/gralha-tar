# tar_entries, create half, gzip (bridge-gzo 12), step 3u: the small facts
# the frame join (cg8) needs at a batch end (F1 of bridge-gzo 10/11).
#   ADD_SUB / UCAN: U32 add cancels, (a + p) == (b + p) -> a == b (a word
#     level lemma: Word.adc with the operand inverted undoes Word.adc).
#   U64CAN: U64.add_u32 cancels, add_u32(x, v) == add_u32(y, v) -> x == y.
#   BXA: bx_after(b1, c, n) == bx_after(b2, c', n) gives NOC(b1) == NOC(b2):
#     dict, total, base, bad and settings equal (only the crc is replaced).
#   GZT: a batch-out move cb_mode(g, ..) equal to a move y whose state is
#     SCParts (PARTS: any gzip batch out cb_mode(True, ..)) has g == True: every gzip batch out goes to
#     SCParts (cb_gz -> cb_fin -> cb_first / cb_carry), the plain one to
#     SCPlain.
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/deflate/deflate.bend as Deflate
import ../../bend2-libs/crc32/crc32.bend as Crc32

# U32 add cancels
# ---------------

# adding then subtracting c gives a back, bit after bit (the subtraction's
# carry in is the addition's, negated)
law add_sub_w:
  for n: Nat
  for a: Word(n)
  for c: Word(n)
  for k: Bool
  {Word.adc(n, Word.adc(n, a, c, False{}, k), c, True{}, Bool.not(k)) == a : Word(n)}

def add_sub_w(n, a, c, k):
  match n:
    case 0n:
      match a c:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a c k:
        case WCon{False{}, at} WCon{False{}, ct} False{}:
          %add_sub_w(p, at, ct, False{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, False{}, False{}), ct, True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{False{}, ct} True{}:
          %add_sub_w(p, at, ct, False{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, False{}, False{}), ct, True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{True{}, ct} False{}:
          %add_sub_w(p, at, ct, False{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, False{}, False{}), ct, True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{False{}, at} WCon{True{}, ct} True{}:
          %add_sub_w(p, at, ct, True{}) : {WCon{False{}, Word.adc(p, Word.adc(p, at, ct, False{}, True{}), ct, True{}, False{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{False{}, ct} False{}:
          %add_sub_w(p, at, ct, False{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, False{}, False{}), ct, True{}, True{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{False{}, ct} True{}:
          %add_sub_w(p, at, ct, True{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, False{}, True{}), ct, True{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{True{}, ct} False{}:
          %add_sub_w(p, at, ct, True{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, False{}, True{}), ct, True{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, at} WCon{True{}, ct} True{}:
          %add_sub_w(p, at, ct, True{}) : {WCon{True{}, Word.adc(p, Word.adc(p, at, ct, False{}, True{}), ct, True{}, False{})} == WCon{True{}, _} : Word(1n+p)}
          {==}

law add_sub:
  for a: U32
  for c: U32
  {U32.sub(U32.add(a, c), c) == a : U32}

def add_sub(a, c):
  match a c:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, Word.adc(32n, x, y, False{}, False{}), y, True{}, True{}), x, add_sub_w(32n, x, y, False{}))

def UCAN(+a: U32, +b: U32, +p: U32, +e: {U32.add(a, p) == U32.add(b, p) : U32}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.sub(U32.add(a, p), p), b, Equal.sym(U32, U32.sub(U32.add(a, p), p), a, add_sub(a, p)),
    Equal.trans(U32, U32.sub(U32.add(a, p), p), U32.sub(U32.add(b, p), p), b, Equal.cong(U32, U32, z => U32.sub(z, p), U32.add(a, p), U32.add(b, p), e), add_sub(b, p)))

# U64.add_u32 cancels
# -------------------

def HI(x: U64.U64) -> U32:
  match x:
    case U64.U64{h, l}:
      h

def LO(x: U64.U64) -> U32:
  match x:
    case U64.U64{h, l}:
      l

def U64CAN(x: U64.U64, y: U64.U64, +v: U32, +e: {U64.add_u32(x, v) == U64.add_u32(y, v) : U64.U64}) -> {x == y : U64.U64}:
  match x y:
    case U64.U64{+xh, +xl} U64.U64{+yh, +yl}:
      +el = UCAN(xl, yl, v, Equal.cong(U64.U64, U32, z => LO(z), U64.add_u32(U64.U64{xh, xl}, v), U64.add_u32(U64.U64{yh, yl}, v), e))
      %el : {U64.U64{xh, xl} == U64.U64{yh, _} : U64.U64}
      +eh0 = Equal.cong(U64.U64, U32, z => HI(z), U64.add_u32(U64.U64{xh, xl}, v), U64.add_u32(U64.U64{yh, xl}, v),
        Equal.trans(U64.U64, U64.add_u32(U64.U64{xh, xl}, v), U64.add_u32(U64.U64{yh, yl}, v), U64.add_u32(U64.U64{yh, xl}, v), e,
          Equal.cong(U32, U64.U64, z => U64.add_u32(U64.U64{yh, z}, v), yl, xl, Equal.sym(U32, xl, yl, el))))
      +eh = UCAN(xh, yh, Bool.to_u32(U32.is_lt(U32.add(xl, v), xl)), eh0)
      Equal.cong(U32, U64.U64, z => U64.U64{z, xl}, xh, yh, eh)

# bx_after's fields
# -----------------

def BASE(b: Tar.Bx) -> U64.U64:
  match b:
    case Tar.Bx{d, r, t, s, k, f}:
      s

def BAD(b: Tar.Bx) -> Bool:
  match b:
    case Tar.Bx{d, r, t, s, k, f}:
      k

# a Bx without its crc
def NOC(b: Tar.Bx) -> Tar.Bx:
  match b:
    case Tar.Bx{d, r, t, s, k, f}:
      Tar.Bx{d, 0, t, s, k, f}

def BXA(b1: Tar.Bx, b2: Tar.Bx, +c1: U32, +c2: U32, +n: U32, +e: {Tar.bx_after(b1, c1, n) == Tar.bx_after(b2, c2, n) : Tar.Bx})
    -> {NOC(b1) == NOC(b2) : Tar.Bx}:
  match b1 b2:
    case Tar.Bx{+d1, +r1, +t1, +s1, +k1, +f1} Tar.Bx{+d2, +r2, +t2, +s2, +k2, +f2}:
      +E1 = Tar.bx_after(Tar.Bx{d1, r1, t1, s1, k1, f1}, c1, n)
      +E2 = Tar.bx_after(Tar.Bx{d2, r2, t2, s2, k2, f2}, c2, n)
      +ed = Equal.cong(Tar.Bx, U32, z => Tar.bx_dict(z), E1, E2, e)
      +et = UCAN(t1, t2, n, Equal.cong(Tar.Bx, U32, z => Tar.bx_total(z), E1, E2, e))
      +es = U64CAN(s1, s2, n, Equal.cong(Tar.Bx, U64.U64, z => BASE(z), E1, E2, e))
      +ek = Equal.cong(Tar.Bx, Bool, z => BAD(z), E1, E2, e)
      +ef = Equal.cong(Tar.Bx, Tar.Cfg, z => Tar.bx_cfg(z), E1, E2, e)
      %Equal.sym(U32, d1, d2, ed) : {Tar.Bx{_, 0, t1, s1, k1, f1} == Tar.Bx{d2, 0, t2, s2, k2, f2} : Tar.Bx}
      %Equal.sym(U32, t1, t2, et) : {Tar.Bx{d2, 0, _, s1, k1, f1} == Tar.Bx{d2, 0, t2, s2, k2, f2} : Tar.Bx}
      %Equal.sym(U64.U64, s1, s2, es) : {Tar.Bx{d2, 0, t2, _, k1, f1} == Tar.Bx{d2, 0, t2, s2, k2, f2} : Tar.Bx}
      %Equal.sym(Bool, k1, k2, ek) : {Tar.Bx{d2, 0, t2, s2, _, f1} == Tar.Bx{d2, 0, t2, s2, k2, f2} : Tar.Bx}
      %Equal.sym(Tar.Cfg, f1, f2, ef) : {Tar.Bx{d2, 0, t2, s2, k2, _} == Tar.Bx{d2, 0, t2, s2, k2, f2} : Tar.Bx}
      {==}

# The gzip batch out goes to SCParts
# ----------------------------------

def isparts(g: Tar.Go) -> Bool:
  match g:
    case Tar.Go{q, Tar.SCParts{parts, k, sc, bx}}:
      True{}
    case _:
      False{}

def PF(parts: List<&1, Words.Sink>, k: Tar.Ka, sc: Tar.Sc, +bx: Tar.Bx) -> {isparts(Tar.cb_first(parts, k, sc, bx)) == True{} : Bool}:
  match parts:
    case Nil{}:
      {==}
    case Con{Words.Sink{a, cap, pos}, t}:
      {==}

def PC(g: Tar.Gc, src: Tar.Cs, +dd: U32, +nn: U32, sc: Tar.Sc, +bx: Tar.Bx) -> {isparts(Tar.cb_carry(g, src, dd, nn, sc, bx)) == True{} : Bool}:
  match g:
    case Tar.Gc{a, dw}:
      PF(Deflate.parts_list(Deflate.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), False{}), []), Tar.KaNext{src, dw}, sc, bx)

def PN(done: Bool, a: Array<U32>, src: Tar.Cs, +dd: U32, +nn: U32, +pp: U32, sc: Tar.Sc, +bx: Tar.Bx) -> {isparts(Tar.cb_fin(done, a, src, dd, nn, pp, sc, bx)) == True{} : Bool}:
  match done:
    case True{}:
      PF(Deflate.parts_list(Deflate.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), True{}), []), Tar.KaTrailer{}, sc, bx)
    case False{}:
      PC(Tar.carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, dd, nn, sc, bx)

def PG(r: Array<U32> & U32, src: Tar.Cs, done: Bool, +dd: U32, +nn: U32, +pp: U32, sc: Tar.Sc, +bx: Tar.Bx) -> {isparts(Tar.cb_gz(r, src, done, dd, nn, pp, sc, bx)) == True{} : Bool}:
  match r:
    case (a, crc):
      PN(done, a, src, dd, nn, pp, sc, Tar.bx_after(bx, crc, nn))

def PARTS(src: Tar.Cs, ob: Words.Sink, done: Bool, sc: Tar.Sc, +bx: Tar.Bx) -> {isparts(Tar.cb_mode(True{}, src, ob, done, sc, bx)) == True{} : Bool}:
  match ob:
    case Words.Sink{a, cap, +pos}:
      PG(Crc32.fast(a, Tar.bx_dict(bx), (pos - Tar.bx_dict(bx) : U32), Tar.bx_crc(bx)), src, done, Tar.bx_dict(bx), (pos - Tar.bx_dict(bx) : U32), pos, sc, bx)

def PLAIN(src: Tar.Cs, ob: Words.Sink, done: Bool, sc: Tar.Sc, +bx: Tar.Bx) -> {isparts(Tar.cb_mode(False{}, src, ob, done, sc, bx)) == False{} : Bool}:
  match ob:
    case Words.Sink{a, cap, pos}:
      {==}

# (use: GZT(g, .., PLAIN(s1, o1, d1, c1, b1), y, PARTS(s2, o2, d2, c2, b2), e) at y = cb_mode(True{}, s2, o2, d2, c2, b2))
def GZT(g: Bool, -s1: Tar.Cs, -o1: Words.Sink, -d1: Bool, -c1: Tar.Sc, +b1: Tar.Bx,
    +hn: {isparts(Tar.cb_mode(False{}, s1, o1, d1, c1, b1)) == False{} : Bool}, -y: Tar.Go, +hy: {isparts(y) == True{} : Bool},
    +e: {Tar.cb_mode(g, s1, o1, d1, c1, b1) == y : Tar.Go}) -> {g == True{} : Bool}:
  match g:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool, False{}, isparts(Tar.cb_mode(False{}, s1, o1, d1, c1, b1)), True{}, Equal.sym(Bool, isparts(Tar.cb_mode(False{}, s1, o1, d1, c1, b1)), False{}, hn),
        Equal.trans(Bool, isparts(Tar.cb_mode(False{}, s1, o1, d1, c1, b1)), isparts(y), True{}, Equal.cong(Tar.Go, Bool, z => isparts(z), Tar.cb_mode(False{}, s1, o1, d1, c1, b1), y, e), hy))
