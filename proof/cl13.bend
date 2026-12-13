# bridge-cli L10's hm0: tar c's archive file gets metadata new_meta(w, 438)
# (wput's VMiss), and that is good: umasked(438, umask) is already masked
# with 4095 (ANDI: (a & b) & b == a & b), its nanoseconds are 0.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/proof-kit/nat.bend as Nt

def ANDW(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, Word.and(n, a, b), b) == Word.and(n, a, b) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), ANDW(p, at, bt))
        case WCon{False{}, at} WCon{True{}, bt}:
          Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), ANDW(p, at, bt))
        case WCon{True{}, at} WCon{False{}, bt}:
          Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), ANDW(p, at, bt))
        case WCon{True{}, at} WCon{True{}, bt}:
          Equal.cong(Word(p), Word(1n+p), v => WCon{True{}, v}, Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), ANDW(p, at, bt))

def ANDI(a: U32, b: U32) -> {U32.and(U32.and(a, b), b) == U32.and(a, b) : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.and(32n, x, y), y), Word.and(32n, x, y), ANDW(32n, x, y))

# meta_ok of a new node's metadata (any mode)
def MNEW(w: Fs.World, +mode: U32) -> {M.meta_ok(M.new_meta(w, mode)) == True{} : Bool}:
  match w:
    case Fs.World{ns, wr, wc, us, gs, eu, eg, +um, nw}:
      +A = U32.and(mode, U32.not(um))
      +X = U32.and(A, 4095)
      +e = Equal.trans(Bool, U32.is_eq(U32.and(X, 4095), X), U32.is_eq(X, X), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, X), U32.and(X, 4095), X, ANDI(A, 4095)), Nt.ueqr(X))
      Equal.trans(Bool, Bool.and(U32.is_eq(U32.and(X, 4095), X), U32.is_lt(0, 1000000000)), Bool.and(True{}, U32.is_lt(0, 1000000000)), True{},
        Equal.cong(Bool, Bool, z => Bool.and(z, U32.is_lt(0, 1000000000)), U32.is_eq(U32.and(X, 4095), X), True{}, e), {==})
