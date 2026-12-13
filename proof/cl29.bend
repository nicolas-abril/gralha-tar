# bridge-cli 12, FTAIL part 1: a batch read back past its bytes. The
# model's append of the first K bytes of a packed batch packr(D, acc)
# (core rb_go from 0 up, consed: last first) with K = k + |acc| reads
# zeros(k) ++ acc: positions past the list read 0 (packed Sp.high), so
# the read of acc is the read of zeros(k) ++ acc (SLZ), then ce6 RB0's
# chain (RBZ). UEQ0: a U32 word of value 0 tests equal to 0.
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./ce4.bend as CE4
import ./ce6.bend as CE6
import ./sk1.bend as SK1

# a zero on top reads as nothing
def SP0.c(c: Bool, +rs: List<&2, U32>, +j: Nat, +e: {Nat.is_eq(j, Pk.lenn(rs)) == c : Bool}) -> {Bool.pick(U32, c, U32.and(0, 255), Pk.Sp(rs, j)) == Pk.Sp(rs, j) : U32}:
  match c:
    case True{}:
      +ej = Pk.eq.true(j, Pk.lenn(rs), e)
      +hz = Pk.Sp.high(rs, Pk.lenn(rs), Pk.lt.irrefl(Pk.lenn(rs)))
      Equal.sym(U32, Pk.Sp(rs, j), 0, Equal.trans(U32, Pk.Sp(rs, j), Pk.Sp(rs, Pk.lenn(rs)), 0, Equal.cong(Nat, U32, x => Pk.Sp(rs, x), j, Pk.lenn(rs), ej), hz))
    case False{}:
      {==}

def SP0(+rs: List<&2, U32>, +j: Nat) -> {Pk.Sp(Con{0, rs}, j) == Pk.Sp(rs, j) : U32}:
  SP0.c(Nat.is_eq(j, Pk.lenn(rs)), rs, j, {==})

def SLZ1(+rs: List<&2, U32>, k: Nat, +acc: List<&2, U32>) -> {Lk.SL(Con{0, rs}, k, acc) == Lk.SL(rs, k, acc) : List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      -L = List<&2, U32>
      Equal.trans(L, Lk.SL(Con{0, rs}, p, Con{Pk.Sp(Con{0, rs}, p), acc}), Lk.SL(rs, p, Con{Pk.Sp(Con{0, rs}, p), acc}), Lk.SL(rs, p, Con{Pk.Sp(rs, p), acc}),
        SLZ1(rs, p, Con{Pk.Sp(Con{0, rs}, p), acc}),
        Equal.cong(U32, L, x => Lk.SL(rs, p, Con{x, acc}), Pk.Sp(Con{0, rs}, p), Pk.Sp(rs, p), SP0(rs, p)))

def SLZ(z: Nat, +rs: List<&2, U32>, +k: Nat, +acc: List<&2, U32>) -> {Lk.SL(BL.app(BL.zeros(z), rs), k, acc) == Lk.SL(rs, k, acc) : List<&2, U32>}:
  match z:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(List<&2, U32>, Lk.SL(Con{0, BL.app(BL.zeros(p), rs)}, k, acc), Lk.SL(BL.app(BL.zeros(p), rs), k, acc), Lk.SL(rs, k, acc),
        SLZ1(BL.app(BL.zeros(p), rs), k, acc), SLZ(p, rs, k, acc))

def LZA(z: Nat, +rs: List<&2, U32>) -> {Pk.lenn(BL.app(BL.zeros(z), rs)) == Nat.add(z, Pk.lenn(rs)) : Nat}:
  match z:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Pk.lenn(BL.app(BL.zeros(p), rs)), Nat.add(p, Pk.lenn(rs)), LZA(p, rs))

def BZA(z: Nat, +rs: List<&2, U32>, +h: {BL.bytes_ok(rs) == True{} : Bool}) -> {BL.bytes_ok(BL.app(BL.zeros(z), rs)) == True{} : Bool}:
  match z:
    case 0n:
      h
    case 1n+(+p):
      BZA(p, rs, h)

# the append's read of k + |acc| bytes of the batch: zeros(k) ++ acc
def RBZ(+D: Nat, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +acc: List<&2, U32>, +k: Nat, +pp: U32, +hP: {U32.to_nat(pp) == Nat.add(k, Pk.lenn(acc)) : Nat},
    +hl: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(D)) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(k, Pk.lenn(acc)), 1n+Lk.Bd(D)) == True{} : Bool}, +hb: {BL.bytes_ok(acc) == True{} : Bool})
    -> {Tar.rb_go(U32.to_nat(pp), Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), []}, 0) == Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), BL.app(BL.zeros(k), acc)} : Tar.Rb}:
  -L = List<&2, U32>
  -A = Arr.AR.toArr(Pk.packr(D, acc))
  -S = {Words.Sink{A, U32.shln(1, D), pp} : Words.Sink}
  +K = Nat.add(k, Pk.lenn(acc))
  +rs = BL.app(BL.zeros(k), acc)
  +eK = LZA(k, acc)
  +e1 = Lk.unpack.ok(D, hd, Pk.packr(D, acc), Pk.packr.perf(D, acc), pp, K, hP, hK)
  +e2 = Lk.US(D, acc, K, [], hK, hl)
  +e3 = Equal.sym(L, Lk.SL(rs, K, []), Lk.SL(acc, K, []), SLZ(k, acc, K, []))
  +e4 = Equal.cong(Nat, L, x => Lk.SL(rs, x, []), K, Pk.lenn(rs), Equal.sym(Nat, Pk.lenn(rs), K, eK))
  +e5 = Lk.SR(rs, [])
  +e6 = CE6.RMb(rs, [], BZA(k, acc, hb))
  +es = Equal.trans(L, BL.unpack(A, pp), Lk.UL(D, Pk.packr(D, acc), K, []), Lk.rev_onto(rs, []), e1,
    Equal.trans(L, Lk.UL(D, Pk.packr(D, acc), K, []), Lk.SL(acc, K, []), Lk.rev_onto(rs, []), e2,
      Equal.trans(L, Lk.SL(acc, K, []), Lk.SL(rs, K, []), Lk.rev_onto(rs, []), e3,
        Equal.trans(L, Lk.SL(rs, K, []), Lk.SL(rs, Pk.lenn(rs), []), Lk.rev_onto(rs, []), e4,
          Equal.trans(L, Lk.SL(rs, Pk.lenn(rs), []), Lk.RM(rs, []), Lk.rev_onto(rs, []), e5, e6)))))
  Equal.trans(Tar.Rb, Tar.rb_go(U32.to_nat(pp), Tar.Rb{A, []}, 0), Tar.Rb{A, Lk.rev_onto(BL.sink_onto(S, []), [])}, Tar.Rb{A, rs},
    SK1.SK.t(Pk.packr(D, acc), U32.shln(1, D), pp, []),
    Equal.cong(L, Tar.Rb, l => Tar.Rb{A, l}, Lk.rev_onto(BL.sink_onto(S, []), []), rs,
      Equal.trans(L, Lk.rev_onto(BL.sink_onto(S, []), []), Lk.rev_onto(Lk.rev_onto(rs, []), []), rs,
        Equal.cong(L, L, l => Lk.rev_onto(l, []), BL.sink_onto(S, []), Lk.rev_onto(rs, []), es),
        Equal.trans(L, Lk.rev_onto(Lk.rev_onto(rs, []), []), BL.app(rs, []), rs, CE4.RR(rs, [], []), CE6.APPN(rs)))))

# a word of value 0 tests equal to 0
def UEQ0(+x: U32, +h: {U32.to_nat(x) == 0n : Nat}) -> {U32.is_eq(x, 0) == True{} : Bool}:
  +e1 = Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(0)), U32.cmp(x, 0), Arr.BP.U.cmp(x, 0))
  +e2 = Equal.cong(Nat, Cmp, z => Nat.cmp(z, U32.to_nat(0)), U32.to_nat(x), 0n, h)
  +e3 = Equal.cong(Nat, Cmp, z => Nat.cmp(0n, z), U32.to_nat(0), 0n, Arr.BP.U.zero())
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(x, 0), Nat.cmp(0n, 0n),
    Equal.trans(Cmp, U32.cmp(x, 0), Nat.cmp(U32.to_nat(x), U32.to_nat(0)), Nat.cmp(0n, 0n), e1,
      Equal.trans(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(0)), Nat.cmp(0n, U32.to_nat(0)), Nat.cmp(0n, 0n), e2, e3)))
