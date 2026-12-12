# tar_entries, create half: a plain batch out. A batch's sink snk(D, acc,
# pp) (ce4; acc its bytes, last first, all bytes) read back by the model's
# append (core rb_go from 0 up, consed: last first) is acc itself (RB0), so
# the append puts acc on the output: out := acc ++ out (BOUT; mt_out
# reverses, so the stream gains rev(acc), the batch's bytes in order).
# BYR: the bytes so far are bytes when written ++ owed are (rev_onto(acc,
# cb) == V, ce5's CFG, with V's bytes_ok from the world's data).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./ce4.bend as CE4
import ./sk1.bend as SK1

# Bools
def ANDL(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case True{}:
      {==}

def ANDR(a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)
    case True{}:
      h

# masking bytes below 256 changes nothing (pl2's RMb)
def RMb(rs: List<&2, U32>, +acc: List<&2, U32>, +h: {BL.bytes_ok(rs) == True{} : Bool}) -> {Lk.RM(rs, acc) == Lk.rev_onto(rs, acc) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hb = ANDL(U32.is_lt(b, 256), BL.bytes_ok(r), h)
      Equal.trans(List<&2, U32>, Lk.RM(r, Con{U32.and(b, 255), acc}), Lk.RM(r, Con{b, acc}), Lk.rev_onto(r, Con{b, acc}),
        Equal.cong(U32, List<&2, U32>, z => Lk.RM(r, Con{z, acc}), U32.and(b, 255), b, Nt.M255(b, hb)),
        RMb(r, Con{b, acc}, ANDR(U32.is_lt(b, 256), BL.bytes_ok(r), h)))

# a packed batch read back (pl2's SNK)
def SNK(+D: Nat, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +rs: List<&2, U32>, +cap: U32, +p: U32, +hP: {U32.to_nat(p) == Pk.lenn(rs) : Nat}, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(D)) == True{} : Bool}, +hb: {BL.bytes_ok(rs) == True{} : Bool})
    -> {BL.sink_onto(Words.Sink{Arr.AR.toArr(Pk.packr(D, rs)), cap, p}, []) == Lk.rev_onto(rs, []) : List<&2, U32>}:
  -L = List<&2, U32>
  +K = Pk.lenn(rs)
  +e1 = Lk.unpack.ok(D, hd, Pk.packr(D, rs), Pk.packr.perf(D, rs), p, K, hP, Arr.V.Lt.succ(K, Lk.Bd(D), hl))
  +e2 = Lk.US(D, rs, K, [], Arr.V.Lt.succ(K, Lk.Bd(D), hl), hl)
  +e3 = Lk.SR(rs, [])
  Equal.trans(L, BL.unpack(Arr.AR.toArr(Pk.packr(D, rs)), p), Lk.UL(D, Pk.packr(D, rs), K, []), Lk.rev_onto(rs, []), e1,
    Equal.trans(L, Lk.UL(D, Pk.packr(D, rs), K, []), Lk.SL(rs, K, []), Lk.rev_onto(rs, []), e2,
      Equal.trans(L, Lk.SL(rs, K, []), Lk.RM(rs, []), Lk.rev_onto(rs, []), e3, RMb(rs, [], hb))))

def APPN(xs: List<&2, U32>) -> {BL.app(xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, BL.app(t, []), t, APPN(t))

# the append's read of the batch: its bytes, last first
def RB0(+D: Nat, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +acc: List<&2, U32>, +pp: U32, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(D)) == True{} : Bool}, +hb: {BL.bytes_ok(acc) == True{} : Bool})
    -> {Tar.rb_go(U32.to_nat(pp), Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), []}, 0) == Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), acc} : Tar.Rb}:
  -L = List<&2, U32>
  -A = Arr.AR.toArr(Pk.packr(D, acc))
  -S = {Words.Sink{A, U32.shln(1, D), pp} : Words.Sink}
  Equal.trans(Tar.Rb, Tar.rb_go(U32.to_nat(pp), Tar.Rb{A, []}, 0), Tar.Rb{A, Lk.rev_onto(BL.sink_onto(S, []), [])}, Tar.Rb{A, acc},
    SK1.SK.t(Pk.packr(D, acc), U32.shln(1, D), pp, []),
    Equal.cong(L, Tar.Rb, l => Tar.Rb{A, l}, Lk.rev_onto(BL.sink_onto(S, []), []), acc,
      Equal.trans(L, Lk.rev_onto(BL.sink_onto(S, []), []), Lk.rev_onto(Lk.rev_onto(acc, []), []), acc,
        Equal.cong(L, L, l => Lk.rev_onto(l, []), BL.sink_onto(S, []), Lk.rev_onto(acc, []), SNK(D, hd, acc, U32.shln(1, D), pp, hP, hl, hb)),
        Equal.trans(L, Lk.rev_onto(Lk.rev_onto(acc, []), []), BL.app(acc, []), acc, CE4.RR(acc, [], []), APPN(acc)))))

# a plain batch's append to the standard output: out := acc ++ out
def BOUT(+D: Nat, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +acc: List<&2, U32>, +pp: U32, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(D)) == True{} : Bool}, +hb: {BL.bytes_ok(acc) == True{} : Bool},
    -nm: String, -os: Tar.Oq, -ps: M.Ps, -inp: List<&2, U32>, -out: List<&2, U32>, -th: U32, -tr: List<&2, Ft.Ev>, -ms: List<&2, Fs.Mut>, -log: List<&2, Fs.Xe>)
    -> {Tar.m_wr(True{}, True{}, nm, Tar.rb_go(U32.to_nat(pp), Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), []}, 0), os, ps, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AArr{Arr.AR.toArr(Pk.packr(D, acc))}, Tar.Mw{os, ps, inp, List.append(&2, U32, acc, out), th, tr, ms, log}, False{}} : Tar.Mr}:
  %Equal.sym(Tar.Rb, Tar.rb_go(U32.to_nat(pp), Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), []}, 0), Tar.Rb{Arr.AR.toArr(Pk.packr(D, acc)), acc}, RB0(D, hd, acc, pp, hP, hl, hb)) : {Tar.m_wr(True{}, True{}, nm, _, os, ps, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AArr{Arr.AR.toArr(Pk.packr(D, acc))}, Tar.Mw{os, ps, inp, List.append(&2, U32, acc, out), th, tr, ms, log}, False{}} : Tar.Mr}
  {==}

# Bytes so far
# ------------

def BYC(+b: U32, +t: List<&2, U32>, +hb: {U32.is_lt(b, 256) == True{} : Bool}, +bt: {BL.bytes_ok(t) == True{} : Bool}) -> {BL.bytes_ok(Con{b, t}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(b, 256), True{}, hb) : {Bool.and(_, BL.bytes_ok(t)) == True{} : Bool}
  bt

def BYS(+b: U32, +t: List<&2, U32>, +y: List<&2, U32>, r: Sigma<&1, &1, {BL.bytes_ok(t) == True{} : Bool}, _ => {BL.bytes_ok(Con{b, y}) == True{} : Bool}>)
    -> Sigma<&1, &1, {BL.bytes_ok(Con{b, t}) == True{} : Bool}, _ => {BL.bytes_ok(y) == True{} : Bool}>:
  match r:
    case (+bt, +by):
      +hb = ANDL(U32.is_lt(b, 256), BL.bytes_ok(y), by)
      (BYC(b, t, hb, bt), ANDR(U32.is_lt(b, 256), BL.bytes_ok(y), by))

# both halves of rev_onto(xs, y) are bytes when it is
def BYR(xs: List<&2, U32>, +y: List<&2, U32>, +h: {BL.bytes_ok(Lk.rev_onto(xs, y)) == True{} : Bool})
    -> Sigma<&1, &1, {BL.bytes_ok(xs) == True{} : Bool}, _ => {BL.bytes_ok(y) == True{} : Bool}>:
  match xs:
    case Nil{}:
      ({==}, h)
    case Con{+b, +t}:
      BYS(b, t, y, BYR(t, Con{b, y}, h))
