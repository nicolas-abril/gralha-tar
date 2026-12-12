# bridge-real, layer 48: HEAD, the walk's look at a header on the standard
# input (python3 proof/gen_rl48.py > proof/rl48.bend). Oracle-free: every
# lemma takes the oracle os as a parameter (tar x runs under OqM, tar t
# under OqY).
#   SJ(T, t, n, base, eof, inp, S): the header window invariant. Unlike
#      rl45's WJ the look's t may pass the window's end n (after a member's
#      padding): the window toArr(T) is perfect (18), the stream from t is
#      drop(LA(T, n, 0) ++ bin(inp, base, n), t) == S, n <= wcap, base + n
#      <= |inp|, base is a multiple of 4 (so a header's t is: tar's stream
#      offsets of headers are multiples of 512), and at the input's end
#      (eof) nothing is past the window. SJ_WJ: WJ (with base aligned) is
#      SJ; SJ_PAD: SJ at t gives SJ at t + pad for the stream less pad
#      bytes (the walk's WHead{t2 + pad} after rl46's data loop).
#   SJ_IN: the refill at s = t keeps SJ for ANY t (ss = umin(t, n) & ~3).
#   HSTEP: a look at WHead{t} not at the input's end whose window does not
#      hold 32 KiB past t (hroom false) refills (rl47 STEP18q).
#   RDY_AFTER: after that refill, at t < n + 512, the look is ready: the
#      input ended, or the window holds 32 KiB past t' (t' < 516).
#   HEAD: from a look at WHead{t} at fuel 1 + f with SJ and t < n + 512,
#      at most one step (C in {0, 1}) reaches a ready look (RDYH: eof, or
#      hroom true) at fuel f2 >= f with SJ for the same stream S; there
#      hd_go reads the header at once (hd_live / hd_fit of header_at_x).
#   READYq: rl35's READY for any oracle (a park, when f = 0).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./tm2.bend as T2
import ./rl3.bend as RL3
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl34.bend as RL34
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl47.bend as RL47
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Lists and Nats
# --------------

# nothing dropped
def DR0(ys: List<&2, U32>) -> {List.drop(&2, U32, ys, 0n) == ys : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# a list's own length dropped from it with more after it: the rest
def DRAPP(xs: List<&2, U32>, +ys: List<&2, U32>) -> {List.drop(&2, U32, List.append(&2, U32, xs, ys), List.length(&2, U32, xs)) == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      DR0(ys)
    case Con{h, t}:
      DRAPP(t, ys)

# a <= b, not a < b: a == b
def LEQ(a: Nat, b: Nat, h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, h2: {Nat.is_lt(a, b) == False{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({0n == 1n+y : Nat}, h2)
    case 1n+x 0n:
      Nt.lt0.no({1n+x == 0n : Nat}, x, h1)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, LEQ(x, y, h1, h2))

# N < Q + 1 + K: N - Q < 1 + K
def SUBLTK(N: Nat, Q: Nat, +K: Nat, h: {Nat.is_lt(N, Nat.add(Q, 1n+K)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, Q), 1n+K) == True{} : Bool}:
  match N Q:
    case 0n _:
      {==}
    case 1n+a 0n:
      h
    case 1n+a 1n+b:
      SUBLTK(a, b, K, h)

# the window's bytes from a (a <= N) with more after them
def DSPLIT(+T: Arr.D.BT, +a: Nat, +N: Nat, +B: List<&2, U32>, +h: {Nat.is_lt(N, a) == False{} : Bool})
    -> {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, N, 0n), B), a) == List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B) : List<&2, U32>}:
  +e1 = Equal.trans(List<&2, U32>, SK1.LA(T, N, 0n), SK1.LA(T, Nat.add(a, Nat.sub(N, a)), 0n), List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a)), Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, 0n), N, Nat.add(a, Nat.sub(N, a)), Equal.sym(Nat, Nat.add(a, Nat.sub(N, a)), N, RL36.ADDSUB(a, N, h))), Equal.trans(List<&2, U32>, SK1.LA(T, Nat.add(a, Nat.sub(N, a)), 0n), List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), Nat.add(a, 0n))), List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a)), RL37.LA_SPLIT(T, a, Nat.sub(N, a), 0n), Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), z)), Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a))))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, N, 0n), B), a), List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a)), B), a), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, z, B), a), SK1.LA(T, N, 0n), List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a)), e1), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a)), B), a), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B)), a), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, a), List.append(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a)), B), List.append(&2, U32, SK1.LA(T, a, 0n), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B)), RL3.AA(SK1.LA(T, a, 0n), SK1.LA(T, Nat.sub(N, a), a), B)), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B)), a), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B)), List.length(&2, U32, SK1.LA(T, a, 0n))), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, a, 0n), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B)), z), a, List.length(&2, U32, SK1.LA(T, a, 0n)), Equal.sym(Nat, List.length(&2, U32, SK1.LA(T, a, 0n)), a, RL42.LA_LEN(T, a, 0n))), DRAPP(SK1.LA(T, a, 0n), List.append(&2, U32, SK1.LA(T, Nat.sub(N, a), a), B)))))

# The header window invariant
# ---------------------------

def SJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, {Arr.AR.perf(18n, T) == True{} : Bool}, hp =>
  Sigma<&1, &1, {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)) == S : List<&2, U32>}, hJ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, hN =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool}, hB =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {U64.to_nat(base) == RL41.dd(q) : Nat}>, hq =>
  RL45.eofok(eof, RL43.bin(inp, base, n))>>>>>

# SJ from its parts
def MKSJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)) == S : List<&2, U32>},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    +q: Nat, +eq: {U64.to_nat(base) == RL41.dd(q) : Nat},
    he: RL45.eofok(eof, RL43.bin(inp, base, n))) -> SJ(T, t, n, base, eof, inp, S):
  (hp, (hJ, (hN, (hB, ((q, eq), he)))))

# WJ is SJ (t <= n: the window from t is rw), base aligned
def SJ_WJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>, +q: Nat, +eq: {U64.to_nat(base) == RL41.dd(q) : Nat}, w: RL45.WJ(T, t, n, base, eof, inp, S)) -> SJ(T, t, n, base, eof, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      +hJ2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)), S, DSPLIT(T, U32.to_nat(t), U32.to_nat(n), RL43.bin(inp, base, n), htn), hJ)
                      MKSJ(T, t, n, base, eof, inp, S, hp, hJ2, hN, hB, q, eq, he)

# SJ at t + pad (no wrap: ea), the stream less pad bytes
def SJ_PAD(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>, +pad: U32, +ea: {U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}, j: SJ(T, t, n, base, eof, inp, S))
    -> SJ(T, (t + pad : U32), n, base, eof, inp, List.drop(&2, U32, S, U32.to_nat(pad))):
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+hN, j3):
              match j3:
                case (+hB, j4):
                  match j4:
                    case (hq, he):
                      match hq:
                        case (+q, +eq):
                          MKSJ(T, (t + pad : U32), n, base, eof, inp, List.drop(&2, U32, S, U32.to_nat(pad)), hp, Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat((t + pad : U32))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), Nat.add(U32.to_nat(t), U32.to_nat(pad))), List.drop(&2, U32, S, U32.to_nat(pad)), Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), z), U32.to_nat((t + pad : U32)), Nat.add(U32.to_nat(t), U32.to_nat(pad)), ea), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), Nat.add(U32.to_nat(t), U32.to_nat(pad))), List.drop(&2, U32, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), U32.to_nat(pad)), List.drop(&2, U32, S, U32.to_nat(pad)), Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), U32.to_nat(pad)), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), Nat.add(U32.to_nat(t), U32.to_nat(pad))), RL43.DD(List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t), U32.to_nat(pad))), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, U32.to_nat(pad)), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), S, hJ))), hN, hB, q, eq, he)

# The refill at s = t keeps SJ, for any t
# ----------------------------------------

def SJ_AL(+t: U32, +n: U32, +base: U64.U64, +inp: List<&2, U32>, +q: Nat, +eq: {U64.to_nat(base) == RL41.dd(q) : Nat},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool})
    -> {U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))) == RL41.dd(Nat.add(q, RL43.qv(t, n))) : Nat}:
  +eB2 = RL45.EB2(inp, base, t, n, hB, hI)
  Equal.trans(Nat, U64.to_nat(U64.add_u32(base, RL43.ssv(t, n))), Nat.add(U64.to_nat(base), U32.to_nat(RL43.ssv(t, n))), RL41.dd(Nat.add(q, RL43.qv(t, n))), eB2, Equal.trans(Nat, Nat.add(U64.to_nat(base), U32.to_nat(RL43.ssv(t, n))), Nat.add(RL41.dd(q), RL41.dd(RL43.qv(t, n))), RL41.dd(Nat.add(q, RL43.qv(t, n))), Equal.trans(Nat, Nat.add(U64.to_nat(base), U32.to_nat(RL43.ssv(t, n))), Nat.add(RL41.dd(q), U32.to_nat(RL43.ssv(t, n))), Nat.add(RL41.dd(q), RL41.dd(RL43.qv(t, n))), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(RL43.ssv(t, n))), U64.to_nat(base), RL41.dd(q), eq), Equal.cong(Nat, Nat, z => Nat.add(RL41.dd(q), z), U32.to_nat(RL43.ssv(t, n)), RL41.dd(RL43.qv(t, n)), RL42.SS_Q(t, n))), Equal.trans(Nat, Nat.add(RL41.dd(q), RL41.dd(RL43.qv(t, n))), Nat.add(Nat.double(Nat.double(q)), Nat.double(Nat.double(RL43.qv(t, n)))), RL41.dd(Nat.add(q, RL43.qv(t, n))), {==}, Equal.trans(Nat, Nat.add(Nat.double(Nat.double(q)), Nat.double(Nat.double(RL43.qv(t, n)))), Nat.double(Nat.add(Nat.double(q), Nat.double(RL43.qv(t, n)))), RL41.dd(Nat.add(q, RL43.qv(t, n))), Equal.sym(Nat, Nat.double(Nat.add(Nat.double(q), Nat.double(RL43.qv(t, n)))), Nat.add(Nat.double(Nat.double(q)), Nat.double(Nat.double(RL43.qv(t, n)))), Arr.C4.Nat.double_add(Nat.double(q), Nat.double(RL43.qv(t, n)))), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(Nat.double(q), Nat.double(RL43.qv(t, n))), Nat.double(Nat.add(q, RL43.qv(t, n))), Equal.sym(Nat, Nat.double(Nat.add(q, RL43.qv(t, n))), Nat.add(Nat.double(q), Nat.double(RL43.qv(t, n))), Arr.C4.Nat.double_add(q, RL43.qv(t, n))))))))


def SJ_ST(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hp: {Arr.AR.perf(d, T) == True{} : Bool},
    +hJ: {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)) == S : List<&2, U32>},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool})
    -> {List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), U32.to_nat((t - RL43.ssv(t, n) : U32))) == S : List<&2, U32>}:
  +eB = RL45.EB(inp, base, n, hB, hI)
  +eB2 = RL45.EB2(inp, base, t, n, hB, hI)
  +eNV = RL43.NV(d, h2, c, inp, base, t, n, hN, hc)
  +eTT = Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n))
  +eby = RL42.BYTES(d, hd, h2, RL43.bsr(c, inp, base, t, n), T, hp, U32.to_nat(n), U32.to_nat(RL43.ssv(t, n)), RL43.qv(t, n), RL42.SS_Q(t, n), RL42.SS_N(t, n), RL43.NBd(d, h2, c, n, hN, hc), RL43.KGBd(d, h2, c, inp, base, t, n, hN, hc))
  +r2 = RL43.M8B(inp, U64.to_nat(U64.add_u32(base, n)), U32.to_nat(RL43.wv(c, t, n)), h8)
  +eb = RL43.BIN2(d, h2, c, inp, base, t, n, hN, hc, eB, eB2)
  +e0 = Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, inp, z), U64.to_nat(U64.add_u32(base, n)), Nat.add(U64.to_nat(base), U32.to_nat(n)), eB)
  +eBS = Equal.trans(List<&2, U32>, List.append(&2, U32, RL43.bsr(c, inp, base, t, n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), List.append(&2, U32, RL43.bsr(c, inp, base, t, n), List.drop(&2, U32, RL43.bs0(inp, base, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n)))), RL43.bin(inp, base, n), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, RL43.bsr(c, inp, base, t, n), z), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), List.drop(&2, U32, RL43.bs0(inp, base, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), eb), Equal.trans(List<&2, U32>, List.append(&2, U32, RL43.bsr(c, inp, base, t, n), List.drop(&2, U32, RL43.bs0(inp, base, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n)))), RL43.bs0(inp, base, n), RL43.bin(inp, base, n), RL43.TDL(RL43.bs0(inp, base, n), U32.to_nat(RL43.wv(c, t, n))), e0))
  +eD = DSPLIT(T, U32.to_nat(RL43.ssv(t, n)), U32.to_nat(n), RL43.bin(inp, base, n), RL42.SS_N(t, n))
  +eAS = RL36.ADDSUB(U32.to_nat(RL43.ssv(t, n)), U32.to_nat(t), RL42.SS_S(t, n))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), U32.to_nat((t - RL43.ssv(t, n) : U32))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), z), U32.to_nat((t - RL43.ssv(t, n) : U32)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n))), eTT), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), z, 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), eNV), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), 0n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL40.m8(RL43.bsr(c, inp, base, t, n))), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, z, RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), SK1.LA(RL43.ntv(d, c, T, inp, base, t, n), Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), 0n), List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL40.m8(RL43.bsr(c, inp, base, t, n))), eby), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL40.m8(RL43.bsr(c, inp, base, t, n))), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bsr(c, inp, base, t, n)), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), z), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), RL40.m8(RL43.bsr(c, inp, base, t, n)), RL43.bsr(c, inp, base, t, n), r2), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bsr(c, inp, base, t, n)), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), List.append(&2, U32, RL43.bsr(c, inp, base, t, n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.append(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bsr(c, inp, base, t, n)), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), List.append(&2, U32, RL43.bsr(c, inp, base, t, n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)))), RL3.AA(SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bsr(c, inp, base, t, n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)))), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), List.append(&2, U32, RL43.bsr(c, inp, base, t, n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bin(inp, base, n)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), z), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.append(&2, U32, RL43.bsr(c, inp, base, t, n), RL43.bin(inp, U64.add_u32(base, RL43.ssv(t, n)), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), RL43.bin(inp, base, n), eBS), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bin(inp, base, n)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(RL43.ssv(t, n))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), S, Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bin(inp, base, n)), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(RL43.ssv(t, n))), Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(RL43.ssv(t, n))), List.append(&2, U32, SK1.LA(T, RL43.kp(t, n), U32.to_nat(RL43.ssv(t, n))), RL43.bin(inp, base, n)), eD)), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(RL43.ssv(t, n))), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), Nat.add(U32.to_nat(RL43.ssv(t, n)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n))))), S, RL43.DD(List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(RL43.ssv(t, n)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), Nat.add(U32.to_nat(RL43.ssv(t, n)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n))))), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), S, Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), z), Nat.add(U32.to_nat(RL43.ssv(t, n)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)))), U32.to_nat(t), eAS), hJ)))))))))


def SJ_IN.a(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hp: {Arr.AR.perf(18n, T) == True{} : Bool},
    +hJ: {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)) == S : List<&2, U32>},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool},
    +q: Nat, +eq: {U64.to_nat(base) == RL41.dd(q) : Nat}) -> SJ(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, S):
  +eB = RL45.EB(inp, base, n, hB, hI)
  +eB2 = RL45.EB2(inp, base, t, n, hB, hI)
  MKSJ(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, S,
    RL42.NT_PERF(18n, T, RL43.qv(t, n), RL43.kp(t, n), RL43.bsr(Tar.wcap(), inp, base, t, n), hp), SJ_ST(18n, {==}, {==}, Tar.wcap(), RL43.WB18(), T, t, n, base, inp, S, hI, h8, hp, hJ, hN, hB),
    RL43.NW(18n, {==}, Tar.wcap(), inp, base, t, n, hN, RL43.WB18()),
    RL45.HB_IN(inp, base, t, n, hN, hB, hI),
    Nat.add(q, RL43.qv(t, n)), SJ_AL(t, n, base, inp, q, eq, hB, hI),
    RL45.EOFOK(U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, base, t, n, hN, eB, eB2, {==}))

def SJ_IN(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    j: SJ(T, t, n, base, eof, inp, S)) -> SJ(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, S):
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+hN, j3):
              match j3:
                case (+hB, j4):
                  match j4:
                    case (hq, he):
                      match hq:
                        case (+q, +eq):
                          SJ_IN.a(T, t, n, base, eof, inp, S, hI, h8, hp, hJ, hN, hB, q, eq)

# Ready after the refill
# ----------------------

# the window holds 32 KiB past t
def hroom(+t: U32, +n: U32) -> Bool:
  U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32))

# a ready look: at the input's end, or room
def RDYH(e: Bool, +t: U32, +n: U32) -> Type:
  match e:
    case True{}:
      Unit
    case False{}:
      {hroom(t, n) == True{} : Bool}

# 4 + X <= X + 516
def L516(+a: Nat, +X: Nat, +h: {Nat.is_lt(a, 4n+X) == True{} : Bool}) -> {Nat.is_lt(a, Nat.add(X, 516n)) == True{} : Bool}:
  Nt.lt.le(4n+X, a, Nat.add(X, 516n), h, Nt.le.rw(4n+X, Nat.add(X, 4n), Nat.add(X, 516n), Equal.sym(Nat, Nat.add(X, 4n), Nat.add(4n, X), Nt.add.comm(X, 4n)), Nt.add.le.r(X, 4n, 516n, {==})))

# umin(t, n) < 4 + ss
def TSQ(+t: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(Tar.umin(t, n)), 4n+U32.to_nat(RL43.ssv(t, n))) == True{} : Bool}:
  +eS = Equal.sym(Nat, U32.to_nat(RL43.ssv(t, n)), RL41.dd(Pk.q4(U32.to_nat(Tar.umin(t, n)))), RL42.SS_Q(t, n))
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(Tar.umin(t, n)), 4n+U32.to_nat(RL43.ssv(t, n))), Nat.is_lt(U32.to_nat(Tar.umin(t, n)), 4n+RL41.dd(Pk.q4(U32.to_nat(Tar.umin(t, n))))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Tar.umin(t, n)), 4n+z), U32.to_nat(RL43.ssv(t, n)), RL41.dd(Pk.q4(U32.to_nat(Tar.umin(t, n)))), Equal.sym(Nat, RL41.dd(Pk.q4(U32.to_nat(Tar.umin(t, n)))), U32.to_nat(RL43.ssv(t, n)), eS)), RL45.Q4UP(U32.to_nat(Tar.umin(t, n))))

# t < ss + 516 (t < n + 512)
def TSM.b(b: Bool, +t: U32, +n: U32, +hb: {U32.is_lt(t, n) == b : Bool}, +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(t), Nat.add(U32.to_nat(RL43.ssv(t, n)), 516n)) == True{} : Bool}:
  match b:
    case True{}:
      +eU = Equal.cong(Bool, Nat, z => U32.to_nat(Tar.pick(z, t, n)), U32.is_lt(t, n), True{}, hb)
      +h1 = Nt.lt.rw(U32.to_nat(t), U32.to_nat(Tar.umin(t, n)), 4n+U32.to_nat(RL43.ssv(t, n)), Equal.sym(Nat, U32.to_nat(Tar.umin(t, n)), U32.to_nat(t), eU), TSQ(t, n))
      L516(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)), h1)
    case False{}:
      +eU = Equal.cong(Bool, Nat, z => U32.to_nat(Tar.pick(z, t, n)), U32.is_lt(t, n), False{}, hb)
      +h1 = Nt.lt.rw(U32.to_nat(n), U32.to_nat(Tar.umin(t, n)), 4n+U32.to_nat(RL43.ssv(t, n)), Equal.sym(Nat, U32.to_nat(Tar.umin(t, n)), U32.to_nat(n), eU), TSQ(t, n))
      +h2 = Nt.lt.addl(512n, U32.to_nat(n), 4n+U32.to_nat(RL43.ssv(t, n)), h1)
      +h3 = Arr.BP.lt.trans(U32.to_nat(t), 512n+U32.to_nat(n), 516n+U32.to_nat(RL43.ssv(t, n)), ht, h2)
      Nt.lt.sub2(U32.to_nat(t), Nat.add(U32.to_nat(RL43.ssv(t, n)), 516n), 516n+U32.to_nat(RL43.ssv(t, n)), Nt.add.comm(U32.to_nat(RL43.ssv(t, n)), 516n), h3)

# the new look's t is below 516
def TSMALL(+t: U32, +n: U32, +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat((t - RL43.ssv(t, n) : U32)), 516n) == True{} : Bool}:
  +h = TSM.b(U32.is_lt(t, n), t, n, {==}, ht)
  Nt.lt.rw(U32.to_nat((t - RL43.ssv(t, n) : U32)), Nat.sub(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n))), 516n, Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n)), SUBLTK(U32.to_nat(t), U32.to_nat(RL43.ssv(t, n)), 515n, h))

# 516 < Z as Nats, from the words
def W516(+Z: U32, +h: {U32.is_lt(516, Z) == True{} : Bool}) -> {Nat.is_lt(516n, U32.to_nat(Z)) == True{} : Bool}:
  +e1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(516), U32.to_nat(Z)), U32.is_lt(516, Z), True{}, RL38.LTU(516, Z), h)
  Equal.trans(Bool, Nat.is_lt(516n, U32.to_nat(Z)), Nat.is_lt(U32.to_nat(516), U32.to_nat(Z)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(Z)), 516n, U32.to_nat(516), {==}), e1)

# not at the input's end: the window is full (wcap bytes), with 32 KiB past t'
def ROOMA(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +c: U32, +hc: {Nat.is_lt(U32.to_nat(c), Lk.Bd(d)) == True{} : Bool},
    +hk1: {U32.is_lt(32768, c) == True{} : Bool}, +hk2: {U32.is_lt(c, 32768) == False{} : Bool}, +hk3: {U32.is_lt(516, (c - 32768 : U32)) == True{} : Bool},
    +inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(c)) == True{} : Bool},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    +he: {U32.is_lt(RL43.gv(c, inp, base, t, n), RL43.wv(c, t, n)) == False{} : Bool}) -> {hroom((t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)) == True{} : Bool}:
  +eK = RL42.KEEP(n, RL43.ssv(t, n), RL42.SS_N(t, n))
  +hKP = Nt.le.trans(RL43.kp(t, n), U32.to_nat(n), U32.to_nat(c), RL43.SUBLE(U32.to_nat(n), U32.to_nat(RL43.ssv(t, n))), hN)
  +hKV = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(RL43.kv(t, n))), Nat.is_lt(U32.to_nat(c), RL43.kp(t, n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(c), z), U32.to_nat(RL43.kv(t, n)), RL43.kp(t, n), eK), Nt.le.flip(RL43.kp(t, n), U32.to_nat(c), hKP))
  +eW = Arr.BP.U.sub(c, RL43.kv(t, n), hKV)
  +eG = RL43.GV(d, h2, c, inp, base, t, n, hN, hc)
  +hle = RL43.TKLE(RL43.bs0(inp, base, n), U32.to_nat(RL43.wv(c, t, n)))
  +hnlt = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, RL43.bsr(c, inp, base, t, n)), U32.to_nat(RL43.wv(c, t, n))), Nat.is_lt(U32.to_nat(RL43.gv(c, inp, base, t, n)), U32.to_nat(RL43.wv(c, t, n))), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(RL43.wv(c, t, n))), List.length(&2, U32, RL43.bsr(c, inp, base, t, n)), U32.to_nat(RL43.gv(c, inp, base, t, n)), Equal.sym(Nat, U32.to_nat(RL43.gv(c, inp, base, t, n)), List.length(&2, U32, RL43.bsr(c, inp, base, t, n)), eG)),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(RL43.gv(c, inp, base, t, n)), U32.to_nat(RL43.wv(c, t, n))), U32.is_lt(RL43.gv(c, inp, base, t, n), RL43.wv(c, t, n)), False{}, RL38.LTU(RL43.gv(c, inp, base, t, n), RL43.wv(c, t, n)), he))
  +eGW = LEQ(List.length(&2, U32, RL43.bsr(c, inp, base, t, n)), U32.to_nat(RL43.wv(c, t, n)), hle, hnlt)
  +eN2 = Equal.trans(Nat, U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), U32.to_nat(c), RL43.NV(d, h2, c, inp, base, t, n, hN, hc), Equal.trans(Nat, Nat.add(RL43.kp(t, n), List.length(&2, U32, RL43.bsr(c, inp, base, t, n))), Nat.add(RL43.kp(t, n), U32.to_nat(RL43.wv(c, t, n))), U32.to_nat(c), Equal.cong(Nat, Nat, z => Nat.add(RL43.kp(t, n), z), List.length(&2, U32, RL43.bsr(c, inp, base, t, n)), U32.to_nat(RL43.wv(c, t, n)), eGW), Equal.trans(Nat, Nat.add(RL43.kp(t, n), U32.to_nat(RL43.wv(c, t, n))), Nat.add(RL43.kp(t, n), Nat.sub(U32.to_nat(c), U32.to_nat(RL43.kv(t, n)))), U32.to_nat(c), Equal.cong(Nat, Nat, z => Nat.add(RL43.kp(t, n), z), U32.to_nat(RL43.wv(c, t, n)), Nat.sub(U32.to_nat(c), U32.to_nat(RL43.kv(t, n))), eW), Equal.trans(Nat, Nat.add(RL43.kp(t, n), Nat.sub(U32.to_nat(c), U32.to_nat(RL43.kv(t, n)))), Nat.add(RL43.kp(t, n), Nat.sub(U32.to_nat(c), RL43.kp(t, n))), U32.to_nat(c), Equal.cong(Nat, Nat, z => Nat.add(RL43.kp(t, n), Nat.sub(U32.to_nat(c), z)), U32.to_nat(RL43.kv(t, n)), RL43.kp(t, n), eK), RL36.ADDSUB(RL43.kp(t, n), U32.to_nat(c), Nt.le.flip(RL43.kp(t, n), U32.to_nat(c), hKP))))))
  +hAN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(32768), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), Nat.is_lt(U32.to_nat(32768), U32.to_nat(c)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(32768), z), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), U32.to_nat(c), eN2), Equal.trans(Bool, Nat.is_lt(U32.to_nat(32768), U32.to_nat(c)), U32.is_lt(32768, c), True{}, RL38.LTU(32768, c), hk1))
  +hA = Equal.trans(Bool, U32.is_lt(32768, (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), Nat.is_lt(U32.to_nat(32768), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(32768), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), U32.is_lt(32768, (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), RL38.LTU(32768, (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32))), hAN)
  +eZ = Equal.trans(Nat, U32.to_nat(((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), Nat.sub(U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), U32.to_nat(32768)), U32.to_nat((c - 32768 : U32)), Arr.BP.U.sub((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32), 32768, Arr.V.Lt.asym(U32.to_nat(32768), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), hAN)), Equal.trans(Nat, Nat.sub(U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), U32.to_nat(32768)), Nat.sub(U32.to_nat(c), U32.to_nat(32768)), U32.to_nat((c - 32768 : U32)), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(32768)), U32.to_nat((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), U32.to_nat(c), eN2), Equal.sym(Nat, U32.to_nat((c - 32768 : U32)), Nat.sub(U32.to_nat(c), U32.to_nat(32768)), Arr.BP.U.sub(c, 32768, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(32768)), U32.is_lt(c, 32768), False{}, RL38.LTU(c, 32768), hk2)))))
  +h516 = W516((c - 32768 : U32), hk3)
  +htz = Nt.lt.sub2(U32.to_nat((t - RL43.ssv(t, n) : U32)), U32.to_nat(((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), U32.to_nat((c - 32768 : U32)), eZ, Arr.BP.lt.trans(U32.to_nat((t - RL43.ssv(t, n) : U32)), 516n, U32.to_nat((c - 32768 : U32)), TSMALL(t, n, ht), h516))
  +eC = Equal.trans(Bool, U32.is_le((t - RL43.ssv(t, n) : U32), ((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), Bool.not(Nat.is_lt(U32.to_nat(((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), U32.to_nat((t - RL43.ssv(t, n) : U32)))), True{}, Arr.BP.U.le((t - RL43.ssv(t, n) : U32), ((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)),
    Equal.cong(Bool, Bool, c => Bool.not(c), Nat.is_lt(U32.to_nat(((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), U32.to_nat((t - RL43.ssv(t, n) : U32))), False{}, Arr.V.Lt.asym(U32.to_nat((t - RL43.ssv(t, n) : U32)), U32.to_nat(((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), htz)))
  Equal.trans(Bool, hroom((t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), U32.is_le((t - RL43.ssv(t, n) : U32), ((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32)), True{},
    Equal.cong(Bool, Bool, z => (z && U32.is_le((t - RL43.ssv(t, n) : U32), ((RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32) - 32768 : U32))), U32.is_lt(32768, (RL43.kv(t, n) + RL43.gv(c, inp, base, t, n) : U32)), True{}, hA), eC)

def RA.b(b: Bool, +inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    +hb: {U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)) == b : Bool}) -> RDYH(b, (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      ROOMA(18n, {==}, Tar.wcap(), RL43.WB18(), {==}, {==}, {==}, inp, base, t, n, hN, ht, hb)

def RDY_AFTER(+inp: List<&2, U32>, +base: U64.U64, +t: U32, +n: U32,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool}) -> RDYH(U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32)):
  RA.b(U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), inp, base, t, n, hN, ht, {==})

# The step: a look not at the input's end, no room: the refill
# -----------------------------------------------------------

def HSTEP(+f: Nat, +o: U64.U64, +t: U32, +T: Arr.D.BT, +hp: {Arr.AR.perf(18n, T) == True{} : Bool}, +n: U32, +base: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +hr: {hroom(t, n) == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{(t - RL43.ssv(t, n) : U32)}, Arr.AR.toArr(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n)), Tar.CIn{(RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, Tar.WHead{t}, t, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, ip}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{(t - RL43.ssv(t, n) : U32)}, Arr.AR.toArr(RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n)), Tar.CIn{(RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)), ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Equal.cong(Bool, Tar.Mt, z => Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.hd_go(False{}, z, Arr.AR.toArr(T), t, n, Tar.CIn{n, base, False{}, ip}, f, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), hroom(t, n), False{}, hr), RL47.STEP18q(f, o, Tar.WHead{t}, t, T, hp, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, hN))

# Any look at fuel 1 + f2 (a park at f = 0), any oracle
# -----------------------------------------------------

def PARKq(+o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {U64.is_zero(o) == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  %Equal.sym(Bool, U64.is_zero(o), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.park_win(_, o, W, a, src, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}
  {==}

def RDYq(+f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, c => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
    Sigma<&1, &1, {Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
      e => {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}>>>>

def READYq(f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {RL28.kz(f, o) == False{} : Bool}) -> RDYq(f, o, W, a, src, x, v, os, ps, inp, out, th, tr, ms, log):
  match f:
    case 1n+(+q):
      (0n, (q, (o, ({==}, Nt.lt.succ(RL29.lw(1n+q, o), 1n+RL29.lw(1n+q, o), Nt.lt.self2(RL29.lw(1n+q, o)))))))
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      +X = Tar.xinner(o2)
      +O2 = U64.to_nat(o2)
      +eq = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
        Tar.m_turn(Tar.pl_go(X, o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
        Tar.m_turn(Tar.pl_go(1n+RL34.pf(X), o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
        PARKq(o, W, a, src, x, v, os, ps, inp, out, th, tr, ms, log, hz),
        Equal.cong(Nat, Tar.Mt, k => Tar.m_turn(Tar.pl_go(k, o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), X, 1n+RL34.pf(X), RL34.FS(X, RL34.XNZ(o2))))
      +bd = Equal.trans(Bool, Nat.is_lt(U64.to_nat(o), 3n+Nat.add(RL34.pf(X), O2)), Nat.is_lt(1n+O2, 3n+Nat.add(RL34.pf(X), O2)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 3n+Nat.add(RL34.pf(X), O2)), U64.to_nat(o), 1n+O2, T2.YE(o, hz)),
        Nt.lt.succ(O2, 1n+Nat.add(RL34.pf(X), O2), Nt.le.addl(RL34.pf(X), O2)))
      (1n, (RL34.pf(X), (o2, (eq, bd))))

# HEAD: the header look made ready
# --------------------------------

def HDT(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(f2, o, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}, e =>
  Sigma<&1, &1, SJ(T2, t2, n2, base2, eof2, inp, S), j =>
  Sigma<&1, &1, RDYH(eof2, t2, n2), r =>
  {Nat.is_lt(f, 1n+f2) == True{} : Bool}>>>>>>>>>>

def MKHDT(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>, +C: Nat, +f2: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, eof2: Bool,
    +e: {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(f2, o, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    j: SJ(T2, t2, n2, base2, eof2, inp, S), r: RDYH(eof2, t2, n2), +hf: {Nat.is_lt(f, 1n+f2) == True{} : Bool}) -> HDT(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, S):
  (C, (f2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (r, hf))))))))))

def HEAD.r(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>, r: Bool, +hr: {hroom(t, n) == r : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    j: SJ(T, t, n, base, False{}, inp, S)) -> HDT(f, o, T, t, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S):
  match r:
    case True{}:
      MKHDT(f, o, T, t, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, 0n, 1n+f, T, t, n, base, False{}, {==}, j, hr, Nt.lt.succ(f, 1n+f, Nt.lt.self(f)))
    case False{}:
      match j:
        case (+hp, j1):
          match j1:
            case (+hJ, j2):
              match j2:
                case (+hN, j3):
                  match j3:
                    case (+hB, j4):
                      match j4:
                        case (hq, he):
                          match hq:
                            case (+q, +eq):
                              MKHDT(f, o, T, t, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, 1n, f, RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)),
                                HSTEP(f, o, t, T, hp, n, base, ip, x, v, os, ps, inp, out, th, tr, ms, log, hN, hr),
                                SJ_IN.a(T, t, n, base, False{}, inp, S, hI, h8, hp, hJ, hN, hB, q, eq),
                                RDY_AFTER(inp, base, t, n, hN, ht),
                                Nt.lt.self(f))

def HEAD(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    j: SJ(T, t, n, base, eof, inp, S)) -> HDT(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, S):
  match eof:
    case True{}:
      MKHDT(f, o, T, t, n, base, True{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, 0n, 1n+f, T, t, n, base, True{}, {==}, j, Unit{}, Nt.lt.succ(f, 1n+f, Nt.lt.self(f)))
    case False{}:
      HEAD.r(f, o, T, t, n, base, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, hroom(t, n), {==}, hI, h8, ht, j)

