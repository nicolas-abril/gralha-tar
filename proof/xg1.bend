# bridge-xgz, layer 1: the gzip reader's shown window as rl48's SJ over the
# DECOMPRESSED stream D. Oracle-free, no reader internals: the facts come
# from gzip-frame's sched.bend shows (law source_complete_any) at a reached
# state v whose request (gzr1 ga) is the window GWin{toArr T, n, eof, gs}.
#   wbs(T, n): the drive's read of the window (reverse of ap's rbm) is
#     sk1's LA(T, n, 0) (WBL); BL.len of it is n (WLN).
#   wf(D, T, n, eof, b): the window holds D from b on: LA(T, n, 0) ++
#     bin(D, b, n) == drop(D, b) (bin: what is not shown yet), b + n <= |D|,
#     at eof nothing past it (rl45 eofok), and not at eof the window is full
#     (out_lim() - 258 < n: RFull; NFL65 gives 65539 < n from it).
#   WINS: ga(v) == GWin{toArr T, n, eof, gs} and shows(D, v, b, out_lim()) give wf
#     (RFull: eof False; RDone: eof True, b + n == |D|; held damage, RGo,
#     RIn: shows is False or ga is no window).
#   GSJ: wf, with the window perfect (18) and n <= wcap (WSZ, the library
#     need: not in source_complete_any's statement) and b a multiple of 4,
#     is SJ(T, t, n, b, eof, D, drop(D, b + t)) for any t.
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./ap.bend as AP
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl38.bend as RL38
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./gzr1.bend as R1
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/deflate/window.bend as W
import ../../bend2-libs/deflate/deflate.bend as Df
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Lists
# -----

def LEQ(xs: List<&2, U32>, ys: List<&2, U32>, +h: {Dr.leq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +yt}:
          Arr.C1.Bool.clash.ft({[] == Con{y, yt} : List<&2, U32>}, h)
    case Con{+x, +xt}:
      match ys:
        case Nil{}:
          Arr.C1.Bool.clash.ft({Con{x, xt} == [] : List<&2, U32>}, h)
        case Con{+y, +yt}:
          +e1 = Nt.ueq(x, y, Arr.BP.and.l(U32.is_eq(x, y), Dr.leq(xt, yt), h))
          +e2 = LEQ(xt, yt, Arr.BP.and.r(U32.is_eq(x, y), Dr.leq(xt, yt), h))
          Equal.trans(List<&2, U32>, Con{x, xt}, Con{y, xt}, Con{y, yt},
            Equal.cong(U32, List<&2, U32>, z => Con{z, xt}, x, y, e1),
            Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{y, z}, xt, yt, e2))

def RVU(xs: List<&2, U32>, +acc: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, acc) == Lk.rev_onto(xs, acc) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RVU(t, Con{h, acc})

def RR(a: List<&2, U32>, +b: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(a, b), []) == Lk.rev_onto(b, a) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RR(t, Con{h, b})

# a positive take of drop(xs, a) ends within xs
def BTKP(xs: List<&2, U32>, a: Nat, +K: Nat, +hp: {Nat.is_lt(0n, List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, xs, a), K))) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(a, List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, xs, a), K))), 1n+List.length(&2, U32, xs)) == True{} : Bool}:
  match xs a:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+p, List.length(&2, U32, List.take(&2, U32, List.drop(&2, U32, [], 1n+p), K))), 1n) == True{} : Bool}, hp)
    case Con{x, t} 0n:
      RL45.TKLEN(x <> t, K)
    case Con{x, t} 1n+p:
      BTKP(t, p, K, hp)

# a == |xs|: nothing is left after a
def DEQ(xs: List<&2, U32>, a: Nat, +h: {Nat.is_eq(a, List.length(&2, U32, xs)) == True{} : Bool}) -> {List.drop(&2, U32, xs, a) == [] : List<&2, U32>}:
  match xs a:
    case Nil{} a:
      {==}
    case Con{x, t} 0n:
      Arr.C1.Bool.clash.ft({List.drop(&2, U32, Con{x, t}, 0n) == [] : List<&2, U32>}, h)
    case Con{x, t} 1n+p:
      DEQ(t, p, h)

def EQLT(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      EQLT(p, q, h)

# BL.len counts below 2^32
def LEN(xs: List<&2, U32>, +a: U32, +A: Nat, +ha: {U32.to_nat(a) == A : Nat}, +U: Nat, +eU: {U == Arr.C4.Nat.up(32n, 1n) : Nat}, +h: {Nat.is_lt(Nat.add(Pk.lenn(xs), A), U) == True{} : Bool}) -> {U32.to_nat(BL.len_go(xs, a)) == Nat.add(Pk.lenn(xs), A) : Nat}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      +e = Arr.C4.Nat.add_succ(Pk.lenn(t), A)
      +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Pk.lenn(t), 1n+A), U), Nat.is_lt(1n+Nat.add(Pk.lenn(t), A), U), True{}, Equal.cong(Nat, Bool, v => Nat.is_lt(v, U), Nat.add(Pk.lenn(t), 1n+A), 1n+Nat.add(Pk.lenn(t), A), e), h)
      +h1 = Nt.to32(1n+A, U, eU, Nt.lelt(1n+A, Nat.add(Pk.lenn(t), 1n+A), U, Nt.le.addl(Pk.lenn(t), 1n+A), h2))
      Equal.trans(Nat, U32.to_nat(BL.len_go(t, (a + 1 : U32))), Nat.add(Pk.lenn(t), 1n+A), 1n+Nat.add(Pk.lenn(t), A), LEN(t, (a + 1 : U32), 1n+A, Nt.succ.gen(a, A, ha, h1), U, eU, h2), e)

def LLA(+t: Arr.D.BT, k: Nat, +P: Nat) -> {Pk.lenn(SK1.LA(t, k, P)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(SK1.LA(t, p, 1n+P)), p, LLA(t, p, 1n+P))

# The window as the drive reads it
# --------------------------------

def wbs(+t: Arr.D.BT, +n: U32) -> List<&2, U32>:
  List.reverse(&2, U32, AP.rbm(t, U32.to_nat(n), [], 0))

def rbo(r: Tar.Rb) -> List<&2, U32>:
  match r:
    case Tar.Rb{a, out}:
      out

def WBL(+t: Arr.D.BT, +n: U32) -> {wbs(t, n) == SK1.LA(t, U32.to_nat(n), 0n) : List<&2, U32>}:
  -L = List<&2, U32>
  +N = U32.to_nat(n)
  +LA = SK1.LA(t, N, 0n)
  +e1 = Equal.trans(L, AP.rbm(t, N, [], 0), rbo(Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0)), Lk.rev_onto(LA, []),
    Equal.cong(Tar.Rb, L, r => rbo(r), Tar.Rb{Arr.AR.toArr(t), AP.rbm(t, N, [], 0)}, Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0), Equal.sym(Tar.Rb, Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.Rb{Arr.AR.toArr(t), AP.rbm(t, N, [], 0)}, AP.RBP(t, N, [], 0))),
    Equal.cong(Tar.Rb, L, r => rbo(r), Tar.rb_go(N, Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(LA, [])}, SK1.RBG(t, N, 0n, [], 0, {==}, SK1.add0l(N, Arr.C4.Nat.up(32n, 1n), Nt.u.val(n)))))
  Equal.trans(L, List.reverse.go(&2, U32, AP.rbm(t, N, [], 0), []), Lk.rev_onto(AP.rbm(t, N, [], 0), []), LA, RVU(AP.rbm(t, N, [], 0), []),
    Equal.trans(L, Lk.rev_onto(AP.rbm(t, N, [], 0), []), Lk.rev_onto(Lk.rev_onto(LA, []), []), LA,
      Equal.cong(L, L, z => Lk.rev_onto(z, []), AP.rbm(t, N, [], 0), Lk.rev_onto(LA, []), e1), RR(LA, [])))

def WLN(+t: Arr.D.BT, +n: U32) -> {U32.to_nat(BL.len(wbs(t, n))) == U32.to_nat(n) : Nat}:
  -L = List<&2, U32>
  +W = wbs(t, n)
  +eL = Equal.trans(Nat, Pk.lenn(W), Pk.lenn(SK1.LA(t, U32.to_nat(n), 0n)), U32.to_nat(n), Equal.cong(L, Nat, z => Pk.lenn(z), W, SK1.LA(t, U32.to_nat(n), 0n), WBL(t, n)), LLA(t, U32.to_nat(n), 0n))
  +eA = Equal.trans(Nat, Nat.add(Pk.lenn(W), 0n), Pk.lenn(W), U32.to_nat(n), Arr.C4.Nat.add_zero(Pk.lenn(W)), eL)
  +hb = Nt.lt.rw(Nat.add(Pk.lenn(W), 0n), U32.to_nat(n), Arr.C4.Nat.up(32n, 1n), eA, Nt.u.val(n))
  Equal.trans(Nat, U32.to_nat(BL.len(W)), Nat.add(Pk.lenn(W), 0n), U32.to_nat(n), LEN(W, 0, 0n, {==}, Arr.C4.Nat.up(32n, 1n), {==}, hb), eA)

# the drive's read of toArr(t) is wbs
def GBW(+t: Arr.D.BT, +n: U32) -> {Sc.gb_list(Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0)) == wbs(t, n) : List<&2, U32>}:
  Equal.cong(Dr.Gb, List<&2, U32>, g => Sc.gb_list(g), Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), AP.rbm(t, U32.to_nat(n), [], 0)}, AP.GBP(t, U32.to_nat(n), [], 0))

# The window facts
# ----------------

def nfl(e: Bool, +n: U32) -> Type:
  match e:
    case True{}:
      Unit
    case False{}:
      {U32.is_lt((Rr.out_lim() - 258 : U32), n) == True{} : Bool}

# a window not at the end holds more than 65539 bytes (U32 words compared:
# 65539 < out_lim() - 258, no Nat literal expanded)
def NFL65(+n: U32, +h: {U32.is_lt((Rr.out_lim() - 258 : U32), n) == True{} : Bool}) -> {U32.is_lt(65539, n) == True{} : Bool}:
  +X = (Rr.out_lim() - 258 : U32)
  +h1 = Nt.u.lt(65539, X, {==})
  +h2 = Nt.u.lt(X, n, h)
  Equal.trans(Bool, U32.is_lt(65539, n), Nat.is_lt(U32.to_nat(65539), U32.to_nat(n)), True{}, Arr.AR.u32.lt(65539, n), Arr.BP.lt.trans(U32.to_nat(65539), U32.to_nat(X), U32.to_nat(n), h1, h2))

def wf(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +eof: Bool, +b: U64.U64) -> Type:
  Sigma<&1, &1, {List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)) == List.drop(&2, U32, D, U64.to_nat(b)) : List<&2, U32>}, hW =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(U64.to_nat(b), U32.to_nat(n)), 1n+List.length(&2, U32, D)) == True{} : Bool}, hB =>
  Sigma<&1, &1, RL45.eofok(eof, RL43.bin(D, b, n)), he =>
  nfl(eof, n)>>>

# the window is take(drop(D, b), n)
def WT(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, +hw: {Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}) == True{} : Bool})
    -> {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, D, U64.to_nat(b)), U32.to_nat(n)) : List<&2, U32>}:
  -L = List<&2, U32>
  +Y = List.drop(&2, U32, D, U64.to_nat(b))
  +e1 = LEQ(wbs(T, n), List.take(&2, U32, Y, U32.to_nat(BL.len(wbs(T, n)))), hw)
  Equal.trans(L, SK1.LA(T, U32.to_nat(n), 0n), wbs(T, n), List.take(&2, U32, Y, U32.to_nat(n)), Equal.sym(L, wbs(T, n), SK1.LA(T, U32.to_nat(n), 0n), WBL(T, n)),
    Equal.trans(L, wbs(T, n), List.take(&2, U32, Y, U32.to_nat(BL.len(wbs(T, n)))), List.take(&2, U32, Y, U32.to_nat(n)), e1, Equal.cong(Nat, L, k => List.take(&2, U32, Y, k), U32.to_nat(BL.len(wbs(T, n))), U32.to_nat(n), WLN(T, n))))

# LA ++ bin == drop(D, b)
def WJN(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, +hw: {Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}) == True{} : Bool})
    -> {List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)) == List.drop(&2, U32, D, U64.to_nat(b)) : List<&2, U32>}:
  -L = List<&2, U32>
  +B = U64.to_nat(b)
  +N = U32.to_nat(n)
  +Y = List.drop(&2, U32, D, B)
  +LA = SK1.LA(T, N, 0n)
  +eT = WT(D, T, n, b, hw)
  +eK = Equal.trans(Nat, List.length(&2, U32, List.take(&2, U32, Y, N)), List.length(&2, U32, LA), N, Equal.cong(L, Nat, z => List.length(&2, U32, z), List.take(&2, U32, Y, N), LA, Equal.sym(L, LA, List.take(&2, U32, Y, N), eT)), RL42.LA_LEN(T, N, 0n))
  +e1 = Equal.cong(L, L, z => List.append(&2, U32, z, List.drop(&2, U32, D, Nat.add(B, N))), LA, List.take(&2, U32, Y, N), eT)
  +e2 = Equal.cong(L, L, z => List.append(&2, U32, List.take(&2, U32, Y, N), z), List.drop(&2, U32, D, Nat.add(B, N)), List.drop(&2, U32, Y, N), Equal.sym(L, List.drop(&2, U32, Y, N), List.drop(&2, U32, D, Nat.add(B, N)), RL43.DD(D, B, N)))
  +e3 = Equal.cong(Nat, L, k => List.append(&2, U32, List.take(&2, U32, Y, N), List.drop(&2, U32, Y, k)), N, List.length(&2, U32, List.take(&2, U32, Y, N)), Equal.sym(Nat, List.length(&2, U32, List.take(&2, U32, Y, N)), N, eK))
  Equal.trans(L, List.append(&2, U32, LA, List.drop(&2, U32, D, Nat.add(B, N))), List.append(&2, U32, List.take(&2, U32, Y, N), List.drop(&2, U32, D, Nat.add(B, N))), Y, e1,
    Equal.trans(L, List.append(&2, U32, List.take(&2, U32, Y, N), List.drop(&2, U32, D, Nat.add(B, N))), List.append(&2, U32, List.take(&2, U32, Y, N), List.drop(&2, U32, Y, N)), Y, e2,
      Equal.trans(L, List.append(&2, U32, List.take(&2, U32, Y, N), List.drop(&2, U32, Y, N)), List.append(&2, U32, List.take(&2, U32, Y, N), List.drop(&2, U32, Y, List.length(&2, U32, List.take(&2, U32, Y, N)))), Y, e3, RL43.TDL(Y, N))))

# a full window: b + n <= |D| (n > 0)
def WBF(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, +hw: {Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}) == True{} : Bool}, +hl: {U32.is_lt((Rr.out_lim() - 258 : U32), n) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U64.to_nat(b), U32.to_nat(n)), 1n+List.length(&2, U32, D)) == True{} : Bool}:
  -L = List<&2, U32>
  +B = U64.to_nat(b)
  +N = U32.to_nat(n)
  +Y = List.drop(&2, U32, D, B)
  +LA = SK1.LA(T, N, 0n)
  +eT = WT(D, T, n, b, hw)
  +eK = Equal.trans(Nat, List.length(&2, U32, List.take(&2, U32, Y, N)), List.length(&2, U32, LA), N, Equal.cong(L, Nat, z => List.length(&2, U32, z), List.take(&2, U32, Y, N), LA, Equal.sym(L, LA, List.take(&2, U32, Y, N), eT)), RL42.LA_LEN(T, N, 0n))
  +X = (Rr.out_lim() - 258 : U32)
  +h65 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(X), N), U32.is_lt(X, n), True{}, RL38.LTU(X, n), hl)
  +hp = Nt.lelt(0n, U32.to_nat(X), N, {==}, h65)
  +hp2 = Equal.trans(Bool, Nat.is_lt(0n, List.length(&2, U32, List.take(&2, U32, Y, N))), Nat.is_lt(0n, N), True{}, Equal.cong(Nat, Bool, k => Nat.is_lt(0n, k), List.length(&2, U32, List.take(&2, U32, Y, N)), N, eK), hp)
  Nt.lt.rw(Nat.add(B, N), Nat.add(B, List.length(&2, U32, List.take(&2, U32, Y, N))), 1n+List.length(&2, U32, D), Equal.cong(Nat, Nat, k => Nat.add(B, k), N, List.length(&2, U32, List.take(&2, U32, Y, N)), Equal.sym(Nat, List.length(&2, U32, List.take(&2, U32, Y, N)), N, eK)), BTKP(D, B, N, hp2))

def WFULL(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, +hw: {Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}) == True{} : Bool}, +hl: {U32.is_lt((Rr.out_lim() - 258 : U32), n) == True{} : Bool}) -> wf(D, T, n, False{}, b):
  (WJN(D, T, n, b, hw), (WBF(D, T, n, b, hw, hl), (Unit{}, hl)))

def WDONE(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, +hw: {Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}) == True{} : Bool},
    +he: {Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(wbs(T, n)))), List.length(&2, U32, D)) == True{} : Bool}) -> wf(D, T, n, True{}, b):
  +B = U64.to_nat(b)
  +N = U32.to_nat(n)
  +he2 = Equal.trans(Bool, Nat.is_eq(Nat.add(B, N), List.length(&2, U32, D)), Nat.is_eq(Nat.add(B, U32.to_nat(BL.len(wbs(T, n)))), List.length(&2, U32, D)), True{},
    Equal.cong(Nat, Bool, k => Nat.is_eq(Nat.add(B, k), List.length(&2, U32, D)), N, U32.to_nat(BL.len(wbs(T, n))), Equal.sym(Nat, U32.to_nat(BL.len(wbs(T, n))), N, WLN(T, n))), he)
  (WJN(D, T, n, b, hw), (EQLT(Nat.add(B, N), List.length(&2, U32, D), he2), (DEQ(D, Nat.add(B, N), he2), Unit{})))

# shows at RFull / RDone, for a window array a of p bytes
def fsf(+D: List<&2, U32>, +b: U64.U64, a: Array<U32>, +p: U32) -> Bool:
  Bool.and(Dr.win_ok(D, Dr.Wv{b, Sc.gb_list(Dr.get_bytes(U32.to_nat(p), Dr.Gb{a, []}, 0))}), U32.is_lt((Rr.out_lim() - 258 : U32), p))

def fsd(+D: List<&2, U32>, +b: U64.U64, a: Array<U32>, +p: U32) -> Bool:
  +bs = Sc.gb_list(Dr.get_bytes(U32.to_nat(p), Dr.Gb{a, []}, 0))
  Bool.and(Dr.win_ok(D, Dr.Wv{b, bs}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(bs))), List.length(&2, U32, D)))

def SF(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, -a: Array<U32>, +p: U32, +ea: {a == Arr.AR.toArr(T) : Array<U32>}, +ep: {p == n : U32}, +sh: {fsf(D, b, a, p) == True{} : Bool}) -> wf(D, T, n, False{}, b):
  +e1 = Equal.trans(Bool, fsf(D, b, Arr.AR.toArr(T), n), fsf(D, b, a, n), True{}, Equal.cong(Array<U32>, Bool, x => fsf(D, b, x, n), Arr.AR.toArr(T), a, Equal.sym(Array<U32>, a, Arr.AR.toArr(T), ea)),
    Equal.trans(Bool, fsf(D, b, a, n), fsf(D, b, a, p), True{}, Equal.cong(U32, Bool, x => fsf(D, b, a, x), n, p, Equal.sym(U32, p, n, ep)), sh))
  +e2 = Equal.trans(Bool, Bool.and(Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}), U32.is_lt((Rr.out_lim() - 258 : U32), n)), fsf(D, b, Arr.AR.toArr(T), n), True{},
    Equal.cong(List<&2, U32>, Bool, x => Bool.and(Dr.win_ok(D, Dr.Wv{b, x}), U32.is_lt((Rr.out_lim() - 258 : U32), n)), wbs(T, n), Sc.gb_list(Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(T), []}, 0)), Equal.sym(List<&2, U32>, Sc.gb_list(Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(T), []}, 0)), wbs(T, n), GBW(T, n))), e1)
  WFULL(D, T, n, b, Arr.BP.and.l(Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}), U32.is_lt((Rr.out_lim() - 258 : U32), n), e2), Arr.BP.and.r(Dr.win_ok(D, Dr.Wv{b, wbs(T, n)}), U32.is_lt((Rr.out_lim() - 258 : U32), n), e2))

def SD(+D: List<&2, U32>, +T: Arr.D.BT, +n: U32, +b: U64.U64, -a: Array<U32>, +p: U32, +ea: {a == Arr.AR.toArr(T) : Array<U32>}, +ep: {p == n : U32}, +sh: {fsd(D, b, a, p) == True{} : Bool}) -> wf(D, T, n, True{}, b):
  +e1 = Equal.trans(Bool, fsd(D, b, Arr.AR.toArr(T), n), fsd(D, b, a, n), True{}, Equal.cong(Array<U32>, Bool, x => fsd(D, b, x, n), Arr.AR.toArr(T), a, Equal.sym(Array<U32>, a, Arr.AR.toArr(T), ea)),
    Equal.trans(Bool, fsd(D, b, a, n), fsd(D, b, a, p), True{}, Equal.cong(U32, Bool, x => fsd(D, b, a, x), n, p, Equal.sym(U32, p, n, ep)), sh))
  +W = wbs(T, n)
  +e2 = Equal.trans(Bool, Bool.and(Dr.win_ok(D, Dr.Wv{b, W}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(W))), List.length(&2, U32, D))), fsd(D, b, Arr.AR.toArr(T), n), True{},
    Equal.cong(List<&2, U32>, Bool, x => Bool.and(Dr.win_ok(D, Dr.Wv{b, x}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(x))), List.length(&2, U32, D))), W, Sc.gb_list(Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(T), []}, 0)), Equal.sym(List<&2, U32>, Sc.gb_list(Dr.get_bytes(U32.to_nat(n), Dr.Gb{Arr.AR.toArr(T), []}, 0)), W, GBW(T, n))), e1)
  WDONE(D, T, n, b, Arr.BP.and.l(Dr.win_ok(D, Dr.Wv{b, W}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(W))), List.length(&2, U32, D)), e2), Arr.BP.and.r(Dr.win_ok(D, Dr.Wv{b, W}), Nat.is_eq(Nat.add(U64.to_nat(b), U32.to_nat(BL.len(W))), List.length(&2, U32, D)), e2))

# projections of a window request
def gwa(q: Rr.Gq) -> Array<U32>:
  match q:
    case Rr.GWin{a, n, eof, s}:
      a
    case _:
      Array.new(U32, 0n, 0)

def gwn(q: Rr.Gq) -> U32:
  match q:
    case Rr.GWin{a, n, eof, s}:
      n
    case _:
      0

def gwe(q: Rr.Gq) -> Bool:
  match q:
    case Rr.GWin{a, n, eof, s}:
      eof
    case _:
      False{}

# A shown window holds D
# ---------------------

def WINS(+D: List<&2, U32>, v: Sc.Sv, +T: Arr.D.BT, +n: U32, eof: Bool, -gs: Rr.Gs, +b: U64.U64,
    +hh: {R1.ga(v) == Rr.GWin{Arr.AR.toArr(T), n, eof, gs} : Rr.Gq}, +sh: {Sc.shows(D, v, b, Rr.out_lim()) == True{} : Bool}) -> wf(D, T, n, eof, b):
  match v:
    case Sc.Sv{r, +g}:
      match r:
        case Rr.Rd{z0, crc, cnt, total, from, at, eof0, st}:
          match z0:
            case W.Wz{br, out0, pos, ph, last}:
              match br:
                case Df.Br{a0, bp, nn, buf, bc}:
                  match st:
                    case Rr.RFull{}:
                      +ea = Equal.cong(Rr.Gq, Array<U32>, q => gwa(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RFull{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh)
                      +ep = Equal.cong(Rr.Gq, U32, q => gwn(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RFull{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh)
                      +ee = Equal.cong(Rr.Gq, Bool, q => gwe(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RFull{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh)
                      %ee : wf(D, T, n, _, b)
                      SF(D, T, n, b, out0, pos, ea, ep, sh)
                    case Rr.RDone{}:
                      +ea = Equal.cong(Rr.Gq, Array<U32>, q => gwa(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RDone{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh)
                      +ep = Equal.cong(Rr.Gq, U32, q => gwn(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RDone{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh)
                      +ee = Equal.cong(Rr.Gq, Bool, q => gwe(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RDone{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh)
                      %ee : wf(D, T, n, _, b)
                      SD(D, T, n, b, out0, pos, ea, ep, sh)
                    case Rr.RGo{}:
                      Arr.C1.Bool.clash.ft(wf(D, T, n, eof, b), Equal.cong(Rr.Gq, Bool, q => R1.isw(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RGo{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh))
                    case Rr.RIn{}:
                      Arr.C1.Bool.clash.ft(wf(D, T, n, eof, b), Equal.cong(Rr.Gq, Bool, q => R1.isw(q), R1.ga(Sc.Sv{Rr.Rd{W.Wz{Df.Br{a0, bp, nn, buf, bc}, out0, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RIn{}}, g}), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, hh))
                    case Rr.RBadCrc{}:
                      Arr.C1.Bool.clash.ft(wf(D, T, n, eof, b), sh)
                    case Rr.RBadSize{}:
                      Arr.C1.Bool.clash.ft(wf(D, T, n, eof, b), sh)
                    case Rr.RBadData{}:
                      Arr.C1.Bool.clash.ft(wf(D, T, n, eof, b), sh)

# The window as SJ
# ----------------

# the window perfect and at most wcap bytes: what source_complete_any does
# not state (the library need), for the window's tree
def wsz(+T: Arr.D.BT, +n: U32) -> Type:
  Sigma<&1, &1, {Arr.AR.perf(18n, T) == True{} : Bool}, hp =>
  {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}>

def GSJ(+D: List<&2, U32>, +T: Arr.D.BT, +t: U32, +n: U32, +eof: Bool, +b: U64.U64, w: wf(D, T, n, eof, b), z: wsz(T, n), +q: Nat, +eq: {U64.to_nat(b) == RL41.dd(q) : Nat})
    -> RL48.SJ(T, t, n, b, eof, D, List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t)))):
  match w:
    case (+hW, w1):
      match w1:
        case (+hB, w2):
          match w2:
            case (he, hn):
              match z:
                case (+hp, +hN):
                  -L = List<&2, U32>
                  +B = U64.to_nat(b)
                  +hJ = Equal.trans(L, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)), U32.to_nat(t)), List.drop(&2, U32, List.drop(&2, U32, D, B), U32.to_nat(t)), List.drop(&2, U32, D, Nat.add(B, U32.to_nat(t))),
                    Equal.cong(L, L, x => List.drop(&2, U32, x, U32.to_nat(t)), List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(D, b, n)), List.drop(&2, U32, D, B), hW),
                    RL43.DD(D, B, U32.to_nat(t)))
                  RL48.MKSJ(T, t, n, b, eof, D, List.drop(&2, U32, D, Nat.add(B, U32.to_nat(t))), hp, hJ, hN, hB, q, eq, he)
