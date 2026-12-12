# bridge-xfile, layer 1: a file's window (core.bend refill's CFile case) at
# list and array level. Oracle-free. A file window is filled anew from the
# file: wb_go(bs, a, 0) writes the bytes read from byte 0 of the array (no
# word move, unlike the standard input's).
#   fw:     the window's first N bytes are the file's bytes from b:
#           LA(T, N, 0) == take(drop(B, b), N) ("faithful"; the data writes
#           leave T alone, so it holds until the next refill).
#   FW_RW:  a faithful window, from TT <= N: rw-tail ++ the file past the
#           window == the file from b + TT (the stream invariant of rl38/
#           rl43 at any t, with the file as the source).
#   FW_NEW: the refill's window MS(take(drop(B, b), K), d, T, 0) is faithful
#           for K bytes (K <= |drop(B, b)|, K < Bd(d), m8(B) == B).
#   ARR0:   wb_go(bs, toArr(T), 0) == toArr(MS(bs, d, T, 0)) (rl40 WBGO at 0).
#   DNIL:   |B| <= k: drop(B, k) == [] (the end of the file).
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rl3.bend as RL3
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk

# Lists
# -----

# a take, then the drop of as many, is the list
def TD(xs: List<&2, U32>, k: Nat) -> {List.append(&2, U32, List.take(&2, U32, xs, k), List.drop(&2, U32, xs, k)) == xs : List<&2, U32>}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{+h, t} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, List.append(&2, U32, List.take(&2, U32, t, p), List.drop(&2, U32, t, p)), t, TD(t, p))

def D0(ys: List<&2, U32>) -> {List.drop(&2, U32, ys, 0n) == ys : List<&2, U32>}:
  match ys:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

# dropping a prefix's length drops the prefix
def DA(X: List<&2, U32>, +Y: List<&2, U32>) -> {List.drop(&2, U32, List.append(&2, U32, X, Y), List.length(&2, U32, X)) == Y : List<&2, U32>}:
  match X:
    case Nil{}:
      D0(Y)
    case Con{x, xs}:
      DA(xs, Y)

# a take of at most the length has that length
def LTK(xs: List<&2, U32>, k: Nat, h: {Nat.is_lt(List.length(&2, U32, xs), k) == False{} : Bool}) -> {List.length(&2, U32, List.take(&2, U32, xs, k)) == k : Nat}:
  match xs k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      Arr.C1.Bool.clash.tf({0n == 1n+p : Nat}, h)
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.take(&2, U32, t, p)), p, LTK(t, p, h))

def LDR(xs: List<&2, U32>, b: Nat) -> {List.length(&2, U32, List.drop(&2, U32, xs, b)) == Nat.sub(List.length(&2, U32, xs), b) : Nat}:
  match xs b:
    case Nil{} b:
      {==}
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+p:
      LDR(t, p)

# nothing is left past the end
def DNIL(xs: List<&2, U32>, k: Nat, h: {Nat.is_lt(k, List.length(&2, U32, xs)) == False{} : Bool}) -> {List.drop(&2, U32, xs, k) == [] : List<&2, U32>}:
  match xs k:
    case Nil{} k:
      {==}
    case Con{x, t} 0n:
      Arr.C1.Bool.clash.tf({List.drop(&2, U32, Con{x, t}, 0n) == [] : List<&2, U32>}, h)
    case Con{x, t} 1n+p:
      DNIL(t, p, h)

# The faithful window
# -------------------

def fw(+T: Arr.D.BT, +N: Nat, +b: Nat, +B: List<&2, U32>) -> Type:
  {SK1.LA(T, N, 0n) == List.take(&2, U32, List.drop(&2, U32, B, b), N) : List<&2, U32>}

def FW_RW(+T: Arr.D.BT, +N: Nat, +TT: Nat, +b: Nat, +B: List<&2, U32>,
    +h: {SK1.LA(T, N, 0n) == List.take(&2, U32, List.drop(&2, U32, B, b), N) : List<&2, U32>},
    +ht: {Nat.is_lt(N, TT) == False{} : Bool})
    -> {List.append(&2, U32, SK1.LA(T, Nat.sub(N, TT), TT), List.drop(&2, U32, B, Nat.add(b, N))) == List.drop(&2, U32, B, Nat.add(b, TT)) : List<&2, U32>}:
  +Z = SK1.LA(T, TT, 0n)
  +X = SK1.LA(T, Nat.sub(N, TT), TT)
  +Dn = List.drop(&2, U32, B, Nat.add(b, N))
  +Db = List.drop(&2, U32, B, b)
  +LN = SK1.LA(T, N, 0n)
  +eN = RL36.ADDSUB(TT, N, ht)
  +s1 = RL37.LA_SPLIT(T, TT, Nat.sub(N, TT), 0n)
  +s2 = Equal.cong(Nat, List<&2, U32>, z => List.append(&2, U32, Z, SK1.LA(T, Nat.sub(N, TT), z)), Nat.add(TT, 0n), TT, Arr.C4.Nat.add_zero(TT))
  +e1 = Equal.trans(List<&2, U32>, LN, SK1.LA(T, Nat.add(TT, Nat.sub(N, TT)), 0n), List.append(&2, U32, Z, X),
    Equal.cong(Nat, List<&2, U32>, z => SK1.LA(T, z, 0n), N, Nat.add(TT, Nat.sub(N, TT)), Equal.sym(Nat, Nat.add(TT, Nat.sub(N, TT)), N, eN)),
    Equal.trans(List<&2, U32>, SK1.LA(T, Nat.add(TT, Nat.sub(N, TT)), 0n), List.append(&2, U32, Z, SK1.LA(T, Nat.sub(N, TT), Nat.add(TT, 0n))), List.append(&2, U32, Z, X), s1, s2))
  +e2 = Equal.trans(List<&2, U32>, List.append(&2, U32, LN, Dn), List.append(&2, U32, List.take(&2, U32, Db, N), Dn), Db,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Dn), LN, List.take(&2, U32, Db, N), h),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.take(&2, U32, Db, N), Dn), List.append(&2, U32, List.take(&2, U32, Db, N), List.drop(&2, U32, Db, N)), Db,
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.take(&2, U32, Db, N), z), Dn, List.drop(&2, U32, Db, N), Equal.sym(List<&2, U32>, List.drop(&2, U32, Db, N), Dn, RL43.DD(B, b, N))),
      TD(Db, N)))
  +e3 = Equal.trans(List<&2, U32>, List.append(&2, U32, Z, List.append(&2, U32, X, Dn)), List.append(&2, U32, List.append(&2, U32, Z, X), Dn), Db,
    Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Z, X), Dn), List.append(&2, U32, Z, List.append(&2, U32, X, Dn)), RL3.AA(Z, X, Dn)),
    Equal.trans(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, Z, X), Dn), List.append(&2, U32, LN, Dn), Db,
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Dn), List.append(&2, U32, Z, X), LN, Equal.sym(List<&2, U32>, LN, List.append(&2, U32, Z, X), e1)), e2))
  +e4 = Equal.trans(List<&2, U32>, List.append(&2, U32, X, Dn), List.drop(&2, U32, List.append(&2, U32, Z, List.append(&2, U32, X, Dn)), List.length(&2, U32, Z)), List.drop(&2, U32, Db, List.length(&2, U32, Z)),
    Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, Z, List.append(&2, U32, X, Dn)), List.length(&2, U32, Z)), List.append(&2, U32, X, Dn), DA(Z, List.append(&2, U32, X, Dn))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.drop(&2, U32, z, List.length(&2, U32, Z)), List.append(&2, U32, Z, List.append(&2, U32, X, Dn)), Db, e3))
  Equal.trans(List<&2, U32>, List.append(&2, U32, X, Dn), List.drop(&2, U32, Db, List.length(&2, U32, Z)), List.drop(&2, U32, B, Nat.add(b, TT)), e4,
    Equal.trans(List<&2, U32>, List.drop(&2, U32, Db, List.length(&2, U32, Z)), List.drop(&2, U32, Db, TT), List.drop(&2, U32, B, Nat.add(b, TT)),
      Equal.cong(Nat, List<&2, U32>, z => List.drop(&2, U32, Db, z), List.length(&2, U32, Z), TT, RL42.LA_LEN(T, TT, 0n)),
      RL43.DD(B, b, TT)))

# The refill's window
# -------------------

def ARR0(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +bs: List<&2, U32>, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool},
    +hb: {Nat.is_lt(List.length(&2, U32, bs), Lk.Bd(d)) == True{} : Bool})
    -> {Tar.wb_go(bs, Arr.AR.toArr(T), 0) == Arr.AR.toArr(RL40.MS(bs, d, T, 0n)) : Array<U32>}:
  RL40.WBGO(d, hd, h2, bs, T, h, 0, 0n, {==}, hb)

def FW_NEW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool},
    +B: List<&2, U32>, +b: Nat, +K: Nat,
    +hK: {Nat.is_lt(List.length(&2, U32, List.drop(&2, U32, B, b)), K) == False{} : Bool},
    +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hb: {Nat.is_lt(K, Lk.Bd(d)) == True{} : Bool})
    -> {SK1.LA(RL40.MS(List.take(&2, U32, List.drop(&2, U32, B, b), K), d, T, 0n), K, 0n) == List.take(&2, U32, List.drop(&2, U32, B, b), K) : List<&2, U32>}:
  +bs = List.take(&2, U32, List.drop(&2, U32, B, b), K)
  +L = List.length(&2, U32, bs)
  +T2 = RL40.MS(bs, d, T, 0n)
  +eL = LTK(List.drop(&2, U32, B, b), K, hK)
  +hbL = RL42.RWL(K, L, Lk.Bd(d), True{}, Equal.sym(Nat, L, K, eL), hb)
  +w1 = RL40.WBR(d, bs, T, 0n, h, hbL)
  +hb1 = RL42.RWL(K, Nat.add(K, 0n), 1n+Lk.Bd(d), True{}, Equal.sym(Nat, Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K)), Arr.V.Lt.succ(K, Lk.Bd(d), hb))
  +l1 = RL40.LA_MB(d, hd, h2, T2, RL42.MS_PERF(bs, d, T, 0n, h), K, 0n, hb1)
  +m1 = Equal.cong(Nat, List<&2, U32>, z => RL40.MB(d, T2, z, 0n), K, L, Equal.sym(Nat, L, K, eL))
  +m8e = RL43.M8B(B, b, K, h8)
  Equal.trans(List<&2, U32>, SK1.LA(T2, K, 0n), RL40.MB(d, T2, K, 0n), bs, l1,
    Equal.trans(List<&2, U32>, RL40.MB(d, T2, K, 0n), RL40.MB(d, T2, L, 0n), bs, m1,
      Equal.trans(List<&2, U32>, RL40.MB(d, T2, L, 0n), RL40.m8(bs), bs, w1, m8e)))
