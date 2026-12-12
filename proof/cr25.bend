# tar_dies phase 3: a gzip batch makes at most 64 writes. Deflate's
# compress, on ANY array (no packing needed), gives one part at level 0,
# else one per leaf of tree_head(pair_loop(32, chunks)). The trees and
# lists are linear, so each lemma consumes its input once and hands back
# the value rebuilt with an equation (a package); counts are onto-forms
# (nlo(t, k): the leaves of t on top of k), compared only as Data at the
# end. PU/PLP: pair_up and pair_loop keep the leaves; TH: tree_head keeps
# at most all of them (or the one empty leaf); LV: batch_lv_loop adds one
# leaf per chunk; PTL: par_tree makes one part per leaf. PB: at most
# 1 + count parts; PARTS: fewer than 65 for n <= 15237120 (cdi4's CNT).
import Base
import ../../bend2-libs/deflate/deflate.bend as D
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/proof/cdi4.bend as I4
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

def SYT(-T: Type, -a: T, -b: T, e: {a == b : T}) -> {b == a : T}:
  %e : {_ == a : T}
  {==}

def TRN(-T: Type, -a: T, -b: T, -c: T, e1: {a == b : T}, e2: {b == c : T}) -> {a == c : T}:
  %SYT(T, a, b, e1) : {_ == c : T}
  e2

def nlo(t: D.Cq, k: Nat) -> Nat:
  match t:
    case D.CLeaf{ck}:
      1n+k
    case D.CPair{l, r}:
      1n+(1n+k)
    case D.CNode{l, r}:
      nlo(l, nlo(r, k))

def nlso(l: List<&1, D.Cq>, k: Nat) -> Nat:
  match l:
    case Nil{}:
      k
    case Con{h, t}:
      nlo(h, nlso(t, k))

# par_tree: one part per leaf (onto the parts after it)
def PTL(t: D.Cq, -cf: D.Cf, -rest: List<&1, Words.Sink>) -> {R.parts_count(D.parts_list(D.par_tree(t, cf), rest)) == nlo(t, R.parts_count(rest)) : Nat}:
  match t:
    case D.CLeaf{ck}:
      {==}
    case D.CPair{l, r}:
      {==}
    case D.CNode{l, r}:
      %SYT(Nat, R.parts_count(D.parts_list(D.par_tree(l, cf), D.parts_list(D.par_tree(r, cf), rest))), nlo(l, R.parts_count(D.parts_list(D.par_tree(r, cf), rest))), PTL(l, cf, D.parts_list(D.par_tree(r, cf), rest))) : {_ == nlo(l, nlo(r, R.parts_count(rest))) : Nat}
      %SYT(Nat, R.parts_count(D.parts_list(D.par_tree(r, cf), rest)), nlo(r, R.parts_count(rest)), PTL(r, cf, rest)) : {nlo(l, _) == nlo(l, nlo(r, R.parts_count(rest))) : Nat}
      {==}

# pair_node: its leaves are a's on b's
def PNT(-a: D.Cq, -b: D.Cq, -k: Nat) -> Type:
  Sigma<&1, &1, D.Cq, z => Sigma<&1, &1, {z == D.pair_node(a, b) : D.Cq}, _ => {nlo(z, k) == nlo(a, nlo(b, k)) : Nat}>>

def PN(a: D.Cq, b: D.Cq, -k: Nat) -> PNT(a, b, k):
  match a, b:
    case D.CLeaf{x}, D.CLeaf{y}:
      (D.CPair{x, y}, ({==}, {==}))
    case D.CLeaf{x}, D.CPair{y, z}:
      (D.CNode{D.CLeaf{x}, D.CPair{y, z}}, ({==}, {==}))
    case D.CLeaf{x}, D.CNode{y, z}:
      (D.CNode{D.CLeaf{x}, D.CNode{y, z}}, ({==}, {==}))
    case D.CPair{x, u}, D.CLeaf{y}:
      (D.CNode{D.CPair{x, u}, D.CLeaf{y}}, ({==}, {==}))
    case D.CPair{x, u}, D.CPair{y, z}:
      (D.CNode{D.CPair{x, u}, D.CPair{y, z}}, ({==}, {==}))
    case D.CPair{x, u}, D.CNode{y, z}:
      (D.CNode{D.CPair{x, u}, D.CNode{y, z}}, ({==}, {==}))
    case D.CNode{x, u}, D.CLeaf{y}:
      (D.CNode{D.CNode{x, u}, D.CLeaf{y}}, ({==}, {==}))
    case D.CNode{x, u}, D.CPair{y, z}:
      (D.CNode{D.CNode{x, u}, D.CPair{y, z}}, ({==}, {==}))
    case D.CNode{x, u}, D.CNode{y, z}:
      (D.CNode{D.CNode{x, u}, D.CNode{y, z}}, ({==}, {==}))

# a list package: y is f(l), with l's leaves
def LP(-l: List<&1, D.Cq>, -fl: List<&1, D.Cq>, -k: Nat) -> Type:
  Sigma<&1, &1, List<&1, D.Cq>, y => Sigma<&1, &1, {y == fl : List<&1, D.Cq>}, _ => {nlso(y, k) == nlso(l, k) : Nat}>>

def CEQ(-z: D.Cq, -y: List<&1, D.Cq>, -A: D.Cq, -B: List<&1, D.Cq>, ez: {z == A : D.Cq}, ey: {y == B : List<&1, D.Cq>}) -> {Con{z, y} == Con{A, B} : List<&1, D.Cq>}:
  %ez : {Con{z, y} == Con{_, B} : List<&1, D.Cq>}
  %ey : {Con{z, y} == Con{z, _} : List<&1, D.Cq>}
  {==}

def PUC(-z: D.Cq, -y: List<&1, D.Cq>, -a: D.Cq, -b: D.Cq, -t: List<&1, D.Cq>, -k: Nat, cz: {nlo(z, nlso(y, k)) == nlo(a, nlo(b, nlso(y, k))) : Nat}, cy: {nlso(y, k) == nlso(t, k) : Nat}) -> {nlo(z, nlso(y, k)) == nlo(a, nlo(b, nlso(t, k))) : Nat}:
  %cy : {nlo(z, nlso(y, k)) == nlo(a, nlo(b, _)) : Nat}
  cz

def PU3(-a: D.Cq, -b: D.Cq, -t: List<&1, D.Cq>, -k: Nat, y: List<&1, D.Cq>, ey: {y == D.pair_up(t) : List<&1, D.Cq>}, cy: {nlso(y, k) == nlso(t, k) : Nat}, q: PNT(a, b, nlso(y, k)))
    -> LP(Con{a, Con{b, t}}, D.pair_up(Con{a, Con{b, t}}), k):
  match q:
    case (z, r):
      match r:
        case (ez, cz):
          (Con{z, y}, (CEQ(z, y, D.pair_node(a, b), D.pair_up(t), ez, ey), PUC(z, y, a, b, t, k, cz, cy)))

def PU2(a: D.Cq, b: D.Cq, -t: List<&1, D.Cq>, -k: Nat, p: LP(t, D.pair_up(t), k)) -> LP(Con{a, Con{b, t}}, D.pair_up(Con{a, Con{b, t}}), k):
  match p:
    case (y, r):
      match r:
        case (ey, cy):
          PU3(a, b, t, k, y, ey, cy, PN(a, b, nlso(y, k)))

def PU(l: List<&1, D.Cq>, -k: Nat) -> LP(l, D.pair_up(l), k):
  match l:
    case Nil{}:
      ([], ({==}, {==}))
    case Con{a, Nil{}}:
      ([a], ({==}, {==}))
    case Con{a, Con{b, t}}:
      PU2(a, b, t, k, PU(t, k))

# pair_loop keeps the leaves
def PLP3(+p: Nat, -l: List<&1, D.Cq>, +c: U32, -k: Nat, -y1: List<&1, D.Cq>, e1: {y1 == D.pair_up(l) : List<&1, D.Cq>}, c1: {nlso(y1, k) == nlso(l, k) : Nat}, q: LP(y1, D.pair_loop(p, y1, ((c + 1) / 2 : U32), U32.is_eq(((c + 1) / 2 : U32), 1)), k))
    -> LP(l, D.pair_loop(p, D.pair_up(l), ((c + 1) / 2 : U32), U32.is_eq(((c + 1) / 2 : U32), 1)), k):
  match q:
    case (y2, r):
      match r:
        case (e2, c2):
          %e1 : LP(l, D.pair_loop(p, _, ((c + 1) / 2 : U32), U32.is_eq(((c + 1) / 2 : U32), 1)), k)
          (y2, (e2, TRN(Nat, nlso(y2, k), nlso(y1, k), nlso(l, k), c2, c1)))

def PLP2(+p: Nat, -l: List<&1, D.Cq>, +c: U32, -k: Nat, q: LP(l, D.pair_up(l), k), rec: @y: List<&1, D.Cq> -> LP(y, D.pair_loop(p, y, ((c + 1) / 2 : U32), U32.is_eq(((c + 1) / 2 : U32), 1)), k))
    -> LP(l, D.pair_loop(p, D.pair_up(l), ((c + 1) / 2 : U32), U32.is_eq(((c + 1) / 2 : U32), 1)), k):
  match q:
    case (y1, r):
      match r:
        case (e1, c1):
          PLP3(p, l, c, k, y1, e1, c1, rec(y1))

def PLP(fuel: Nat, l: List<&1, D.Cq>, +c: U32, single: Bool, -k: Nat) -> LP(l, D.pair_loop(fuel, l, c, single), k):
  match fuel, single:
    case 0n, s:
      (l, ({==}, {==}))
    case 1n+p, True{}:
      (l, ({==}, {==}))
    case 1n+(+p), False{}:
      PLP2(p, l, c, k, PU(l, k), y => PLP(p, y, ((c + 1) / 2 : U32), U32.is_eq(((c + 1) / 2 : U32), 1), k))

# nlo is monotone in what it counts on top of (h handed back)
def MP(-h: D.Cq, -a: Nat, -b: Nat) -> Type:
  Sigma<&1, &1, D.Cq, h2 => Sigma<&1, &1, {h2 == h : D.Cq}, _ => {Nat.is_lt(nlo(h2, a), 1n+nlo(h2, b)) == True{} : Bool}>>

def NEQ(-l2: D.Cq, -r2: D.Cq, -l: D.Cq, -r: D.Cq, el: {l2 == l : D.Cq}, er: {r2 == r : D.Cq}) -> {D.CNode{l2, r2} == D.CNode{l, r} : D.Cq}:
  %el : {D.CNode{l2, r2} == D.CNode{_, r} : D.Cq}
  %er : {D.CNode{l2, r2} == D.CNode{l2, _} : D.Cq}
  {==}

def MO3(-l: D.Cq, -r: D.Cq, -a: Nat, -b: Nat, r2: D.Cq, er: {r2 == r : D.Cq}, q: MP(l, nlo(r2, a), nlo(r2, b))) -> MP(D.CNode{l, r}, a, b):
  match q:
    case (l2, s):
      match s:
        case (el, hl):
          (D.CNode{l2, r2}, (NEQ(l2, r2, l, r, el, er), hl))

def MO2(-l: D.Cq, -r: D.Cq, -a: Nat, -b: Nat, q: MP(r, a, b), rec: @-A: Nat -> @-B: Nat -> @hh: {Nat.is_lt(A, 1n+B) == True{} : Bool} -> MP(l, A, B)) -> MP(D.CNode{l, r}, a, b):
  match q:
    case (r2, s):
      match s:
        case (er, hr):
          MO3(l, r, a, b, r2, er, rec(nlo(r2, a), nlo(r2, b), hr))

def MONO(h: D.Cq, -a: Nat, -b: Nat, hab: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> MP(h, a, b):
  match h:
    case D.CLeaf{c}:
      (D.CLeaf{c}, ({==}, hab))
    case D.CPair{x, y}:
      (D.CPair{x, y}, ({==}, hab))
    case D.CNode{l, r}:
      MO2(l, r, a, b, MONO(r, a, b, hab), A => B => hh => MONO(l, A, B, hh))

# tree_head: at most the leaves of all (on top of 1: the empty case)
def TP(-y: List<&1, D.Cq>) -> Type:
  Sigma<&1, &1, D.Cq, t => Sigma<&1, &1, {t == D.tree_head(y) : D.Cq}, _ => {Nat.is_lt(nlo(t, 0n), 1n+nlso(y, 1n)) == True{} : Bool}>>

def TH3(-h: D.Cq, -tl: List<&1, D.Cq>, q: MP(h, 0n, nlso(tl, 1n))) -> Sigma<&1, &1, D.Cq, t => Sigma<&1, &1, {t == h : D.Cq}, _ => {Nat.is_lt(nlo(t, 0n), 1n+nlo(h, nlso(tl, 1n))) == True{} : Bool}>>:
  match q:
    case (h2, s):
      match s:
        case (eh, hm):
          %eh : Sigma<&1, &1, D.Cq, t => Sigma<&1, &1, {t == _ : D.Cq}, _ => {Nat.is_lt(nlo(t, 0n), 1n+nlo(_, nlso(tl, 1n))) == True{} : Bool}>>
          (h2, ({==}, hm))

def TH2(h: D.Cq, tl: List<&1, D.Cq>) -> TP(Con{h, tl}):
  match tl:
    case Nil{}:
      TH3(h, [], MONO(h, 0n, 1n, {==}))
    case Con{x, z}:
      TH3(h, Con{x, z}, MONO(h, 0n, nlso(Con{x, z}, 1n), {==}))

def TH(y: List<&1, D.Cq>) -> TP(y):
  match y:
    case Nil{}:
      (D.CLeaf{D.Ck{Array.new(U32, 4n, 0), 0, 0, 0, True{}}}, ({==}, {==}))
    case Con{h, tl}:
      TH2(h, tl)

# batch_lv_loop: one leaf per chunk
def LVT(-st: D.Lv, -m: Nat, -k: U32, -count: U32, -dict: U32, -n: U32, -final: Bool, -K: Nat) -> Type:
  Sigma<&1, &1, List<&1, D.Cq>, L => Sigma<&1, &1, {L == D.lv_list(D.batch_lv_loop(m, st, k, count, dict, n, final)) : List<&1, D.Cq>}, _ => {nlso(L, K) == Nat.add(m, nlso(D.lv_list(st), K)) : Nat}>>

def LVA(+p: Nat, -X: Nat, -Y: Nat, he: {X == 1n+Y : Nat}) -> {Nat.add(p, X) == 1n+Nat.add(p, Y) : Nat}:
  %SYT(Nat, X, 1n+Y, he) : {Nat.add(p, _) == 1n+Nat.add(p, Y) : Nat}
  Arr.C4.Nat.add_succ(p, Y)

def LV3(+p: Nat, -st: D.Lv, -acc: List<&1, D.Cq>, -k: U32, -count: U32, -dict: U32, -n: U32, -final: Bool, -K: Nat, he: {nlso(D.lv_list(st), K) == 1n+nlso(acc, K) : Nat}, q: LVT(st, p, k, count, dict, n, final, K))
    -> Sigma<&1, &1, List<&1, D.Cq>, L => Sigma<&1, &1, {L == D.lv_list(D.batch_lv_loop(p, st, k, count, dict, n, final)) : List<&1, D.Cq>}, _ => {nlso(L, K) == 1n+Nat.add(p, nlso(acc, K)) : Nat}>>:
  match q:
    case (L, s):
      match s:
        case (eL, cL):
          (L, (eL, TRN(Nat, nlso(L, K), Nat.add(p, nlso(D.lv_list(st), K)), 1n+Nat.add(p, nlso(acc, K)), cL, LVA(p, nlso(D.lv_list(st), K), nlso(acc, K), he))))

def LV2(+p: Nat, r: Array<U32> & Array<U32>, acc: List<&1, D.Cq>, +start: U32, +nn: U32, +d: U32, last: Bool, -k: U32, -count: U32, -dict: U32, -n: U32, -final: Bool, -K: Nat, rec: @st: D.Lv -> LVT(st, p, k, count, dict, n, final, K))
    -> Sigma<&1, &1, List<&1, D.Cq>, L => Sigma<&1, &1, {L == D.lv_list(D.batch_lv_loop(p, D.lv_add(r, acc, start, nn, d, last), k, count, dict, n, final)) : List<&1, D.Cq>}, _ => {nlso(L, K) == 1n+Nat.add(p, nlso(acc, K)) : Nat}>>:
  match r:
    case (w2, c):
      LV3(p, D.Lv{w2, Con{D.CLeaf{D.Ck{c, start, nn, d, last}}, acc}}, acc, k, count, dict, n, final, K, {==}, rec(D.Lv{w2, Con{D.CLeaf{D.Ck{c, start, nn, d, last}}, acc}}))

def LV(m: Nat, st: D.Lv, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool, -K: Nat) -> LVT(st, m, k, count, dict, n, final, K):
  match m, st:
    case 0n, r:
      (D.lv_list(r), ({==}, {==}))
    case 1n+(+p), D.Lv{w, acc}:
      +s = (dict + k * 253952 : U32)
      +left = (n - k * 253952 : U32)
      +e = (s + D.pick(U32.is_lt(left, 253952), left, 253952) : U32)
      +d = D.pick(U32.is_lt(s, 32768), s, 32768)
      +base = (((s - d) >> 2n) << 2n : U32)
      LV2(p, D.chunk_copy(w, base, e), acc, (s - base : U32), (e - base : U32), d, final && U32.is_eq((k + 1 : U32), count), (k - 1 : U32), count, dict, n, final, K, st2 => LV(p, st2, (k - 1 : U32), count, dict, n, final, K))

# a tree's count on top of k, as Data (t handed back)
def CP(-t: D.Cq, -k: Nat) -> Type:
  Sigma<&1, &1, D.Cq, t2 => Sigma<&1, &1, Nat, c => Sigma<&1, &1, {t2 == t : D.Cq}, _ => {nlo(t2, k) == c : Nat}>>>

def CPF(-l2: D.Cq, -r2: D.Cq, -k: Nat, +nr: Nat, -nl: Nat, cr: {nlo(r2, k) == nr : Nat}, cl: {nlo(l2, nr) == nl : Nat}) -> {nlo(l2, nlo(r2, k)) == nl : Nat}:
  %SYT(Nat, nlo(r2, k), nr, cr) : {nlo(l2, _) == nl : Nat}
  cl

def CP3(-l: D.Cq, -r: D.Cq, -k: Nat, r2: D.Cq, +nr: Nat, er: {r2 == r : D.Cq}, cr: {nlo(r2, k) == nr : Nat}, q: CP(l, nr)) -> CP(D.CNode{l, r}, k):
  match q:
    case (l2, s):
      match s:
        case (+nl, s2):
          match s2:
            case (el, cl):
              (D.CNode{l2, r2}, (nl, (NEQ(l2, r2, l, r, el, er), CPF(l2, r2, k, nr, nl, cr, cl))))

def CP2(-l: D.Cq, -r: D.Cq, -k: Nat, q: CP(r, k), rec: @+K: Nat -> CP(l, K)) -> CP(D.CNode{l, r}, k):
  match q:
    case (r2, s):
      match s:
        case (+nr, s2):
          match s2:
            case (er, cr):
              CP3(l, r, k, r2, nr, er, cr, rec(nr))

def CPY(t: D.Cq, +k: Nat) -> CP(t, k):
  match t:
    case D.CLeaf{c}:
      (D.CLeaf{c}, (1n+k, ({==}, {==})))
    case D.CPair{x, y}:
      (D.CPair{x, y}, (1n+(1n+k), ({==}, {==})))
    case D.CNode{l, r}:
      CP2(l, r, k, CPY(r, k), K => CPY(l, K))

def ADD1(x: Nat) -> {Nat.add(x, 1n) == 1n+x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %ADD1(p) : {1n+Nat.add(p, 1n) == 1n+_ : Nat}
      {==}

# the end: the parts number as Data, below 65
def HY(-Y: List<&1, D.Cq>, +nT: Nat, +cnt: Nat, E: {nlso(Y, 1n) == 1n+cnt : Nat}, hh: {Nat.is_lt(nT, 1n+nlso(Y, 1n)) == True{} : Bool}) -> {Nat.is_lt(nT, 1n+(1n+cnt)) == True{} : Bool}:
  %E : {Nat.is_lt(nT, 1n+_) == True{} : Bool}
  hh

def DB6(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, T2: D.Cq, +nT: Nat, -Y: List<&1, D.Cq>, c2: {nlo(T2, 0n) == nT : Nat}, E: {nlso(Y, 1n) == 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat})
    -> @hh: {Nat.is_lt(nlo(T2, 0n), 1n+nlso(Y, 1n)) == True{} : Bool} -> {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(T2, D.cf_of(level)), [])), 65n) == True{} : Bool}:
  %SYT(Nat, R.parts_count(D.parts_list(D.par_tree(T2, D.cf_of(level)), [])), nlo(T2, 0n), PTL(T2, D.cf_of(level), [])) : @hh: {Nat.is_lt(nlo(T2, 0n), 1n+nlso(Y, 1n)) == True{} : Bool} -> {Nat.is_lt(_, 65n) == True{} : Bool}
  %SYT(Nat, nlo(T2, 0n), nT, c2) : @hh: {Nat.is_lt(_, 1n+nlso(Y, 1n)) == True{} : Bool} -> {Nat.is_lt(_, 65n) == True{} : Bool}
  hh => Nt.le.lt(nT, 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 65n, HY(Y, nT, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), E, hh), I4.CNT(U32.is_eq(n, 0), n, {==}, hN, hle))

def DB4(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -T: D.Cq, -Y: List<&1, D.Cq>, E: {nlso(Y, 1n) == 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}, q: CP(T, 0n))
    -> @hh: {Nat.is_lt(nlo(T, 0n), 1n+nlso(Y, 1n)) == True{} : Bool} -> {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(T, D.cf_of(level)), [])), 65n) == True{} : Bool}:
  match q:
    case (T2, s):
      match s:
        case (+nT, s2):
          match s2:
            case (e2, c2):
              %e2 : @hh: {Nat.is_lt(nlo(_, 0n), 1n+nlso(Y, 1n)) == True{} : Bool} -> {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(_, D.cf_of(level)), [])), 65n) == True{} : Bool}
              DB6(dict, n, level, final, hN, hle, T2, nT, Y, c2, E)

def DB3(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -Y: List<&1, D.Cq>, E: {nlso(Y, 1n) == 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}, q: TP(Y)) -> {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(D.tree_head(Y), D.cf_of(level)), [])), 65n) == True{} : Bool}:
  match q:
    case (T, s):
      match s:
        case (eT, hT):
          %eT : {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(_, D.cf_of(level)), [])), 65n) == True{} : Bool}
          DB4(dict, n, level, final, hN, hle, T, Y, E, CPY(T, 0n))(hT)

def DB2(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -L: List<&1, D.Cq>, cL: {nlso(L, 1n) == Nat.add(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n) : Nat}, q: LP(L, D.pair_loop(32n, L, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1)), 1n))
    -> {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, L, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), D.cf_of(level)), [])), 65n) == True{} : Bool}:
  match q:
    case (Y, s):
      match s:
        case (eY, cY):
          %eY : {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(D.tree_head(_), D.cf_of(level)), [])), 65n) == True{} : Bool}
          DB3(dict, n, level, final, hN, hle, Y, TRN(Nat, nlso(Y, 1n), nlso(L, 1n), 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), cY, TRN(Nat, nlso(L, 1n), Nat.add(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n), 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), cL, ADD1(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))))), TH(Y))

def DB1(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -w: Array<U32>, q: LVT(D.Lv{w, []}, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), dict, n, final, 1n)) -> {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(D.batch_chunks(w, dict, n, final), D.cf_of(level)), [])), 65n) == True{} : Bool}:
  match q:
    case (L, s):
      match s:
        case (eL, cL):
          %eL : {Nat.is_lt(R.parts_count(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, _, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), D.cf_of(level)), [])), 65n) == True{} : Bool}
          DB2(dict, n, level, final, hN, hle, L, cL, PLP(32n, L, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1), 1n))

def DBG(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, b: Bool, w: Array<U32>) -> {Nat.is_lt(R.parts_count(D.parts_list(D.deflate_batch_go(w, dict, n, level, final, b), [])), 65n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      DB1(dict, n, level, final, hN, hle, w, LV(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), D.Lv{w, []}, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), dict, n, final, 1n))

# Exported: a batch of n <= 15237120 new bytes (any array, any dict, level,
# final) compresses to fewer than 65 parts
def PARTS(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, w: Array<U32>) -> {Nat.is_lt(R.parts_count(D.parts_list(D.compress(w, dict, n, level, final), [])), 65n) == True{} : Bool}:
  DBG(dict, n, level, final, hN, hle, U32.is_eq(level, 0), w)
