# tar_dies phase 3 (bridge-create 16): cr25 PARTS as a package. A gzip
# batch's parts list is consumed by the step (cb_first matches it), so its
# count fact must come with the list itself: PARTSP(.., w) gives L with
# L == parts_list(compress(w, ..), []) and parts_count(L) < 65. PTLP is
# cr25 PTL handing the list back; DB*P follow cr25 DB1-DBG over PK.
import Base
import ../../bend2-libs/deflate/deflate.bend as D
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/proof/cdi4.bend as I4
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./cr25.bend as C25

# a parts list X, handed back as L with its count below 65
def PK(-X: List<&1, Words.Sink>) -> Type:
  Sigma<&1, &1, List<&1, Words.Sink>, L => Sigma<&1, &1, {L == X : List<&1, Words.Sink>}, _ => {Nat.is_lt(R.parts_count(L), 65n) == True{} : Bool}>>

# par_tree's parts on rest: one per leaf
def PTLPT(-t: D.Cq, -cf: D.Cf, -rest: List<&1, Words.Sink>) -> Type:
  Sigma<&1, &1, List<&1, Words.Sink>, L => Sigma<&1, &1, {L == D.parts_list(D.par_tree(t, cf), rest) : List<&1, Words.Sink>}, _ => {R.parts_count(L) == C25.nlo(t, R.parts_count(rest)) : Nat}>>

def PTLP2(-l: D.Cq, -r: D.Cq, +cf: D.Cf, -rest: List<&1, Words.Sink>, q: PTLPT(r, cf, rest), rec: @Lr: List<&1, Words.Sink> -> PTLPT(l, cf, Lr)) -> PTLPT(D.CNode{l, r}, cf, rest):
  match q:
    case (Lr, s):
      match s:
        case (er, cr):
          %er : Sigma<&1, &1, List<&1, Words.Sink>, L => Sigma<&1, &1, {L == D.parts_list(D.par_tree(l, cf), _) : List<&1, Words.Sink>}, _ => {R.parts_count(L) == C25.nlo(l, C25.nlo(r, R.parts_count(rest))) : Nat}>>
          %cr : Sigma<&1, &1, List<&1, Words.Sink>, L => Sigma<&1, &1, {L == D.parts_list(D.par_tree(l, cf), Lr) : List<&1, Words.Sink>}, _ => {R.parts_count(L) == C25.nlo(l, _) : Nat}>>
          rec(Lr)

def PTLP(t: D.Cq, +cf: D.Cf, rest: List<&1, Words.Sink>) -> PTLPT(t, cf, rest):
  match t:
    case D.CLeaf{ck}:
      (D.parts_list(D.par_tree(D.CLeaf{ck}, cf), rest), ({==}, {==}))
    case D.CPair{l, r}:
      (D.parts_list(D.par_tree(D.CPair{l, r}, cf), rest), ({==}, {==}))
    case D.CNode{l, r}:
      PTLP2(l, r, cf, rest, PTLP(r, cf, rest), Lr => PTLP(l, cf, Lr))

# a count's bound through its equation (L only in types)
def RWC(-L: List<&1, Words.Sink>, +nT: Nat, e: {R.parts_count(L) == nT : Nat}, +hb: {Nat.is_lt(nT, 65n) == True{} : Bool}) -> {Nat.is_lt(R.parts_count(L), 65n) == True{} : Bool}:
  %C25.SYT(Nat, R.parts_count(L), nT, e) : {Nat.is_lt(_, 65n) == True{} : Bool}
  hb

def DB6Q(-T2: D.Cq, +nT: Nat, +lv: U32, c2: {C25.nlo(T2, 0n) == nT : Nat}, +hb: {Nat.is_lt(nT, 65n) == True{} : Bool}, q: PTLPT(T2, D.cf_of(lv), [])) -> PK(D.parts_list(D.par_tree(T2, D.cf_of(lv)), [])):
  match q:
    case (L, s):
      match s:
        case (eL, cL):
          %eL : PK(_)
          (L, ({==}, RWC(L, nT, C25.TRN(Nat, R.parts_count(L), C25.nlo(T2, 0n), nT, cL, c2), hb)))

def DB6P(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, T2: D.Cq, +nT: Nat, -Y: List<&1, D.Cq>, +c2: {C25.nlo(T2, 0n) == nT : Nat}, E: {C25.nlso(Y, 1n) == 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat})
    -> @hh: {Nat.is_lt(C25.nlo(T2, 0n), 1n+C25.nlso(Y, 1n)) == True{} : Bool} -> PK(D.parts_list(D.par_tree(T2, D.cf_of(level)), [])):
  %C25.SYT(Nat, C25.nlo(T2, 0n), nT, c2) : @hh: {Nat.is_lt(_, 1n+C25.nlso(Y, 1n)) == True{} : Bool} -> PK(D.parts_list(D.par_tree(T2, D.cf_of(level)), []))
  hh => DB6Q(T2, nT, level, c2, Nt.le.lt(nT, 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 65n, C25.HY(Y, nT, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), E, hh), I4.CNT(U32.is_eq(n, 0), n, {==}, hN, hle)), PTLP(T2, D.cf_of(level), []))

def DB4P(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -T: D.Cq, -Y: List<&1, D.Cq>, E: {C25.nlso(Y, 1n) == 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}, q: C25.CP(T, 0n))
    -> @hh: {Nat.is_lt(C25.nlo(T, 0n), 1n+C25.nlso(Y, 1n)) == True{} : Bool} -> PK(D.parts_list(D.par_tree(T, D.cf_of(level)), [])):
  match q:
    case (T2, s):
      match s:
        case (+nT, s2):
          match s2:
            case (e2, c2):
              %e2 : @hh: {Nat.is_lt(C25.nlo(_, 0n), 1n+C25.nlso(Y, 1n)) == True{} : Bool} -> PK(D.parts_list(D.par_tree(_, D.cf_of(level)), []))
              DB6P(dict, n, level, final, hN, hle, T2, nT, Y, c2, E)

def DB3P(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -Y: List<&1, D.Cq>, E: {C25.nlso(Y, 1n) == 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))) : Nat}, q: C25.TP(Y)) -> PK(D.parts_list(D.par_tree(D.tree_head(Y), D.cf_of(level)), [])):
  match q:
    case (T, s):
      match s:
        case (eT, hT):
          %eT : PK(D.parts_list(D.par_tree(_, D.cf_of(level)), []))
          DB4P(dict, n, level, final, hN, hle, T, Y, E, C25.CPY(T, 0n))(hT)

def DB2P(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -L: List<&1, D.Cq>, cL: {C25.nlso(L, 1n) == Nat.add(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n) : Nat}, q: C25.LP(L, D.pair_loop(32n, L, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1)), 1n))
    -> PK(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, L, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), D.cf_of(level)), [])):
  match q:
    case (Y, s):
      match s:
        case (eY, cY):
          %eY : PK(D.parts_list(D.par_tree(D.tree_head(_), D.cf_of(level)), []))
          DB3P(dict, n, level, final, hN, hle, Y, C25.TRN(Nat, C25.nlso(Y, 1n), C25.nlso(L, 1n), 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), cY, C25.TRN(Nat, C25.nlso(L, 1n), Nat.add(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n), 1n+U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), cL, C25.ADD1(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)))))), C25.TH(Y))

def DB1P(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, -w: Array<U32>, q: C25.LVT(D.Lv{w, []}, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), dict, n, final, 1n)) -> PK(D.parts_list(D.par_tree(D.batch_chunks(w, dict, n, final), D.cf_of(level)), [])):
  match q:
    case (L, s):
      match s:
        case (eL, cL):
          %eL : PK(D.parts_list(D.par_tree(D.tree_head(D.pair_loop(32n, _, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1))), D.cf_of(level)), []))
          DB2P(dict, n, level, final, hN, hle, L, cL, C25.PLP(32n, L, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), U32.is_eq(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), 1), 1n))

def DBGP(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, b: Bool, w: Array<U32>) -> PK(D.parts_list(D.deflate_batch_go(w, dict, n, level, final, b), [])):
  match b:
    case True{}:
      (D.parts_list(D.deflate_batch_go(w, dict, n, level, final, True{}), []), ({==}, {==}))
    case False{}:
      DB1P(dict, n, level, final, hN, hle, w, C25.LV(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), D.Lv{w, []}, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), dict, n, final, 1n))

# Exported: a batch of n <= 15237120 new bytes (any array, any dict, level,
# final) compresses to fewer than 65 parts
def PARTSP(+dict: U32, +n: U32, +level: U32, +final: Bool, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hle: {U32.is_le(n, 15237120) == True{} : Bool}, w: Array<U32>) -> PK(D.parts_list(D.compress(w, dict, n, level, final), [])):
  DBGP(dict, n, level, final, hN, hle, U32.is_eq(level, 0), w)
