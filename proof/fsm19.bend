# The image list is one to one when its targets are distinct (tdist):
# ILOOK_INJ, INJ_EQ. So the target walk's hard-link memory, related
# pointwise to the source walk's (hrel: same paths, sources mapped to
# targets), finds a target inode exactly when the source walk finds its
# source (HF_REL).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ../../bend2-libs/proof-kit/array.bend as Arr

def tfresh(im: List<&2, F13.Ip>, +t: Nat) -> Bool:
  match im:
    case Nil{}:
      True{}
    case Con{F13.Ip{s, u}, r}:
      Bool.and(Bool.not(Nat.is_eq(u, t)), tfresh(r, t))

def tdist(im: List<&2, F13.Ip>) -> Bool:
  match im:
    case Nil{}:
      True{}
    case Con{F13.Ip{s, +u}, +r}:
      Bool.and(tfresh(r, u), tdist(r))

def NE_TT(+u: Nat, +t: Nat, +e: {u == t : Nat}, +hn: {Bool.not(Nat.is_eq(u, t)) == True{} : Bool}) -> {True{} == False{} : Bool}:
  Equal.trans(Bool, True{}, Nat.is_eq(u, t), False{},
    Equal.sym(Bool, Nat.is_eq(u, t), True{}, Equal.trans(Bool, Nat.is_eq(u, t), Nat.is_eq(t, t), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, t), u, t, e), F11.NEQ_R(t))),
    F1.nott(Nat.is_eq(u, t), hn))

def ITF.c(-T: Type, c: Bool, +u: Nat, +r2: List<&2, F13.Ip>, +b: Nat, +t: Nat,
    +h: {Bool.pick(Maybe<&2, Nat>, c, Some{u}, F17.ilook(r2, b)) == Some{t} : Maybe<&2, Nat>},
    +hf: {Bool.and(Bool.not(Nat.is_eq(u, t)), tfresh(r2, t)) == True{} : Bool},
    ih: @+h2: {F17.ilook(r2, b) == Some{t} : Maybe<&2, Nat>} -> @+hf2: {tfresh(r2, t) == True{} : Bool} -> T) -> T:
  match c:
    case True{}:
      Arr.C1.Bool.clash.tf(T, NE_TT(u, t, F16.SOME_INJ(u, t, h), F1.andl(Bool.not(Nat.is_eq(u, t)), tfresh(r2, t), hf)))
    case False{}:
      ih(h, F1.andr(Bool.not(Nat.is_eq(u, t)), tfresh(r2, t), hf))

# a target found is not fresh
def ILOOK_TF(-T: Type, r: List<&2, F13.Ip>, +b: Nat, +t: Nat, +h: {F17.ilook(r, b) == Some{t} : Maybe<&2, Nat>}, +hf: {tfresh(r, t) == True{} : Bool}) -> T:
  match r:
    case Nil{}:
      F11.MCL(T, t, h)
    case Con{F13.Ip{+s, +u}, +r2}:
      ITF.c(T, Nat.is_eq(s, b), u, r2, b, t, h, hf, +h2 => +hf2 => ILOOK_TF(T, r2, b, t, h2, hf2))

def TFR_RW(+r: List<&2, F13.Ip>, +u: Nat, +t: Nat, +e: {u == t : Nat}, +h: {tfresh(r, u) == True{} : Bool}) -> {tfresh(r, t) == True{} : Bool}:
  Equal.trans(Bool, tfresh(r, t), tfresh(r, u), True{}, Equal.cong(Nat, Bool, z => tfresh(r, z), t, u, Equal.sym(Nat, u, t, e)), h)

def ILI.c(ca: Bool, cb: Bool, +s: Nat, +u: Nat, +r: List<&2, F13.Ip>, +a: Nat, +b: Nat, +t: Nat,
    +hca: {Nat.is_eq(s, a) == ca : Bool}, +hcb: {Nat.is_eq(s, b) == cb : Bool},
    +ha: {Bool.pick(Maybe<&2, Nat>, ca, Some{u}, F17.ilook(r, a)) == Some{t} : Maybe<&2, Nat>},
    +hb: {Bool.pick(Maybe<&2, Nat>, cb, Some{u}, F17.ilook(r, b)) == Some{t} : Maybe<&2, Nat>},
    +hfr: {tfresh(r, u) == True{} : Bool},
    ih: @+e1: {F17.ilook(r, a) == Some{t} : Maybe<&2, Nat>} -> @+e2: {F17.ilook(r, b) == Some{t} : Maybe<&2, Nat>} -> {Nat.is_eq(a, b) == True{} : Bool})
    -> {Nat.is_eq(a, b) == True{} : Bool}:
  match ca, cb:
    case True{}, True{}:
      Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(s, b), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, b), a, s, Equal.sym(Nat, s, a, F11.NEQ_S(s, a, hca))),
        Equal.trans(Bool, Nat.is_eq(s, b), Nat.is_eq(s, s), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(s, z), b, s, Equal.sym(Nat, s, b, F11.NEQ_S(s, b, hcb))), F11.NEQ_R(s)))
    case True{}, False{}:
      ILOOK_TF({Nat.is_eq(a, b) == True{} : Bool}, r, b, t, hb, TFR_RW(r, u, t, F16.SOME_INJ(u, t, ha), hfr))
    case False{}, True{}:
      ILOOK_TF({Nat.is_eq(a, b) == True{} : Bool}, r, a, t, ha, TFR_RW(r, u, t, F16.SOME_INJ(u, t, hb), hfr))
    case False{}, False{}:
      ih(ha, hb)

# ILOOK_INJ: two keys with the same target are the same
def ILOOK_INJ(im: List<&2, F13.Ip>, +a: Nat, +b: Nat, +t: Nat, +ha: {F17.ilook(im, a) == Some{t} : Maybe<&2, Nat>}, +hb: {F17.ilook(im, b) == Some{t} : Maybe<&2, Nat>}, +hT: {tdist(im) == True{} : Bool})
    -> {Nat.is_eq(a, b) == True{} : Bool}:
  match im:
    case Nil{}:
      F11.MCL({Nat.is_eq(a, b) == True{} : Bool}, t, ha)
    case Con{F13.Ip{+s, +u}, +r}:
      ILI.c(Nat.is_eq(s, a), Nat.is_eq(s, b), s, u, r, a, b, t, {==}, {==}, ha, hb, F1.andl(tfresh(r, u), tdist(r), hT),
        +e1 => +e2 => ILOOK_INJ(r, a, b, t, e1, e2, F1.andr(tfresh(r, u), tdist(r), hT)))

def IE.d(d: Bool, +im: List<&2, F13.Ip>, +a: Nat, +b: Nat, +ta: Nat, +tb: Nat, +hd: {Nat.is_eq(ta, tb) == d : Bool}, +hc: {Nat.is_eq(a, b) == False{} : Bool},
    +ha: {F17.ilook(im, a) == Some{ta} : Maybe<&2, Nat>}, +hb: {F17.ilook(im, b) == Some{tb} : Maybe<&2, Nat>}, +hT: {tdist(im) == True{} : Bool}) -> {d == False{} : Bool}:
  match d:
    case True{}:
      +e = F11.NEQ_S(ta, tb, hd)
      +hb2 = Equal.trans(Maybe<&2, Nat>, F17.ilook(im, b), Some{tb}, Some{ta}, hb, Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, tb, ta, Equal.sym(Nat, ta, tb, e)))
      Equal.trans(Bool, True{}, Nat.is_eq(a, b), False{}, Equal.sym(Bool, Nat.is_eq(a, b), True{}, ILOOK_INJ(im, a, b, ta, ha, hb2, hT)), hc)
    case False{}:
      {==}

def IE.c(c: Bool, +im: List<&2, F13.Ip>, +a: Nat, +b: Nat, +ta: Nat, +tb: Nat, +hc: {Nat.is_eq(a, b) == c : Bool},
    +ha: {F17.ilook(im, a) == Some{ta} : Maybe<&2, Nat>}, +hb: {F17.ilook(im, b) == Some{tb} : Maybe<&2, Nat>}, +hT: {tdist(im) == True{} : Bool}) -> {Nat.is_eq(ta, tb) == c : Bool}:
  match c:
    case True{}:
      +e = F11.NEQ_S(a, b, hc)
      +hb2 = Equal.trans(Maybe<&2, Nat>, F17.ilook(im, a), F17.ilook(im, b), Some{tb}, Equal.cong(Nat, Maybe<&2, Nat>, z => F17.ilook(im, z), a, b, e), hb)
      +et = F16.SOME_INJ(ta, tb, Equal.trans(Maybe<&2, Nat>, Some{ta}, F17.ilook(im, a), Some{tb}, Equal.sym(Maybe<&2, Nat>, F17.ilook(im, a), Some{ta}, ha), hb2))
      Equal.trans(Bool, Nat.is_eq(ta, tb), Nat.is_eq(tb, tb), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, tb), ta, tb, et), F11.NEQ_R(tb))
    case False{}:
      IE.d(Nat.is_eq(ta, tb), im, a, b, ta, tb, {==}, hc, ha, hb, hT)

# INJ_EQ: targets compare as their keys do
def INJ_EQ(+im: List<&2, F13.Ip>, +a: Nat, +b: Nat, +ta: Nat, +tb: Nat, +ha: {F17.ilook(im, a) == Some{ta} : Maybe<&2, Nat>}, +hb: {F17.ilook(im, b) == Some{tb} : Maybe<&2, Nat>}, +hT: {tdist(im) == True{} : Bool})
    -> {Nat.is_eq(ta, tb) == Nat.is_eq(a, b) : Bool}:
  IE.c(Nat.is_eq(a, b), im, a, b, ta, tb, {==}, ha, hb, hT)

# Hard-link memories
# ------------------

def hrel(hs: List<&2, M.Hl>, ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>) -> Bool:
  match hs, ht:
    case Nil{}, Nil{}:
      True{}
    case Nil{}, Con{y, u}:
      False{}
    case Con{x, t}, Nil{}:
      False{}
    case Con{M.Hl{i, p, l}, t}, Con{M.Hl{j, q, l2}, u}:
      Bool.and(Bool.and(String.eq(p, q), F13.meq(F17.ilook(im, i), j)), hrel(t, u, im))

# HF_REL: the target memory finds j as the source memory finds i
def HF_REL(hs: List<&2, M.Hl>, ht: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +i: Nat, +j: Nat, +hr: {hrel(hs, ht, im) == True{} : Bool},
    +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>}, +hT: {tdist(im) == True{} : Bool}) -> {M.hfind(ht, j) == M.hfind(hs, i) : Maybe<&2, String>}:
  match hs, ht:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{y, u}:
      Arr.C1.Bool.clash.ft({M.hfind(Con{y, u}, j) == M.hfind(Nil{}, i) : Maybe<&2, String>}, hr)
    case Con{x, t}, Nil{}:
      Arr.C1.Bool.clash.ft({M.hfind(Nil{}, j) == M.hfind(Con{x, t}, i) : Maybe<&2, String>}, hr)
    case Con{M.Hl{+i0, +p, l}, +t}, Con{M.Hl{+j0, +q, l2}, +u}:
      -MS = Maybe<&2, String>
      +A = Bool.and(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0))
      +ha = F1.andl(A, hrel(t, u, im), hr)
      +epq = F1.seqs(p, q, F1.andl(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0), ha))
      +hm0 = F13.MEQ_S(F17.ilook(im, i0), j0, F1.andr(String.eq(p, q), F13.meq(F17.ilook(im, i0), j0), ha))
      +eij = INJ_EQ(im, i0, i, j0, j, hm0, hm, hT)
      +ih = HF_REL(t, u, im, i, j, F1.andr(A, hrel(t, u, im), hr), hm, hT)
      Equal.trans(MS, Bool.pick(MS, Nat.is_eq(j0, j), Some{q}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{q}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)),
        Equal.cong(Bool, MS, z => Bool.pick(MS, z, Some{q}, M.hfind(u, j)), Nat.is_eq(j0, j), Nat.is_eq(i0, i), eij),
        Equal.trans(MS, Bool.pick(MS, Nat.is_eq(i0, i), Some{q}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(u, j)), Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, M.hfind(t, i)),
          Equal.cong(String, MS, z => Bool.pick(MS, Nat.is_eq(i0, i), Some{z}, M.hfind(u, j)), q, p, Equal.sym(String, p, q, epq)),
          Equal.cong(MS, MS, z => Bool.pick(MS, Nat.is_eq(i0, i), Some{p}, z), M.hfind(u, j), M.hfind(t, i), ih)))
