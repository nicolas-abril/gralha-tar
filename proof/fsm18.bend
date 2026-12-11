# krel: the certificate the simulation builds and the final comparison
# walks. krel(f, ks, kt, ..) follows vw's recursion over a source
# directory's kids ks and a target directory's kids kt: names equal; a
# source directory i -> a target directory j in [A, B) paired in dp,
# its names sorted, the kids related one level deeper; a non-directory i
# (not free) -> ilook(im, i) == j. Contents are not compared here (the
# image list's kinds and the deferred metadata carry them), so KREL_TR
# moves krel to a world whose slice [A, B) is the same and to longer
# image and pair lists.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm14.bend as F14
import ./fsm17.bend as F17
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

def inr(+j: Nat, +A: Nat, +B: Nat) -> Bool:
  Bool.and(Bool.not(Nat.is_lt(j, A)), Nat.is_lt(j, B))

def pmem(dp: List<&2, F13.Ip>, +i: Nat, +j: Nat) -> Bool:
  match dp:
    case Nil{}:
      False{}
    case Con{+x, t}:
      Bool.or(F17.ipe(x, F13.Ip{i, j}), pmem(t, i, j))

def ORT(+a: Bool, +b: Bool, +h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.or(z, b), a, True{}, h)

def ORT2(a: Bool, +b: Bool, +h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

# The certificate
# ---------------

# a target directory's own facts
def kd0(+j: Nat, +NS: List<&2, Fs.Node>, +A: Nat, +B: Nat, +dp: List<&2, F13.Ip>, +i: Nat) -> Bool:
  Bool.and(Bool.and(M.is_dir(M.nget(NS, j)), inr(j, A, B)), Bool.and(pmem(dp, i, j), F9.ksorted(M.kids_of(M.nget(NS, j)))))

# a non-directory's
def knd(+i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +im: List<&2, F13.Ip>) -> Bool:
  Bool.and(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j))

def krel(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat) -> Bool:
  match f, ks, kt:
    case 0n, ks, kt:
      True{}
    case 1n+g, Nil{}, Nil{}:
      True{}
    case 1n+g, Nil{}, Con{y, r2}:
      False{}
    case 1n+g, Con{x, r}, Nil{}:
      False{}
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(kd0(j, NS, A, B, dp, i), krel(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)), knd(i, j, ns, im))
      Bool.and(Bool.and(String.eq(n, n2), P), krel(1n+g, r, r2, ns, NS, im, dp, A, B))

# Moving it
# ---------

def KND_TR(+i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +hi: {F17.ipre(im, im2) == True{} : Bool}, +h: {knd(i, j, ns, im) == True{} : Bool})
    -> {knd(i, j, ns, im2) == True{} : Bool}:
  +hm = F13.MEQ_S(F17.ilook(im, i), j, F1.andr(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j), h))
  F11.ANDT(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im2, i), j), F1.andl(Bool.not(M.is_free(M.nget(ns, i))), F13.meq(F17.ilook(im, i), j), h),
    Equal.trans(Bool, F13.meq(F17.ilook(im2, i), j), F13.meq(Some{j}, j), True{},
      Equal.cong(Maybe<&2, Nat>, Bool, z => F13.meq(z, j), F17.ilook(im2, i), Some{j}, F17.ILOOK_PRE(im, im2, i, j, hi, hm)), F11.NEQ_R(j)))

def INR_LO(+j: Nat, +A: Nat, +B: Nat, +h: {inr(j, A, B) == True{} : Bool}) -> {Nat.is_lt(j, A) == False{} : Bool}:
  F1.nott(Nat.is_lt(j, A), F1.andl(Bool.not(Nat.is_lt(j, A)), Nat.is_lt(j, B), h))

def INR_HI(+j: Nat, +A: Nat, +B: Nat, +h: {inr(j, A, B) == True{} : Bool}) -> {Nat.is_lt(j, B) == True{} : Bool}:
  F1.andr(Bool.not(Nat.is_lt(j, A)), Nat.is_lt(j, B), h)
