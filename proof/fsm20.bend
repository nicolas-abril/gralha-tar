# Contents through list equations (Data, reusable): the image list's
# target kinds equal its sources' (imk == imks) gives each pair's kinds
# (IMK_EQ); the directory pairs' target metadata equal its sources'
# (dmk == dms) gives each pair's metadata (PMEM_EQ). A non-directory's
# entry step is v_nd (VEMIT_ND); it has no names (KO_ND).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ../../bend2-libs/proof-kit/array.bend as Arr

def imk(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>) -> List<&2, Fs.EKind>:
  match im:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.ekind(F17.nd(M.nget(NS, t))) <> imk(r, NS)

def imks(im: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>) -> List<&2, Fs.EKind>:
  match im:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.ekind(M.nget(ns, s)) <> imks(r, ns)

def dmk(dp: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>) -> List<&2, Fs.Meta>:
  match dp:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.meta_of(M.nget(NS, t)) <> dmk(r, NS)

def dms(dp: List<&2, F13.Ip>, +ns: List<&2, Fs.Node>) -> List<&2, Fs.Meta>:
  match dp:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.meta_of(M.nget(ns, s)) <> dms(r, ns)

def ehd(xs: List<&2, Fs.EKind>) -> Fs.EKind:
  match xs:
    case Nil{}:
      Fs.ELink{""}
    case Con{h, t}:
      h

def etl(xs: List<&2, Fs.EKind>) -> List<&2, Fs.EKind>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def mhd(xs: List<&2, Fs.Meta>) -> Fs.Meta:
  match xs:
    case Nil{}:
      M.meta_of(Fs.NFree{})
    case Con{h, t}:
      h

def mtl(xs: List<&2, Fs.Meta>) -> List<&2, Fs.Meta>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      t

def IK.c(c: Bool, +s: Nat, +t: Nat, +r: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +hc: {Nat.is_eq(s, i) == c : Bool}, +eh: {M.ekind(F17.nd(M.nget(NS, t))) == M.ekind(M.nget(ns, s)) : Fs.EKind},
    +hm: {Bool.pick(Maybe<&2, Nat>, c, Some{t}, F17.ilook(r, i)) == Some{j} : Maybe<&2, Nat>},
    ih: @+h2: {F17.ilook(r, i) == Some{j} : Maybe<&2, Nat>} -> {M.ekind(F17.nd(M.nget(NS, j))) == M.ekind(M.nget(ns, i)) : Fs.EKind})
    -> {M.ekind(F17.nd(M.nget(NS, j))) == M.ekind(M.nget(ns, i)) : Fs.EKind}:
  match c:
    case True{}:
      +etj = F16.SOME_INJ(t, j, hm)
      +esi = F11.NEQ_S(s, i, hc)
      Equal.trans(Fs.EKind, M.ekind(F17.nd(M.nget(NS, j))), M.ekind(F17.nd(M.nget(NS, t))), M.ekind(M.nget(ns, i)),
        Equal.cong(Nat, Fs.EKind, z => M.ekind(F17.nd(M.nget(NS, z))), j, t, Equal.sym(Nat, t, j, etj)),
        Equal.trans(Fs.EKind, M.ekind(F17.nd(M.nget(NS, t))), M.ekind(M.nget(ns, s)), M.ekind(M.nget(ns, i)), eh,
          Equal.cong(Nat, Fs.EKind, z => M.ekind(M.nget(ns, z)), s, i, esi)))
    case False{}:
      ih(hm)

# IMK_EQ: a pair's target kind (directories blanked) is its source's
def IMK_EQ(im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +he: {imk(im, NS) == imks(im, ns) : List<&2, Fs.EKind>}, +hm: {F17.ilook(im, i) == Some{j} : Maybe<&2, Nat>})
    -> {M.ekind(F17.nd(M.nget(NS, j))) == M.ekind(M.nget(ns, i)) : Fs.EKind}:
  match im:
    case Nil{}:
      F11.MCL({M.ekind(F17.nd(M.nget(NS, j))) == M.ekind(M.nget(ns, i)) : Fs.EKind}, j, hm)
    case Con{F13.Ip{+s, +t}, +r}:
      -L = List<&2, Fs.EKind>
      +eh = Equal.cong(L, Fs.EKind, z => ehd(z), imk(Con{F13.Ip{s, t}, r}, NS), imks(Con{F13.Ip{s, t}, r}, ns), he)
      +et = Equal.cong(L, L, z => etl(z), imk(Con{F13.Ip{s, t}, r}, NS), imks(Con{F13.Ip{s, t}, r}, ns), he)
      IK.c(Nat.is_eq(s, i), s, t, r, NS, ns, i, j, {==}, eh, hm, +h2 => IMK_EQ(r, NS, ns, i, j, et, h2))

def PM.c(c: Bool, +s: Nat, +t: Nat, +r: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +hc: {F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}) == c : Bool}, +eh: {M.meta_of(M.nget(NS, t)) == M.meta_of(M.nget(ns, s)) : Fs.Meta},
    +hp: {Bool.or(c, F18.pmem(r, i, j)) == True{} : Bool},
    ih: @+h2: {F18.pmem(r, i, j) == True{} : Bool} -> {M.meta_of(M.nget(NS, j)) == M.meta_of(M.nget(ns, i)) : Fs.Meta})
    -> {M.meta_of(M.nget(NS, j)) == M.meta_of(M.nget(ns, i)) : Fs.Meta}:
  match c:
    case True{}:
      +esi = F11.NEQ_S(s, i, F1.andl(Nat.is_eq(s, i), Nat.is_eq(t, j), hc))
      +etj = F11.NEQ_S(t, j, F1.andr(Nat.is_eq(s, i), Nat.is_eq(t, j), hc))
      Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, j)), M.meta_of(M.nget(NS, t)), M.meta_of(M.nget(ns, i)),
        Equal.cong(Nat, Fs.Meta, z => M.meta_of(M.nget(NS, z)), j, t, Equal.sym(Nat, t, j, etj)),
        Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, t)), M.meta_of(M.nget(ns, s)), M.meta_of(M.nget(ns, i)), eh,
          Equal.cong(Nat, Fs.Meta, z => M.meta_of(M.nget(ns, z)), s, i, esi)))
    case False{}:
      ih(hp)

# PMEM_EQ: a directory pair's target metadata is its source's
def PMEM_EQ(dp: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +i: Nat, +j: Nat,
    +he: {dmk(dp, NS) == dms(dp, ns) : List<&2, Fs.Meta>}, +hp: {F18.pmem(dp, i, j) == True{} : Bool})
    -> {M.meta_of(M.nget(NS, j)) == M.meta_of(M.nget(ns, i)) : Fs.Meta}:
  match dp:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.meta_of(M.nget(NS, j)) == M.meta_of(M.nget(ns, i)) : Fs.Meta}, hp)
    case Con{F13.Ip{+s, +t}, +r}:
      -L = List<&2, Fs.Meta>
      +eh = Equal.cong(L, Fs.Meta, z => mhd(z), dmk(Con{F13.Ip{s, t}, r}, NS), dms(Con{F13.Ip{s, t}, r}, ns), he)
      +et = Equal.cong(L, L, z => mtl(z), dmk(Con{F13.Ip{s, t}, r}, NS), dms(Con{F13.Ip{s, t}, r}, ns), he)
      PM.c(F17.ipe(F13.Ip{s, t}, F13.Ip{i, j}), s, t, r, NS, ns, i, j, {==}, eh, hp, +h2 => PMEM_EQ(r, NS, ns, i, j, et, h2))

# A non-directory
# ---------------

def VEMIT_ND(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, +acc: M.Va, +hd: {M.is_dir(n) == False{} : Bool}, +hf: {M.is_free(n) == False{} : Bool})
    -> {M.vemit(cd, n, i, p, w, acc) == M.v_nd(cd, w, M.ekind(n), M.meta_of(n), i, p, acc) : M.Va}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({M.vemit(cd, Fs.NDir{m, ks}, i, p, w, acc) == M.v_nd(cd, w, M.ekind(Fs.NDir{m, ks}), M.meta_of(Fs.NDir{m, ks}), i, p, acc) : M.Va}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({M.vemit(cd, Fs.NFree{}, i, p, w, acc) == M.v_nd(cd, w, M.ekind(Fs.NFree{}), M.meta_of(Fs.NFree{}), i, p, acc) : M.Va}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

def KO_ND(n: Fs.Node, +hd: {M.is_dir(n) == False{} : Bool}) -> {M.subkids(n) == [] : List<&2, Fs.Kid>}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({M.subkids(Fs.NDir{m, ks}) == [] : List<&2, Fs.Kid>}, hd)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}
