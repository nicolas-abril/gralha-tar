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

def dmk(dp: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>) -> List<&2, Fs.Meta>:
  match dp:
    case Nil{}:
      []
    case Con{F13.Ip{s, t}, r}:
      M.meta_of(M.nget(NS, t)) <> dmk(r, NS)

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
