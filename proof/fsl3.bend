# L1 (session 3a), part 2b: counting the kids of the inodes a list meets,
# node by node (PEEL), against nlink (G3: if the list meets each directory
# at most once, and one excluded directory never, the kids it reaches plus
# the excluded directory's kids are at most nlink).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsl1.bend as L1
import ./fsl2.bend as L2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

def COMM(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, L2.ADD0(b))
    case 1n+(+p):
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, b), Nat.add(b, p), COMM(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), L2.ADDS(b, p)))

def MUL0(n: Nat) -> {Nat.mul(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      MUL0(p)

# the list's inodes moved down one node (inode 0 dropped)
def rcons(x: Nat, r: List<&2, Nat>) -> List<&2, Nat>:
  match x:
    case 0n:
      r
    case 1n+x0:
      x0 <> r

def rdec(L: List<&2, Nat>) -> List<&2, Nat>:
  match L:
    case Nil{}:
      []
    case Con{x, t}:
      rcons(x, rdec(t))

def NRD.x(x: Nat, +r: List<&2, Nat>, +k: Nat, +ih: {L2.nc(rdec(r), k) == L2.nc(r, 1n+k) : Nat}) -> {L2.nc(rcons(x, rdec(r)), k) == Nat.add(L2.ind(x, 1n+k), L2.nc(r, 1n+k)) : Nat}:
  match x:
    case 0n:
      ih
    case 1n+x0:
      Equal.cong(Nat, Nat, z => Nat.add(L2.ind(x0, k), z), L2.nc(rdec(r), k), L2.nc(r, 1n+k), ih)

def NC_RDEC(L: List<&2, Nat>, +k: Nat) -> {L2.nc(rdec(L), k) == L2.nc(L, 1n+k) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{x, +r}:
      NRD.x(x, r, k, NC_RDEC(r, k))

def kcs(+h: Fs.Node, +y: Nat) -> Nat:
  M.kcount(M.subkids(h), y)

def PEEL.x(x: Nat, +r: List<&2, Nat>, +h: Fs.Node, +t: List<&2, Fs.Node>, +y: Nat,
    +ih: {L2.fc(r, h <> t, y) == Nat.add(Nat.mul(L2.nc(r, 0n), kcs(h, y)), L2.fc(rdec(r), t, y)) : Nat})
    -> {L2.fc(x <> r, h <> t, y) == Nat.add(Nat.mul(L2.nc(x <> r, 0n), kcs(h, y)), L2.fc(rcons(x, rdec(r)), t, y)) : Nat}:
  match x:
    case 0n:
      +k = kcs(h, y)
      +m = Nat.mul(L2.nc(r, 0n), k)
      +F = L2.fc(rdec(r), t, y)
      Equal.trans(Nat, Nat.add(k, L2.fc(r, h <> t, y)), Nat.add(k, Nat.add(m, F)), Nat.add(Nat.add(k, m), F),
        Equal.cong(Nat, Nat, z => Nat.add(k, z), L2.fc(r, h <> t, y), Nat.add(m, F), ih),
        Equal.sym(Nat, Nat.add(Nat.add(k, m), F), Nat.add(k, Nat.add(m, F)), L2.ASSOC(k, m, F)))
    case 1n+x0:
      +A = M.kcount(L2.sk(t, x0), y)
      +m = Nat.mul(L2.nc(r, 0n), kcs(h, y))
      +F = L2.fc(rdec(r), t, y)
      Equal.trans(Nat, Nat.add(A, L2.fc(r, h <> t, y)), Nat.add(A, Nat.add(m, F)), Nat.add(m, Nat.add(A, F)),
        Equal.cong(Nat, Nat, z => Nat.add(A, z), L2.fc(r, h <> t, y), Nat.add(m, F), ih),
        L2.SWAP(A, m, F))

# PEEL: the kids reached through node 0 and through the others
def PEEL(L: List<&2, Nat>, +h: Fs.Node, +t: List<&2, Fs.Node>, +y: Nat) -> {L2.fc(L, h <> t, y) == Nat.add(Nat.mul(L2.nc(L, 0n), kcs(h, y)), L2.fc(rdec(L), t, y)) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{x, +r}:
      PEEL.x(x, r, h, t, y, PEEL(r, h, t, y))

def FC_NIL(L: List<&2, Nat>, +y: Nat) -> {L2.fc(L, [], y) == 0n : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{x, r}:
      FC_NIL(r, y)

# at most once (twice if cx = 1: never) per directory node
def lim(+cx: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(cx, 1n), 0n, 1n)

# L meets each directory node of xs at most once, the one at cx - 1 never
def mx(xs: List<&2, Fs.Node>, +L: List<&2, Nat>, +cx: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(lim(cx), L2.nc(L, 0n)))), mx(t, rdec(L), Nat.sub(cx, 1n)))

def kx(+xs: List<&2, Fs.Node>, cx: Nat, +y: Nat) -> Nat:
  match cx:
    case 0n:
      0n
    case 1n+c:
      M.kcount(L2.sk(xs, c), y)

def MBN(n0: Nat) -> {Nat.is_lt(Nat.mul(n0, 0n), 1n) == True{} : Bool}:
  match n0:
    case 0n:
      {==}
    case 1n+p:
      MBN(p)

def MB.d1(n1: Nat, +ks: List<&2, Fs.Kid>, +y: Nat, +hh: {Bool.not(Nat.is_lt(1n, 1n+n1)) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(1n+n1, M.kcount(M.ksort(ks), y)), 1n+M.kcount(ks, y)) == True{} : Bool}:
  match n1:
    case 0n:
      +K = M.kcount(M.ksort(ks), y)
      L2.LE_RW(Nat.add(K, 0n), M.kcount(ks, y), M.kcount(ks, y), M.kcount(ks, y),
        Equal.trans(Nat, Nat.add(K, 0n), K, M.kcount(ks, y), L2.ADD0(K), L2.KC_KSORT(ks, y)), {==}, Nt.le.refl(M.kcount(ks, y)))
    case 1n+n2:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.mul(2n+n2, M.kcount(M.ksort(ks), y)), 1n+M.kcount(ks, y)) == True{} : Bool}, hh)

def MB.d(n0: Nat, +ks: List<&2, Fs.Kid>, +y: Nat, +hh: {Bool.not(Nat.is_lt(1n, n0)) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(n0, M.kcount(M.ksort(ks), y)), 1n+M.kcount(ks, y)) == True{} : Bool}:
  match n0:
    case 0n:
      {==}
    case 1n+n1:
      MB.d1(n1, ks, y, hh)

# a node met at most once (if a directory) reaches at most its own kids
def MB(h: Fs.Node, +n0: Nat, +y: Nat, +hh: {Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(1n, n0))) == True{} : Bool})
    -> {Nat.is_lt(Nat.mul(n0, kcs(h, y)), 1n+M.kcount(M.kids_of(h), y)) == True{} : Bool}:
  match h:
    case Fs.NDir{m, +ks}:
      MB.d(n0, ks, y, hh)
    case Fs.NReg{m, d}:
      MBN(n0)
    case Fs.NSym{m, t}:
      MBN(n0)
    case Fs.NFifo{m}:
      MBN(n0)
    case Fs.NDev{m, b, x, z}:
      MBN(n0)
    case Fs.NFree{}:
      MBN(n0)

def MB0.d(n0: Nat, +ks: List<&2, Fs.Kid>, +y: Nat, +hh: {Bool.not(Nat.is_lt(0n, n0)) == True{} : Bool}) -> {Nat.mul(n0, M.kcount(M.ksort(ks), y)) == 0n : Nat}:
  match n0:
    case 0n:
      {==}
    case 1n+p:
      Arr.C1.Bool.clash.ft({Nat.mul(1n+p, M.kcount(M.ksort(ks), y)) == 0n : Nat}, hh)

# a node never met (if a directory) reaches nothing
def MB0(h: Fs.Node, +n0: Nat, +y: Nat, +hh: {Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(0n, n0))) == True{} : Bool})
    -> {Nat.mul(n0, kcs(h, y)) == 0n : Nat}:
  match h:
    case Fs.NDir{m, +ks}:
      MB0.d(n0, ks, y, hh)
    case Fs.NReg{m, d}:
      MUL0(n0)
    case Fs.NSym{m, t}:
      MUL0(n0)
    case Fs.NFifo{m}:
      MUL0(n0)
    case Fs.NDev{m, b, x, z}:
      MUL0(n0)
    case Fs.NFree{}:
      MUL0(n0)

def G3.s(c0: Nat, +h: Fs.Node, +t: List<&2, Fs.Node>, +L: List<&2, Nat>, +y: Nat,
    +hd: {Bool.or(Bool.not(M.is_dir(h)), Bool.not(Nat.is_lt(Bool.pick(Nat, Nat.is_eq(c0, 0n), 0n, 1n), L2.nc(L, 0n)))) == True{} : Bool},
    +ih: {Nat.is_lt(Nat.add(L2.fc(rdec(L), t, y), kx(t, c0, y)), 1n+M.nlink(t, y)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(L2.fc(L, h <> t, y), kx(h <> t, 1n+c0, y)), 1n+Nat.add(M.kcount(M.kids_of(h), y), M.nlink(t, y))) == True{} : Bool}:
  match c0:
    case 0n:
      +n0 = L2.nc(L, 0n)
      +F = L2.fc(rdec(L), t, y)
      +m = Nat.mul(n0, kcs(h, y))
      +eP = PEEL(L, h, t, y)
      +em = MB0(h, n0, y, hd)
      +k = kcs(h, y)
      +eF = Equal.trans(Nat, Nat.add(L2.fc(L, h <> t, y), k), Nat.add(Nat.add(m, F), k), Nat.add(k, F),
        Equal.cong(Nat, Nat, z => Nat.add(z, k), L2.fc(L, h <> t, y), Nat.add(m, F), eP),
        Equal.trans(Nat, Nat.add(Nat.add(m, F), k), Nat.add(Nat.add(0n, F), k), Nat.add(k, F),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, F), k), m, 0n, em), COMM(F, k)))
      L2.LE_RW(Nat.add(L2.fc(L, h <> t, y), k), Nat.add(k, F), Nat.add(M.kcount(M.kids_of(h), y), M.nlink(t, y)), Nat.add(M.kcount(M.kids_of(h), y), M.nlink(t, y)), eF, {==},
        Nt.add.le(k, F, M.kcount(M.kids_of(h), y), M.nlink(t, y),
          L2.LE_RW(k, M.kcount(M.kids_of(h), y), M.kcount(M.kids_of(h), y), M.kcount(M.kids_of(h), y), L2.KC_KSORT(M.kids_of(h), y), {==}, Nt.le.refl(M.kcount(M.kids_of(h), y))),
          L2.LE_RW(F, Nat.add(F, 0n), M.nlink(t, y), M.nlink(t, y), Equal.sym(Nat, Nat.add(F, 0n), F, L2.ADD0(F)), {==}, ih)))
    case 1n+c1:
      +n0 = L2.nc(L, 0n)
      +F = L2.fc(rdec(L), t, y)
      +m = Nat.mul(n0, kcs(h, y))
      +eP = PEEL(L, h, t, y)
      +K = kx(t, 1n+c1, y)
      +eF = Equal.trans(Nat, Nat.add(L2.fc(L, h <> t, y), K), Nat.add(Nat.add(m, F), K), Nat.add(m, Nat.add(F, K)),
        Equal.cong(Nat, Nat, z => Nat.add(z, K), L2.fc(L, h <> t, y), Nat.add(m, F), eP), L2.ASSOC(m, F, K))
      L2.LE_RW(Nat.add(L2.fc(L, h <> t, y), K), Nat.add(m, Nat.add(F, K)), Nat.add(M.kcount(M.kids_of(h), y), M.nlink(t, y)), Nat.add(M.kcount(M.kids_of(h), y), M.nlink(t, y)), eF, {==},
        Nt.add.le(m, Nat.add(F, K), M.kcount(M.kids_of(h), y), M.nlink(t, y), MB(h, n0, y, hd), ih))

# G3: the kids L reaches, plus the excluded directory's, are at most nlink
def G3(xs: List<&2, Fs.Node>, +L: List<&2, Nat>, cx: Nat, +y: Nat, +h: {mx(xs, L, cx) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(L2.fc(L, xs, y), kx(xs, cx, y)), 1n+M.nlink(xs, y)) == True{} : Bool}:
  match xs, cx:
    case Nil{}, 0n:
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 0n), 1n), L2.fc(L, [], y), 0n, FC_NIL(L, y))
    case Nil{}, 1n+c:
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 0n), 1n), L2.fc(L, [], y), 0n, FC_NIL(L, y))
    case Con{+hd, +t}, 0n:
      +n0 = L2.nc(L, 0n)
      +a = Bool.or(Bool.not(M.is_dir(hd)), Bool.not(Nat.is_lt(1n, n0)))
      +m = Nat.mul(n0, kcs(hd, y))
      +F = L2.fc(rdec(L), t, y)
      +eF = Equal.trans(Nat, Nat.add(L2.fc(L, hd <> t, y), 0n), Nat.add(Nat.add(m, F), 0n), Nat.add(m, Nat.add(F, 0n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, 0n), L2.fc(L, hd <> t, y), Nat.add(m, F), PEEL(L, hd, t, y)), L2.ASSOC(m, F, 0n))
      L2.LE_RW(Nat.add(L2.fc(L, hd <> t, y), 0n), Nat.add(m, Nat.add(F, 0n)), Nat.add(M.kcount(M.kids_of(hd), y), M.nlink(t, y)), Nat.add(M.kcount(M.kids_of(hd), y), M.nlink(t, y)), eF, {==},
        Nt.add.le(m, Nat.add(F, 0n), M.kcount(M.kids_of(hd), y), M.nlink(t, y), MB(hd, n0, y, F1.andl(a, mx(t, rdec(L), 0n), h)),
          G3(t, rdec(L), 0n, y, F1.andr(a, mx(t, rdec(L), 0n), h))))
    case Con{+hd, +t}, 1n+(+c0):
      +a = Bool.or(Bool.not(M.is_dir(hd)), Bool.not(Nat.is_lt(Bool.pick(Nat, Nat.is_eq(c0, 0n), 0n, 1n), L2.nc(L, 0n))))
      +ht = Equal.trans(Bool, mx(t, rdec(L), c0), mx(t, rdec(L), Nat.sub(c0, 0n)), True{},
        Equal.cong(Nat, Bool, z => mx(t, rdec(L), z), c0, Nat.sub(c0, 0n), Equal.sym(Nat, Nat.sub(c0, 0n), c0, L1.SUB0(c0))),
        F1.andr(a, mx(t, rdec(L), Nat.sub(c0, 0n)), h))
      G3.s(c0, hd, t, L, y, F1.andl(a, mx(t, rdec(L), Nat.sub(c0, 0n)), h), G3(t, rdec(L), c0, y, ht))
