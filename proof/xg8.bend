# bridge-xgz 3, layer 8: a gz look's window as rl48's SJ over the
# inflated stream D, from the walk invariant. At a window request
# GWin{toArr T, n, eof, gs} with GQ<k, z, D, .., b, c>, 4 | b and the
# premise WSZT() (GV1.WSZJ's shape, xg7): SJ(T, t, n, b, eof, D,
# drop(D, b + t)) for any t (xg3 GQS's wf + xg7 GQZ's wsz + xg1 GSJ), the
# moves bound c < |z| + |D| + 2, and GQ back.
import Base
import ../core.bend as Tar
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./xg1.bend as XG1
import ./xg3.bend as XG3
import ./xg7.bend as XG7
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

# Exported: what a gz look gets
def GLT(+k: Bool, +z: List<&2, U32>, +D: List<&2, U32>, +T: Arr.D.BT, +t: U32, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat) -> Type:
  Sigma<&1, &1, RL48.SJ(T, t, n, b, eof, D, List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t)))), j =>
  Sigma<&1, &1, {Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) == True{} : Bool}, hm =>
  XG3.GQ<k, z, D, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c>>>

def GLK.b(+k: Bool, +z: List<&2, U32>, +D: List<&2, U32>, +T: Arr.D.BT, +t: U32, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat,
    w: XG1.wf(D, T, n, eof, b), +hm: {Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) == True{} : Bool}, +qb: Nat, +eq: {U64.to_nat(b) == RL41.dd(qb) : Nat},
    p: Pair(XG1.wsz(T, n), XG3.GQ<k, z, D, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c>)) -> GLT(k, z, D, T, t, n, eof, gs, b, c):
  match p:
    case (wz, g3):
      (XG1.GSJ(D, T, t, n, eof, b, w, wz, qb, eq), (hm, g3))

def GLK.a(+k: Bool, +z: List<&2, U32>, +D: List<&2, U32>, ws: XG7.WSZT(), +T: Arr.D.BT, +t: U32, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat, +qb: Nat, +eq: {U64.to_nat(b) == RL41.dd(qb) : Nat},
    p: Pair(XG1.wf(D, T, n, eof, b), Pair({Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) == True{} : Bool}, XG3.GQ<k, z, D, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c>)))
    -> GLT(k, z, D, T, t, n, eof, gs, b, c):
  match p:
    case (w, p2):
      match p2:
        case (+hm, g2):
          GLK.b(k, z, D, T, t, n, eof, gs, b, c, w, hm, qb, eq, XG7.GQZ(k, z, D, ws, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c, g2, T, n, eof, gs, {==}))

# Exported: a gz look's SJ, moves bound, GQ back
def GLK(+k: Bool, +z: List<&2, U32>, +D: List<&2, U32>, +gzv: Gz.Gzip<z, D>, ws: XG7.WSZT(), +T: Arr.D.BT, +t: U32, +n: U32, +eof: Bool, -gs: Rr.Gs, +b: U64.U64, +c: Nat,
    g: XG3.GQ<k, z, D, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c>, +qb: Nat, +eq: {U64.to_nat(b) == RL41.dd(qb) : Nat})
    -> GLT(k, z, D, T, t, n, eof, gs, b, c):
  GLK.a(k, z, D, ws, T, t, n, eof, gs, b, c, qb, eq, XG3.GQS(k, z, D, gzv, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c, g, T, n, eof, gs, {==}))
