# tar t (run_list), part 16: list facts for the member step (ls13 MS).
#   SP: the stream at a member's head, plain(Mm{h, d} <> t, z), is
#     head(h) ++ (d ++ (zeros(padding(size h)) ++ plain(t, z))) -- ls15
#     HDM's hS with Q = d ++ (zeros(pad) ++ plain(t, z)).
#   APL: BL.app is List.append (ls9 MT48's hW is stated with List.append).
#   DPZ: drop(zeros(p) ++ X, p) == X (rl48 SJ_PAD's stream after the pad).
import Base
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

def APL(xs: List<&2, U32>, +ys: List<&2, U32>) -> {BL.app(xs, ys) == List.append(&2, U32, xs, ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %APL(t, ys) : {Con{h, BL.app(t, ys)} == Con{h, _} : List<&2, U32>}
      {==}

def DZ(X: List<&2, U32>) -> {List.drop(&2, U32, X, 0n) == X : List<&2, U32>}:
  match X:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

def DPZ(p: Nat, +X: List<&2, U32>) -> {List.drop(&2, U32, BL.app(BL.zeros(p), X), p) == X : List<&2, U32>}:
  match p:
    case 0n:
      DZ(X)
    case 1n+q:
      DPZ(q, X)

def SP(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat)
    -> {CE2.plain(Con{CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, t}, z)
        == BL.app(BL.str_bytes(Hd.head(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), BL.app(d, BL.app(BL.zeros(U32.to_nat(Ustar.padding(sz))), CE2.plain(t, z)))) : List<&2, U32>}:
  +H = BL.str_bytes(Hd.head(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}))
  +Zp = BL.zeros(U32.to_nat(Ustar.padding(sz)))
  Equal.trans(List<&2, U32>, BL.app(BL.app(BL.app(H, BL.app(d, Zp)), CE2.tarb(t)), BL.zeros(z)), BL.app(BL.app(H, BL.app(d, Zp)), CE2.plain(t, z)), BL.app(H, BL.app(d, BL.app(Zp, CE2.plain(t, z)))),
    Lk.app.assoc(BL.app(H, BL.app(d, Zp)), CE2.tarb(t), BL.zeros(z)),
    Equal.trans(List<&2, U32>, BL.app(BL.app(H, BL.app(d, Zp)), CE2.plain(t, z)), BL.app(H, BL.app(BL.app(d, Zp), CE2.plain(t, z))), BL.app(H, BL.app(d, BL.app(Zp, CE2.plain(t, z)))),
      Lk.app.assoc(H, BL.app(d, Zp), CE2.plain(t, z)),
      Equal.cong(List<&2, U32>, List<&2, U32>, y => BL.app(H, y), BL.app(BL.app(d, Zp), CE2.plain(t, z)), BL.app(d, BL.app(Zp, CE2.plain(t, z))), Lk.app.assoc(d, Zp, CE2.plain(t, z)))))
