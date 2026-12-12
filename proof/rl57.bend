# bridge-real, layer 57: tar x's member step (rl53 MS) per kind, on the
# standard input (OqM). Part 1, the front every kind shares: from a look
# whose stream is plain(Mm{h, d} <> t, z) (rl53 INV's SJ) to rl51's XQE
# turn (rl54 HL) with the stream left d ++ zeros(pad) ++ plain(t, z).
#   SJR: rl48 SJ moved along an equality of its stream.
#   XON / XGK: rl53 xq(x) gives xs_on(x) and xs_gk(x) == [].
#   FRONT(h's fields, d, t, z, the look, j, ht, 4 | t, na, xq, the head
#     facts, hI, h8, hf: 3 + (3 + RP7.pc(h)) < lw(f, o)) : RL54.HL(.., h,
#     Q, 4 + (3 + RP7.pc(h))): ls16 SP splits the stream, rl54 HDR reads
#     the head with bridge-pax's RP13.SPH_FINAL for the streamed path (its
#     cost written 3n+RP7.pc(h), as SPH_FINAL states it).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rx0.bend as RX0
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./sk1.bend as SK1
import ./rl48.bend as RL48
import ./rl53.bend as RL53
import ./rl54.bend as RL54
import ./rp7.bend as RP7
import ./rp13.bend as RP13
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ls16.bend as LS16
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# SJ along an equality of its stream
def SJR(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +S: List<&2, U32>, +S2: List<&2, U32>,
    j: RL48.SJ(T, t, n, base, eof, inp, S), +e: {S == S2 : List<&2, U32>}) -> RL48.SJ(T, t, n, base, eof, inp, S2):
  match j:
    case (hp, j1):
      match j1:
        case (+hJ, j2):
          (hp, (Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), S, S2, hJ, e), j2))

# xq(x) gives extraction on and no global records
def XON(x: Tar.Xs, +h: {RL53.xq(x) == True{} : Bool}) -> {Tar.xs_on(x) == True{} : Bool}:
  match x:
    case Tar.Xs{on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
      match on:
        case True{}:
          {==}
        case False{}:
          h

def XGK(x: Tar.Xs, +h: {RL53.xq(x) == True{} : Bool}) -> {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}:
  match x:
    case Tar.Xs{on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, gk}:
      match on:
        case True{}:
          match gk:
            case Nil{}:
              {==}
            case Con{g, r}:
              Arr.C1.Bool.clash.ft({Con{g, r} == [] : List<&2, Tar.Kv>}, h)
        case False{}:
          Arr.C1.Bool.clash.ft({gk == [] : List<&2, Tar.Kv>}, h)

# the stream after the head
def rest(+d: List<&2, U32>, +sz: U64.U64, +t: List<&2, CE1.Mm>, +z: Nat) -> List<&2, U32>:
  BL.app(d, BL.app(BL.zeros(U32.to_nat(Ustar.padding(sz))), CE2.plain(t, z)))

# Exported: the head read from a member's look
def FRONT(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +d: List<&2, U32>, +tl: List<&2, CE1.Mm>, +z: Nat,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    j: RL48.SJ(T, t, n, base, eof, inp, CE2.plain(Con{CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, tl}, z)),
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool}, +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool}, +hx: {RL53.xq(x) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +mok: {RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hm: {Tar.meta_kind(k) == False{} : Bool}, +hl: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, +kb: {U32.is_eq(k, Ustar.bad_kind()) == False{} : Bool},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hf: {Nat.is_lt(3n+(3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), RL29.lw(f, o)) == True{} : Bool})
    -> RL54.HL(f, o, T, t, n, base, eof, x, ps, inp, out, th, tr, ms, log, Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, rest(d, sz, tl, z), 4n+(3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}))):
  +Q = rest(d, sz, tl, z)
  RL54.HDR(f, o, T, t, n, base, eof, x, ps, inp, out, th, tr, ms, log, Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, Q, 3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}),
    SJR(T, t, n, base, eof, inp, CE2.plain(Con{CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, tl}, z), BL.app(BL.str_bytes(Hd.head(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), Q), j, LS16.SP(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, tl, z)),
    ht, qt, eqt, na, XON(x, hx), XGK(x, hx), N, eN, ok, mok, hm, hl, kb, hI, h8, U, eU,
    RP13.SPH_FINAL(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, Q, N, eN, ok, mok, hm, hl, kb, U, eU, inp, out, th, hI, h8), hf)
