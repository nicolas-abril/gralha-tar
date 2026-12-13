# bridge-real, layer 50 (hand): the header's bytes as x_begin reads them.
# At a ready look whose stream from t starts with a member's head held
# whole (rl49 WA), bytes_str(toArr T, t, head_len h) is the head itself:
#   BSV: rx15's bstr(T, k, t) == bs2s(LA(T, k, P)) (to_nat t == P, no wrap);
#   B2S: bs2s(str_bytes s) == s; BYS: bytes_str(toArr T, t, L) ==
#   (toArr T, bstr(T, L, t)) (HSL: hs_loop accumulates the reversed bstr;
#   SRR: srev twice); LAT: take(LA(T, K + M, P), K) == LA(T, K, P);
#   HSTR: bytes_str(toArr T, t, head_len h) == (toArr T, Hd.head(h)).
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rx15.bend as R15
import ./rl49.bend as RL49
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT

# bytes as a string
def bs2s(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{c, t}:
      SCon{Chr{c}, bs2s(t)}

def B2S(s: String) -> {bs2s(BL.str_bytes(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, +t}:
      match h:
        case Chr{+c}:
          Equal.cong(String, String, z => SCon{Chr{c}, z}, bs2s(BL.str_bytes(t)), t, B2S(t))

# the window's k bytes from t (P = t, no wrap) as a string
def BSV(+T: Arr.D.BT, k: Nat, +t: U32, +P: Nat, +hj: {U32.to_nat(t) == P : Nat}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(P, k), U) == True{} : Bool})
    -> {R15.bstr(T, k, t) == bs2s(SK1.LA(T, k, P)) : String}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +eB = Equal.cong(U32, U32, j => SK1.BV(T, j), t, U32.from_nat(P), Equal.sym(U32, U32.from_nat(P), t, Nt.hfl(t, P, hj)))
      +hle = Equal.trans(Bool, Nat.is_lt(1n+P, 1n+Nat.add(P, 1n+p)), Nat.is_lt(1n+P, 1n+(1n+Nat.add(P, p))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+P, 1n+z), Nat.add(P, 1n+p), 1n+Nat.add(P, p), Arr.C4.Nat.add_succ(P, p)), Nt.le.addr(P, p))
      +h1 = Nt.le.lt(1n+P, Nat.add(P, 1n+p), U, hle, hb)
      +hj2 = SK1.suc(t, P, hj, Nt.lt.sub2(1n+P, Arr.C4.Nat.up(32n, 1n), U, eU, h1))
      +hb2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(P, p), U), Nat.is_lt(Nat.add(P, 1n+p), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), 1n+Nat.add(P, p), Nat.add(P, 1n+p), Equal.sym(Nat, Nat.add(P, 1n+p), 1n+Nat.add(P, p), Arr.C4.Nat.add_succ(P, p))), hb)
      +ih = BSV(T, p, (t + 1 : U32), 1n+P, hj2, U, eU, hb2)
      Equal.trans(String, SCon{Chr{SK1.BV(T, t)}, R15.bstr(T, p, (t + 1 : U32))}, SCon{Chr{SK1.BN(T, P)}, R15.bstr(T, p, (t + 1 : U32))}, SCon{Chr{SK1.BN(T, P)}, bs2s(SK1.LA(T, p, 1n+P))},
        Equal.cong(U32, String, c => SCon{Chr{c}, R15.bstr(T, p, (t + 1 : U32))}, SK1.BV(T, t), SK1.BN(T, P), eB),
        Equal.cong(String, String, z => SCon{Chr{SK1.BN(T, P)}, z}, R15.bstr(T, p, (t + 1 : U32)), bs2s(SK1.LA(T, p, 1n+P)), ih))

# hs_loop accumulates the window's bytes reversed
def HSL(+T: Arr.D.BT, k: Nat, +acc: String, +j: U32) -> {Ustar.hs_loop(k, Ustar.Hs2{Arr.AR.toArr(T), acc}, j) == Ustar.Hs2{Arr.AR.toArr(T), Ustar.srev(R15.bstr(T, k, j), acc)} : Ustar.Hs2}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Ustar.Hs2, Ustar.hs_loop(p, Ustar.hs_cons(Words.byte_at(Arr.AR.toArr(T), j), acc), (j + 1 : U32)), Ustar.hs_loop(p, Ustar.hs_cons((Arr.AR.toArr(T), SK1.BV(T, j)), acc), (j + 1 : U32)), Ustar.Hs2{Arr.AR.toArr(T), Ustar.srev(R15.bstr(T, 1n+p, j), acc)},
        Equal.cong(Array<U32> & U32, Ustar.Hs2, r => Ustar.hs_loop(p, Ustar.hs_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(T), j), (Arr.AR.toArr(T), SK1.BV(T, j)), SK1.BA(T, j)),
        HSL(T, p, SCon{Chr{SK1.BV(T, j)}, acc}, (j + 1 : U32)))

def SRV(s: String, +acc: String, +b: String) -> {Ustar.srev(Ustar.srev(s, acc), b) == Ustar.srev(acc, String.append(s, b)) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, t}:
      SRV(t, SCon{h, acc}, b)

def APN(s: String) -> {String.append(s, "") == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      Equal.cong(String, String, z => SCon{h, z}, String.append(t, ""), t, APN(t))

def SRR(+s: String) -> {Ustar.srev(Ustar.srev(s, ""), "") == s : String}:
  Equal.trans(String, Ustar.srev(Ustar.srev(s, ""), ""), String.append(s, ""), s, SRV(s, "", ""), APN(s))

# bytes_str of a window tree
def BYS(+T: Arr.D.BT, +t: U32, +L: U32) -> {Ustar.bytes_str(Arr.AR.toArr(T), t, L) == (Arr.AR.toArr(T), R15.bstr(T, U32.to_nat(L), t)) : Array<U32> & String}:
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(U32.to_nat(L), Ustar.Hs2{Arr.AR.toArr(T), ""}, t)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(T), Ustar.srev(R15.bstr(T, U32.to_nat(L), t), "")}), (Arr.AR.toArr(T), R15.bstr(T, U32.to_nat(L), t)),
    Equal.cong(Ustar.Hs2, Array<U32> & String, r => Ustar.hs_of(r), Ustar.hs_loop(U32.to_nat(L), Ustar.Hs2{Arr.AR.toArr(T), ""}, t), Ustar.Hs2{Arr.AR.toArr(T), Ustar.srev(R15.bstr(T, U32.to_nat(L), t), "")}, HSL(T, U32.to_nat(L), "", t)),
    Equal.cong(String, Array<U32> & String, z => (Arr.AR.toArr(T), z), Ustar.srev(Ustar.srev(R15.bstr(T, U32.to_nat(L), t), ""), ""), R15.bstr(T, U32.to_nat(L), t), SRR(R15.bstr(T, U32.to_nat(L), t))))

def LAT(+T: Arr.D.BT, K: Nat, +M: Nat, +P: Nat) -> {List.take(&2, U32, SK1.LA(T, Nat.add(K, M), P), K) == SK1.LA(T, K, P) : List<&2, U32>}:
  match K:
    case 0n:
      match M:
        case 0n:
          {==}
        case 1n+m:
          {==}
    case 1n+k:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{SK1.BN(T, P), l}, List.take(&2, U32, SK1.LA(T, Nat.add(k, M), 1n+P), k), SK1.LA(T, k, 1n+P), LAT(T, k, M, 1n+P))

# a member's head held whole at t: x_begin's bytes are the head
def HSTR(+T: Arr.D.BT, +t: U32, +n: U32, +B: List<&2, U32>, +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hJ: {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), B), U32.to_nat(t)) == S : List<&2, U32>}, +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>},
    +hf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h))))) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat})
    -> {Ustar.bytes_str(Arr.AR.toArr(T), t, Hd.head_len(h)) == (Arr.AR.toArr(T), Hd.head(h)) : Array<U32> & String}:
  +eA = RL49.WA(T, t, n, B, S, BL.str_bytes(Hd.head(h)), Q, hJ, hS, hf)
  +eD = RL49.SUBK(U32.to_nat(t), U32.to_nat(n), Pk.lenn(BL.str_bytes(Hd.head(h))), hf)
  +eLK = Equal.trans(List<&2, U32>, SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.head(h))), U32.to_nat(t)), List.take(&2, U32, SK1.LA(T, Nat.add(Pk.lenn(BL.str_bytes(Hd.head(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))))), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.head(h)))), BL.str_bytes(Hd.head(h)), Equal.sym(List<&2, U32>, List.take(&2, U32, SK1.LA(T, Nat.add(Pk.lenn(BL.str_bytes(Hd.head(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))))), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.head(h)))), SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.head(h))), U32.to_nat(t)), LAT(T, Pk.lenn(BL.str_bytes(Hd.head(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h))))), U32.to_nat(t))),
    Equal.trans(List<&2, U32>, List.take(&2, U32, SK1.LA(T, Nat.add(Pk.lenn(BL.str_bytes(Hd.head(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))))), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.head(h)))), List.take(&2, U32, SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.head(h)))), BL.str_bytes(Hd.head(h)), Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, SK1.LA(T, z, U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.head(h)))), Nat.add(Pk.lenn(BL.str_bytes(Hd.head(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))))), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Equal.sym(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.add(Pk.lenn(BL.str_bytes(Hd.head(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))))), eD)),
      Equal.trans(List<&2, U32>, List.take(&2, U32, SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.head(h)))), List.take(&2, U32, BL.app(BL.str_bytes(Hd.head(h)), List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h))))))), Pk.lenn(BL.str_bytes(Hd.head(h)))), BL.str_bytes(Hd.head(h)), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, Pk.lenn(BL.str_bytes(Hd.head(h)))), SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t)), BL.app(BL.str_bytes(Hd.head(h)), List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h))))))), eA), RL49.TA(BL.str_bytes(Hd.head(h)), List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h))))))))))
  +hX = Nt.le.lt(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))), U32.to_nat(Tar.wcap()), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))), U32.to_nat(n), U32.to_nat(Tar.wcap()), Nt.nlt.le(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))), U32.to_nat(n), hf), hN), Nt.u.val(Tar.wcap()))
  +hb = Nt.lt.sub2(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.head(h)))), U, Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU), hX)
  +eK = Equal.sym(Nat, Pk.lenn(BL.str_bytes(Hd.head(h))), U32.to_nat(Hd.head_len(h)), RL49.HK(h, N, eN, ok))
  +eS = Equal.trans(String, R15.bstr(T, U32.to_nat(Hd.head_len(h)), t), R15.bstr(T, Pk.lenn(BL.str_bytes(Hd.head(h))), t), Hd.head(h), Equal.cong(Nat, String, z => R15.bstr(T, z, t), U32.to_nat(Hd.head_len(h)), Pk.lenn(BL.str_bytes(Hd.head(h))), eK),
    Equal.trans(String, R15.bstr(T, Pk.lenn(BL.str_bytes(Hd.head(h))), t), bs2s(SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.head(h))), U32.to_nat(t))), Hd.head(h), BSV(T, Pk.lenn(BL.str_bytes(Hd.head(h))), t, U32.to_nat(t), {==}, U, eU, hb),
      Equal.trans(String, bs2s(SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.head(h))), U32.to_nat(t))), bs2s(BL.str_bytes(Hd.head(h))), Hd.head(h), Equal.cong(List<&2, U32>, String, l => bs2s(l), SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.head(h))), U32.to_nat(t)), BL.str_bytes(Hd.head(h)), eLK), B2S(Hd.head(h)))))
  Equal.trans(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(T), t, Hd.head_len(h)), (Arr.AR.toArr(T), R15.bstr(T, U32.to_nat(Hd.head_len(h)), t)), (Arr.AR.toArr(T), Hd.head(h)), BYS(T, t, Hd.head_len(h)),
    Equal.cong(String, Array<U32> & String, z => (Arr.AR.toArr(T), z), R15.bstr(T, U32.to_nat(Hd.head_len(h)), t), Hd.head(h), eS))
