# fsm21b's moves for the non-root certificate kdpu (fsm22: kdp skipping
# source devices, as krelu does): KDPU_PS / KDPU_PUSH (longer pair lists,
# ppsub), KDPU_NS (same slice [A, B), with krelu at [A, B)), KDPU_TR2,
# KDPU_SH (Bool equation over shapes), KDPU_FINW; and krelu's own moves
# (its companion; fsm18/24/26 have them for krel only): KRELU_TR2,
# KRELU_WIDEN, KRELU_SH, KRELU_FINW.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm9.bend as F9
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm17.bend as F17
import ./fsm18.bend as F18
import ./fsm21a.bend as F21A
import ./fsm21b.bend as F21B
import ./fsm22.bend as F22
import ./fsm24.bend as F24
import ./fsm26.bend as F26
import ../../bend2-libs/proof-kit/array.bend as Arr

# to longer pair lists
# --------------------

def KPU.d(+g: Nat, +S: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +i: Nat, +j: Nat, +p: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>,
    +hs: {F21B.ppsub(dp, dpp, dp2, dpp2) == True{} : Bool},
    +h: {Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K, String.append(p, "/"), ns, NS, dp, dpp)) == True{} : Bool},
    ih: @+hr: {F22.kdpu(g, S, K, String.append(p, "/"), ns, NS, dp, dpp) == True{} : Bool} -> {F22.kdpu(g, S, K, String.append(p, "/"), ns, NS, dp2, dpp2) == True{} : Bool})
    -> {Bool.and(F21A.ppm(dp2, dpp2, i, j, p), F22.kdpu(g, S, K, String.append(p, "/"), ns, NS, dp2, dpp2)) == True{} : Bool}:
  +P = String.append(p, "/")
  F11.ANDT(F21A.ppm(dp2, dpp2, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp2, dpp2),
    F21B.PPM_SUB(dp, dpp, dp2, dpp2, i, j, p, hs, F1.andl(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp, dpp), h)),
    ih(F1.andr(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp, dpp), h)))

def KDPU_PS(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>,
    +hs: {F21B.ppsub(dp, dpp, dp2, dpp2) == True{} : Bool},
    +h: {F22.kdpu(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool}) -> {F22.kdpu(f, ks, kt, pre, ns, NS, dp2, dpp2) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+(+g), Con{Fs.Kid{n, +i}, +r}, Nil{}:
      F21B.PK1(F22.is_dev(M.nget(ns, i)), F22.kdpu(1n+g, r, [], pre, ns, NS, dp, dpp), True{}, F22.kdpu(1n+g, r, [], pre, ns, NS, dp2, dpp2), True{}, h,
        +e => KDPU_PS(1n+g, r, [], pre, ns, NS, dp, dpp, dp2, dpp2, hs, e), +e => e)
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = String.append(p, "/")
      +S = M.subkids(M.nget(ns, i))
      +K = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +V = F22.is_dev(M.nget(ns, i))
      +k2 = {Con{Fs.Kid{n2, j}, r2} : List<&2, Fs.Kid>}
      +X1 = Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp, dpp))
      +X2 = Bool.and(F21A.ppm(dp2, dpp2, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp2, dpp2))
      +R1 = F22.kdpu(1n+g, r, r2, pre, ns, NS, dp, dpp)
      +R2 = F22.kdpu(1n+g, r, r2, pre, ns, NS, dp2, dpp2)
      F21B.PK1(V, F22.kdpu(1n+g, r, k2, pre, ns, NS, dp, dpp), Bool.and(Bool.pick(Bool, D, X1, True{}), R1),
        F22.kdpu(1n+g, r, k2, pre, ns, NS, dp2, dpp2), Bool.and(Bool.pick(Bool, D, X2, True{}), R2), h,
        +e => KDPU_PS(1n+g, r, k2, pre, ns, NS, dp, dpp, dp2, dpp2, hs, e),
        +e => F11.ANDT(Bool.pick(Bool, D, X2, True{}), R2,
          F21B.PK1(D, X1, True{}, X2, True{}, F1.andl(Bool.pick(Bool, D, X1, True{}), R1, e),
            +e2 => KPU.d(g, S, K, i, j, p, ns, NS, dp, dpp, dp2, dpp2, hs, e2, +hr => KDPU_PS(g, S, K, P, ns, NS, dp, dpp, dp2, dpp2, hs, hr)),
            +e2 => e2),
          KDPU_PS(1n+g, r, r2, pre, ns, NS, dp, dpp, dp2, dpp2, hs, F1.andr(Bool.pick(Bool, D, X1, True{}), R1, e))))

def KDPU_PUSH(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +s: Nat, +t: Nat, +q: String,
    +h: {F22.kdpu(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool})
    -> {F22.kdpu(f, ks, kt, pre, ns, NS, F13.Ip{s, t} <> dp, q <> dpp) == True{} : Bool}:
  KDPU_PS(f, ks, kt, pre, ns, NS, dp, dpp, F13.Ip{s, t} <> dp, q <> dpp, F21B.PPSUB_PUSH(dp, dpp, F13.Ip{s, t}, q), h)

# to a world with the same slice
# ------------------------------

def KNU.d(+g: Nat, +S: List<&2, Fs.Kid>, +i: Nat, +j: Nat, +p: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im0: List<&2, F13.Ip>, +dp0: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>},
    +hk: {Bool.and(F18.kd0(j, NS, A, B, dp0, i), F22.krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im0, dp0, A, B)) == True{} : Bool},
    +h: {Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp)) == True{} : Bool},
    ih: @+hr: {F22.krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im0, dp0, A, B) == True{} : Bool} -> @+hp: {F22.kdpu(g, S, M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp) == True{} : Bool}
      -> {F22.kdpu(g, S, M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS2, dp, dpp) == True{} : Bool})
    -> {Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, M.kids_of(M.nget(NS2, j)), String.append(p, "/"), ns, NS2, dp, dpp)) == True{} : Bool}:
  +P = String.append(p, "/")
  +K = M.kids_of(M.nget(NS, j))
  +h0 = F1.andl(F18.kd0(j, NS, A, B, dp0, i), F22.krelu(g, S, K, ns, NS, im0, dp0, A, B), hk)
  +hr = F1.andr(F18.kd0(j, NS, A, B, dp0, i), F22.krelu(g, S, K, ns, NS, im0, dp0, A, B), hk)
  +hin = F1.andr(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B), F1.andl(Bool.and(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B)), Bool.and(F18.pmem(dp0, i, j), F9.ksorted(K)), h0))
  +e = F17.SL_GET(A, B, NS2, NS, j, hs, F18.INR_LO(j, A, B, hin), F18.INR_HI(j, A, B, hin))
  +ek = Equal.cong(Fs.Node, Bool, z => F22.kdpu(g, S, M.kids_of(z), P, ns, NS2, dp, dpp), M.nget(NS2, j), M.nget(NS, j), e)
  F11.ANDT(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, M.kids_of(M.nget(NS2, j)), P, ns, NS2, dp, dpp),
    F1.andl(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp, dpp), h),
    Equal.trans(Bool, F22.kdpu(g, S, M.kids_of(M.nget(NS2, j)), P, ns, NS2, dp, dpp), F22.kdpu(g, S, K, P, ns, NS2, dp, dpp), True{}, ek,
      ih(hr, F1.andr(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K, P, ns, NS, dp, dpp), h))))

def KDPU_NS(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +im0: List<&2, F13.Ip>, +dp0: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>},
    +hk: {F22.krelu(f, ks, kt, ns, NS, im0, dp0, A, B) == True{} : Bool},
    +h: {F22.kdpu(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool}) -> {F22.kdpu(f, ks, kt, pre, ns, NS2, dp, dpp) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+(+g), Con{Fs.Kid{n, +i}, +r}, Nil{}:
      F21B.PK2(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, r, [], ns, NS, im0, dp0, A, B), False{},
        F22.kdpu(1n+g, r, [], pre, ns, NS, dp, dpp), True{}, F22.kdpu(1n+g, r, [], pre, ns, NS2, dp, dpp), True{}, hk, h,
        +k => +e => KDPU_NS(1n+g, r, [], pre, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, k, e), +k => +e => e)
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = String.append(p, "/")
      +S = M.subkids(M.nget(ns, i))
      +K1 = M.kids_of(M.nget(NS, j))
      +K2 = M.kids_of(M.nget(NS2, j))
      +D = M.is_dir(M.nget(ns, i))
      +V = F22.is_dev(M.nget(ns, i))
      +k2 = {Con{Fs.Kid{n2, j}, r2} : List<&2, Fs.Kid>}
      +KX = Bool.and(F18.kd0(j, NS, A, B, dp0, i), F22.krelu(g, S, K1, ns, NS, im0, dp0, A, B))
      +KN = F18.knd(i, j, ns, im0)
      +KP = Bool.pick(Bool, D, KX, KN)
      +KR = F22.krelu(1n+g, r, r2, ns, NS, im0, dp0, A, B)
      +X1 = Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K1, P, ns, NS, dp, dpp))
      +X2 = Bool.and(F21A.ppm(dp, dpp, i, j, p), F22.kdpu(g, S, K2, P, ns, NS2, dp, dpp))
      +R1 = F22.kdpu(1n+g, r, r2, pre, ns, NS, dp, dpp)
      +R2 = F22.kdpu(1n+g, r, r2, pre, ns, NS2, dp, dpp)
      F21B.PK2(V, F22.krelu(1n+g, r, k2, ns, NS, im0, dp0, A, B), Bool.and(Bool.and(String.eq(n, n2), KP), KR),
        F22.kdpu(1n+g, r, k2, pre, ns, NS, dp, dpp), Bool.and(Bool.pick(Bool, D, X1, True{}), R1),
        F22.kdpu(1n+g, r, k2, pre, ns, NS2, dp, dpp), Bool.and(Bool.pick(Bool, D, X2, True{}), R2), hk, h,
        +k => +e => KDPU_NS(1n+g, r, k2, pre, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, k, e),
        +k => +e => F11.ANDT(Bool.pick(Bool, D, X2, True{}), R2,
          F21B.PK2(D, KX, KN, X1, True{}, X2, True{}, F1.andr(String.eq(n, n2), KP, F1.andl(Bool.and(String.eq(n, n2), KP), KR, k)),
            F1.andl(Bool.pick(Bool, D, X1, True{}), R1, e),
            +k3 => +e3 => KNU.d(g, S, i, j, p, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, k3, e3,
              +hr => +hp => KDPU_NS(g, S, K1, P, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, hr, hp)),
            +k3 => +e3 => e3),
          KDPU_NS(1n+g, r, r2, pre, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, F1.andr(Bool.and(String.eq(n, n2), KP), KR, k),
            F1.andr(Bool.pick(Bool, D, X1, True{}), R1, e))))

def KDPU_TR2(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +dp2: List<&2, F13.Ip>, +dpp2: List<&2, String>, +im0: List<&2, F13.Ip>, +dp0: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>},
    +hp: {F21B.ppsub(dp, dpp, dp2, dpp2) == True{} : Bool},
    +hk: {F22.krelu(f, ks, kt, ns, NS, im0, dp0, A, B) == True{} : Bool},
    +h: {F22.kdpu(f, ks, kt, pre, ns, NS, dp, dpp) == True{} : Bool}) -> {F22.kdpu(f, ks, kt, pre, ns, NS2, dp2, dpp2) == True{} : Bool}:
  KDPU_PS(f, ks, kt, pre, ns, NS2, dp, dpp, dp2, dpp2, hp, KDPU_NS(f, ks, kt, pre, ns, NS, NS2, dp, dpp, im0, dp0, A, B, hs, hk, h))

# shapes
# ------

def KDPU_SH(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +e: {F24.shl(NS2) == F24.shl(NS) : List<&2, Fs.Node>})
    -> {F22.kdpu(f, ks, kt, pre, ns, NS2, dp, dpp) == F22.kdpu(f, ks, kt, pre, ns, NS, dp, dpp) : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+(+g), Con{Fs.Kid{n, +i}, +r}, Nil{}:
      Equal.cong(Bool, Bool, z => Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), z, True{}), F22.kdpu(1n+g, r, [], pre, ns, NS2, dp, dpp), F22.kdpu(1n+g, r, [], pre, ns, NS, dp, dpp),
        KDPU_SH(1n+g, r, [], pre, ns, NS2, NS, dp, dpp, e))
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = String.append(p, "/")
      +S = M.subkids(M.nget(ns, i))
      +K2 = M.kids_of(M.nget(NS2, j))
      +K1 = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +V = F22.is_dev(M.nget(ns, i))
      +k2 = {Con{Fs.Kid{n2, j}, r2} : List<&2, Fs.Kid>}
      +Q = F21A.ppm(dp, dpp, i, j, p)
      +X2 = Bool.and(Q, F22.kdpu(g, S, K2, P, ns, NS2, dp, dpp))
      +X1 = Bool.and(Q, F22.kdpu(g, S, K1, P, ns, NS, dp, dpp))
      +R2 = F22.kdpu(1n+g, r, r2, pre, ns, NS2, dp, dpp)
      +R1 = F22.kdpu(1n+g, r, r2, pre, ns, NS, dp, dpp)
      +Y2 = F22.kdpu(1n+g, r, k2, pre, ns, NS2, dp, dpp)
      +Y1 = F22.kdpu(1n+g, r, k2, pre, ns, NS, dp, dpp)
      +eX = Equal.trans(Bool, X2, Bool.and(Q, F22.kdpu(g, S, K2, P, ns, NS, dp, dpp)), X1,
        Equal.cong(Bool, Bool, z => Bool.and(Q, z), F22.kdpu(g, S, K2, P, ns, NS2, dp, dpp), F22.kdpu(g, S, K2, P, ns, NS, dp, dpp), KDPU_SH(g, S, K2, P, ns, NS2, NS, dp, dpp, e)),
        Equal.cong(List<&2, Fs.Kid>, Bool, z => Bool.and(Q, F22.kdpu(g, S, z, P, ns, NS, dp, dpp)), K2, K1, F24.SHE_K(NS2, NS, j, e)))
      +eY = KDPU_SH(1n+g, r, k2, pre, ns, NS2, NS, dp, dpp, e)
      +eR = KDPU_SH(1n+g, r, r2, pre, ns, NS2, NS, dp, dpp, e)
      Equal.trans(Bool, Bool.pick(Bool, V, Y2, Bool.and(Bool.pick(Bool, D, X2, True{}), R2)), Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, X2, True{}), R2)),
        Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, X1, True{}), R1)),
        Equal.cong(Bool, Bool, z => Bool.pick(Bool, V, z, Bool.and(Bool.pick(Bool, D, X2, True{}), R2)), Y2, Y1, eY),
        Equal.trans(Bool, Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, X2, True{}), R2)), Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, X1, True{}), R2)),
          Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, X1, True{}), R1)),
          Equal.cong(Bool, Bool, z => Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, z, True{}), R2)), X2, X1, eX),
          Equal.cong(Bool, Bool, z => Bool.pick(Bool, V, Y1, Bool.and(Bool.pick(Bool, D, X1, True{}), z)), R2, R1, eR)))

def KDPU_FINW(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +w: Fs.World,
    +dp: List<&2, F13.Ip>, +dpp: List<&2, String>, +h: {F24.adir(ans, Fs.nodes(w)) == True{} : Bool})
    -> {F22.kdpu(f, ks, kt, pre, ns, Fs.nodes(F13.finw(dfs, ans, w)), dp, dpp) == F22.kdpu(f, ks, kt, pre, ns, Fs.nodes(w), dp, dpp) : Bool}:
  KDPU_SH(f, ks, kt, pre, ns, Fs.nodes(F13.finw(dfs, ans, w)), Fs.nodes(w), dp, dpp, F24.SH_FINW(dfs, ans, w, h))

# krelu's own moves
# -----------------

def KTU.d(+g: Nat, +S: List<&2, Fs.Kid>, +i: Nat, +j: Nat, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>}, +hp: {F26.psub(dp, dp2) == True{} : Bool},
    +h: {Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B)) == True{} : Bool},
    ih: @+hr: {F22.krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B) == True{} : Bool} -> {F22.krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS2, im2, dp2, A, B) == True{} : Bool})
    -> {Bool.and(F18.kd0(j, NS2, A, B, dp2, i), F22.krelu(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B)) == True{} : Bool}:
  +K = M.kids_of(M.nget(NS, j))
  +h0 = F1.andl(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A, B), h)
  +hr = F1.andr(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A, B), h)
  +hin = F1.andr(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B), F1.andl(Bool.and(M.is_dir(M.nget(NS, j)), F18.inr(j, A, B)), Bool.and(F18.pmem(dp, i, j), F9.ksorted(K)), h0))
  +e = F17.SL_GET(A, B, NS2, NS, j, hs, F18.INR_LO(j, A, B, hin), F18.INR_HI(j, A, B, hin))
  +ek = Equal.cong(Fs.Node, Bool, z => F22.krelu(g, S, M.kids_of(z), ns, NS2, im2, dp2, A, B), M.nget(NS2, j), M.nget(NS, j), e)
  F11.ANDT(F18.kd0(j, NS2, A, B, dp2, i), F22.krelu(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B),
    F26.KD0_TR2(j, NS, NS2, A, B, dp, dp2, i, e, hp, h0),
    Equal.trans(Bool, F22.krelu(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B), F22.krelu(g, S, K, ns, NS2, im2, dp2, A, B), True{}, ek, ih(hr)))

# KRELU_TR2: F26.KREL_TR2 for krelu
def KRELU_TR2(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>,
    +im: List<&2, F13.Ip>, +im2: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +dp2: List<&2, F13.Ip>, +A: Nat, +B: Nat,
    +hs: {F17.sl(A, B, NS2) == F17.sl(A, B, NS) : List<&2, Fs.Node>}, +hi: {F17.ipre(im, im2) == True{} : Bool}, +hp: {F26.psub(dp, dp2) == True{} : Bool},
    +h: {F22.krelu(f, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}) -> {F22.krelu(f, ks, kt, ns, NS2, im2, dp2, A, B) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({F22.krelu(1n+g, Nil{}, Con{y, r2}, ns, NS2, im2, dp2, A, B) == True{} : Bool}, h)
    case 1n+(+g), Con{Fs.Kid{n, +i}, +r}, Nil{}:
      F21B.PK1(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, r, [], ns, NS, im, dp, A, B), False{}, F22.krelu(1n+g, r, [], ns, NS2, im2, dp2, A, B), False{}, h,
        +e => KRELU_TR2(1n+g, r, [], ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, e), +e => e)
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +D = M.is_dir(M.nget(ns, i))
      +V = F22.is_dev(M.nget(ns, i))
      +k2 = {Con{Fs.Kid{n2, j}, r2} : List<&2, Fs.Kid>}
      +E = String.eq(n, n2)
      +X1 = Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, M.kids_of(M.nget(NS, j)), ns, NS, im, dp, A, B))
      +X2 = Bool.and(F18.kd0(j, NS2, A, B, dp2, i), F22.krelu(g, S, M.kids_of(M.nget(NS2, j)), ns, NS2, im2, dp2, A, B))
      +N1 = F18.knd(i, j, ns, im)
      +N2 = F18.knd(i, j, ns, im2)
      +P1 = Bool.pick(Bool, D, X1, N1)
      +P2 = Bool.pick(Bool, D, X2, N2)
      +R1 = F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B)
      +R2 = F22.krelu(1n+g, r, r2, ns, NS2, im2, dp2, A, B)
      F21B.PK1(V, F22.krelu(1n+g, r, k2, ns, NS, im, dp, A, B), Bool.and(Bool.and(E, P1), R1),
        F22.krelu(1n+g, r, k2, ns, NS2, im2, dp2, A, B), Bool.and(Bool.and(E, P2), R2), h,
        +e => KRELU_TR2(1n+g, r, k2, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, e),
        +e => F11.ANDT(Bool.and(E, P2), R2,
          F11.ANDT(E, P2, F1.andl(E, P1, F1.andl(Bool.and(E, P1), R1, e)),
            F21B.PK1(D, X1, N1, X2, N2, F1.andr(E, P1, F1.andl(Bool.and(E, P1), R1, e)),
              +e2 => KTU.d(g, S, i, j, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hp, e2,
                +hr => KRELU_TR2(g, S, M.kids_of(M.nget(NS, j)), ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, hr)),
              +e2 => F18.KND_TR(i, j, ns, im, im2, hi, e2))),
          KRELU_TR2(1n+g, r, r2, ns, NS, NS2, im, im2, dp, dp2, A, B, hs, hi, hp, F1.andr(Bool.and(E, P1), R1, e))))

# KRELU_WIDEN: F24.KREL_WIDEN for krelu
def KRELU_WIDEN(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>,
    +A: Nat, +B: Nat, +A2: Nat, +B2: Nat, +ha: {Nat.is_lt(A, A2) == False{} : Bool}, +hb: {Nat.is_lt(B2, B) == False{} : Bool},
    +h: {F22.krelu(f, ks, kt, ns, NS, im, dp, A, B) == True{} : Bool}) -> {F22.krelu(f, ks, kt, ns, NS, im, dp, A2, B2) == True{} : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      Arr.C1.Bool.clash.ft({F22.krelu(1n+g, Nil{}, Con{y, r2}, ns, NS, im, dp, A2, B2) == True{} : Bool}, h)
    case 1n+(+g), Con{Fs.Kid{n, +i}, +r}, Nil{}:
      F21B.PK1(F22.is_dev(M.nget(ns, i)), F22.krelu(1n+g, r, [], ns, NS, im, dp, A, B), False{}, F22.krelu(1n+g, r, [], ns, NS, im, dp, A2, B2), False{}, h,
        +e => KRELU_WIDEN(1n+g, r, [], ns, NS, im, dp, A, B, A2, B2, ha, hb, e), +e => e)
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +K = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +V = F22.is_dev(M.nget(ns, i))
      +k2 = {Con{Fs.Kid{n2, j}, r2} : List<&2, Fs.Kid>}
      +E = String.eq(n, n2)
      +N = F18.knd(i, j, ns, im)
      +X1 = Bool.and(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A, B))
      +X2 = Bool.and(F18.kd0(j, NS, A2, B2, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A2, B2))
      +P1 = Bool.pick(Bool, D, X1, N)
      +P2 = Bool.pick(Bool, D, X2, N)
      +R1 = F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B)
      +R2 = F22.krelu(1n+g, r, r2, ns, NS, im, dp, A2, B2)
      F21B.PK1(V, F22.krelu(1n+g, r, k2, ns, NS, im, dp, A, B), Bool.and(Bool.and(E, P1), R1),
        F22.krelu(1n+g, r, k2, ns, NS, im, dp, A2, B2), Bool.and(Bool.and(E, P2), R2), h,
        +e => KRELU_WIDEN(1n+g, r, k2, ns, NS, im, dp, A, B, A2, B2, ha, hb, e),
        +e => F11.ANDT(Bool.and(E, P2), R2,
          F11.ANDT(E, P2, F1.andl(E, P1, F1.andl(Bool.and(E, P1), R1, e)),
            F21B.PK1(D, X1, N, X2, N, F1.andr(E, P1, F1.andl(Bool.and(E, P1), R1, e)),
              +e2 => F11.ANDT(F18.kd0(j, NS, A2, B2, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A2, B2),
                F24.KD0_W(j, NS, A, B, A2, B2, dp, i, ha, hb, F1.andl(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A, B), e2)),
                KRELU_WIDEN(g, S, K, ns, NS, im, dp, A, B, A2, B2, ha, hb, F1.andr(F18.kd0(j, NS, A, B, dp, i), F22.krelu(g, S, K, ns, NS, im, dp, A, B), e2))),
              +e2 => e2)),
          KRELU_WIDEN(1n+g, r, r2, ns, NS, im, dp, A, B, A2, B2, ha, hb, F1.andr(Bool.and(E, P1), R1, e))))

# KRELU_SH: F24.KREL_SH for krelu
def KRELU_SH(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +NS2: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>,
    +A: Nat, +B: Nat, +e: {F24.shl(NS2) == F24.shl(NS) : List<&2, Fs.Node>})
    -> {F22.krelu(f, ks, kt, ns, NS2, im, dp, A, B) == F22.krelu(f, ks, kt, ns, NS, im, dp, A, B) : Bool}:
  match f, ks, kt:
    case 0n, ks, kt:
      {==}
    case 1n+g, Nil{}, Nil{}:
      {==}
    case 1n+g, Nil{}, Con{y, r2}:
      {==}
    case 1n+(+g), Con{Fs.Kid{n, +i}, +r}, Nil{}:
      Equal.cong(Bool, Bool, z => Bool.pick(Bool, F22.is_dev(M.nget(ns, i)), z, False{}), F22.krelu(1n+g, r, [], ns, NS2, im, dp, A, B), F22.krelu(1n+g, r, [], ns, NS, im, dp, A, B),
        KRELU_SH(1n+g, r, [], ns, NS2, NS, im, dp, A, B, e))
    case 1n+(+g), Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{+n2, +j}, +r2}:
      +S = M.subkids(M.nget(ns, i))
      +K2 = M.kids_of(M.nget(NS2, j))
      +K1 = M.kids_of(M.nget(NS, j))
      +D = M.is_dir(M.nget(ns, i))
      +V = F22.is_dev(M.nget(ns, i))
      +k2 = {Con{Fs.Kid{n2, j}, r2} : List<&2, Fs.Kid>}
      +E = String.eq(n, n2)
      +N = F18.knd(i, j, ns, im)
      +d2 = F18.kd0(j, NS2, A, B, dp, i)
      +d1 = F18.kd0(j, NS, A, B, dp, i)
      +X2 = Bool.and(d2, F22.krelu(g, S, K2, ns, NS2, im, dp, A, B))
      +X1 = Bool.and(d1, F22.krelu(g, S, K1, ns, NS, im, dp, A, B))
      +R2 = F22.krelu(1n+g, r, r2, ns, NS2, im, dp, A, B)
      +R1 = F22.krelu(1n+g, r, r2, ns, NS, im, dp, A, B)
      +Y2 = F22.krelu(1n+g, r, k2, ns, NS2, im, dp, A, B)
      +Y1 = F22.krelu(1n+g, r, k2, ns, NS, im, dp, A, B)
      +eX = Equal.trans(Bool, X2, Bool.and(d1, F22.krelu(g, S, K2, ns, NS2, im, dp, A, B)), X1,
        Equal.cong(Bool, Bool, z => Bool.and(z, F22.krelu(g, S, K2, ns, NS2, im, dp, A, B)), d2, d1, F24.KD0_SH(j, NS2, NS, A, B, dp, i, e)),
        Equal.trans(Bool, Bool.and(d1, F22.krelu(g, S, K2, ns, NS2, im, dp, A, B)), Bool.and(d1, F22.krelu(g, S, K2, ns, NS, im, dp, A, B)), X1,
          Equal.cong(Bool, Bool, z => Bool.and(d1, z), F22.krelu(g, S, K2, ns, NS2, im, dp, A, B), F22.krelu(g, S, K2, ns, NS, im, dp, A, B), KRELU_SH(g, S, K2, ns, NS2, NS, im, dp, A, B, e)),
          Equal.cong(List<&2, Fs.Kid>, Bool, z => Bool.and(d1, F22.krelu(g, S, z, ns, NS, im, dp, A, B)), K2, K1, F24.SHE_K(NS2, NS, j, e))))
      +eY = KRELU_SH(1n+g, r, k2, ns, NS2, NS, im, dp, A, B, e)
      +eR = KRELU_SH(1n+g, r, r2, ns, NS2, NS, im, dp, A, B, e)
      Equal.trans(Bool, Bool.pick(Bool, V, Y2, Bool.and(Bool.and(E, Bool.pick(Bool, D, X2, N)), R2)), Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, X2, N)), R2)),
        Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), R1)),
        Equal.cong(Bool, Bool, z => Bool.pick(Bool, V, z, Bool.and(Bool.and(E, Bool.pick(Bool, D, X2, N)), R2)), Y2, Y1, eY),
        Equal.trans(Bool, Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, X2, N)), R2)), Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), R2)),
          Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), R1)),
          Equal.cong(Bool, Bool, z => Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, z, N)), R2)), X2, X1, eX),
          Equal.cong(Bool, Bool, z => Bool.pick(Bool, V, Y1, Bool.and(Bool.and(E, Bool.pick(Bool, D, X1, N)), z)), R2, R1, eR)))

def KRELU_FINW(+f: Nat, +ks: List<&2, Fs.Kid>, +kt: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +dfs: List<&2, M.Df>, +ans: List<&2, F13.Ip>, +w: Fs.World,
    +im: List<&2, F13.Ip>, +dp: List<&2, F13.Ip>, +A: Nat, +B: Nat, +h: {F24.adir(ans, Fs.nodes(w)) == True{} : Bool})
    -> {F22.krelu(f, ks, kt, ns, Fs.nodes(F13.finw(dfs, ans, w)), im, dp, A, B) == F22.krelu(f, ks, kt, ns, Fs.nodes(w), im, dp, A, B) : Bool}:
  KRELU_SH(f, ks, kt, ns, Fs.nodes(F13.finw(dfs, ans, w)), Fs.nodes(w), im, dp, A, B, F24.SH_FINW(dfs, ans, w, h))
