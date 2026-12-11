# fsm21b's moves for the non-root certificate kdpu (fsm22: kdp skipping
# source devices, as krelu does): KDPU_PS / KDPU_PUSH (longer pair lists,
# ppsub), KDPU_NS (same slice [A, B), with krelu at [A, B)), KDPU_TR2,
# KDPU_SH (Bool equation over shapes), KDPU_FINW.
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
