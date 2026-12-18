# bridge XMETA, layer 8: rec_go over the writer's records. One record
# rec(k, v) = "L k=v\n" (k without '=', |k| + |v| below 65560) in front of
# T: rec_go reads its length L, sets k to v (px_set) and goes on at T
# (RSTEP). A list of conditional records (RL: c, k, v): rec_go with fuel
# F >= their count reads them all (RGOF), and on nothing left it changes
# nothing (RE). With n = |records| as a U32 and every record at least 8
# bytes, (n >> 3) + 1 is enough fuel (RALL).
# rcap(l) (65600 a record) is the value of its U32 sum rcu(l) when no
# partial sum reaches 2^24 (RCN), so its closed bound is a word's.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ../../bend2-libs/ustar/proof/px.bend as PX
import ../../bend2-libs/ustar/proof/dg.bend as DGL
import ./rx5.bend as R5
import ./rx6.bend as R6
import ./rx7.bend as R7
import ./ub.bend as UB

# Records
# -------

# conditional records: c, key, value
type RL is Data:
  RNil{}
  RCon{c: Bool, k: String, v: String, t: RL}

def rcat(l: RL) -> String:
  match l:
    case RNil{}:
      ""
    case RCon{c, k, v, t}:
      String.append(Hd.pick_s(c, Hd.rec(k, v), ""), rcat(t))

def rpx(c: Bool, +k: String, +v: String, +m: Hd.Mh) -> Hd.Mh:
  match c:
    case True{}:
      Tar.px_set(k, v, m)
    case False{}:
      m

def rapp(l: RL, +m: Hd.Mh) -> Hd.Mh:
  match l:
    case RNil{}:
      m
    case RCon{c, k, v, t}:
      rapp(t, rpx(c, k, v, m))

def rcnt1(c: Bool, +n: Nat) -> Nat:
  match c:
    case True{}:
      1n+n
    case False{}:
      n

def cnt(l: RL) -> Nat:
  match l:
    case RNil{}:
      0n
    case RCon{c, k, v, t}:
      rcnt1(c, cnt(t))

# no '=' in a key
def noeq(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(Bool.not(U32.is_eq(c, 61)), noeq(t))

def rok1(c: Bool, +k: String, +v: String) -> Bool:
  match c:
    case True{}:
      +kv = Nat.add(String.length(k), String.length(v))
      Bool.and(noeq(k), Bool.and(Nat.is_lt(kv, 65560n), Nat.is_lt(3n, kv)))
    case False{}:
      True{}

def rok(l: RL) -> Bool:
  match l:
    case RNil{}:
      True{}
    case RCon{c, k, v, t}:
      Bool.and(rok1(c, k, v), rok(t))

# Arithmetic
# ----------

def NA3(c: Nat) -> {1n+(1n+Nat.add(c, 1n)) == Nat.add(c, 3n) : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, 1n+(1n+Nat.add(q, 1n)), Nat.add(q, 3n), NA3(q))

def NA(a: Nat, +c: Nat) -> {1n+Nat.add(a, 1n+Nat.add(c, 1n)) == Nat.add(Nat.add(a, c), 3n) : Nat}:
  match a:
    case 0n:
      NA3(c)
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(q, 1n+Nat.add(c, 1n)), Nat.add(Nat.add(q, c), 3n), NA(q, c))

def NID(+R0: Nat, +a: Nat, +c: Nat) -> {Nat.add(Nat.add(1n+R0, 0n), 1n+Nat.add(a, 1n+Nat.add(c, 1n))) == Nat.add(1n+R0, Nat.add(Nat.add(a, c), 3n)) : Nat}:
  +W = Nat.add(1n, Nat.add(a, 1n+Nat.add(c, 1n)))
  +Z = Nat.add(Nat.add(a, c), 3n)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, W), Nat.add(R0, 0n), R0, Arr.C4.Nat.add_zero(R0))
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(R0, z), W, Z, NA(a, c))
  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(R0, 0n), W), Nat.add(R0, Z), Equal.trans(Nat, Nat.add(Nat.add(R0, 0n), W), Nat.add(R0, W), Nat.add(R0, Z), e1, e2))

# One record
# ----------

# the record's base, k and v below 65560 bytes together
def EB(+k: String, +v: String, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}) -> {U32.to_nat((Hd.slen(k) + Hd.slen(v) + 3 : U32)) == Nat.add(Nat.add(String.length(k), String.length(v)), 3n) : Nat}:
  +K = String.length(k)
  +V = String.length(v)
  +KV = Nat.add(K, V)
  +sk = Hd.slen(k)
  +sv = Hd.slen(v)
  +hk = Arr.BP.lt.trans(K, 65560n, Lk.Bd(15n), Arr.V.Lt.mono(K, V, 65560n, hb), {==})
  +hv = Arr.BP.lt.trans(V, 65560n, Lk.Bd(15n), Nt.le.lt(V, KV, 65560n, Nt.le.addl(K, V), hb), {==})
  +ek = R5.SLW(k, 15n, {==}, hk)
  +ev = R5.SLW(v, 15n, {==}, hv)
  +eX = Equal.trans(Nat, Nat.add(U32.to_nat(sk), U32.to_nat(sv)), Nat.add(K, U32.to_nat(sv)), KV, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(sv)), U32.to_nat(sk), K, ek), Equal.cong(Nat, Nat, z => Nat.add(K, z), U32.to_nat(sv), V, ev))
  +e2 = DGL.UADD(sk, sv, KV, eX, 15n, {==}, Arr.BP.lt.trans(KV, 65560n, Lk.Bd(15n), hb, {==}))
  +eX3 = Equal.trans(Nat, Nat.add(U32.to_nat((sk + sv : U32)), U32.to_nat(3)), Nat.add(KV, U32.to_nat(3)), Nat.add(KV, 3n), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(3)), U32.to_nat((sk + sv : U32)), KV, e2), {==})
  +hZ = Arr.BP.lt.trans(Nat.add(KV, 3n), Nat.add(65560n, 3n), Lk.Bd(15n), Nt.lt.add2(KV, 65560n, 3n, 3n, hb, {==}), {==})
  DGL.UADD((sk + sv : U32), 3, Nat.add(KV, 3n), eX3, 15n, {==}, hZ)

def HBB(+k: String, +v: String, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat((Hd.slen(k) + Hd.slen(v) + 3 : U32)), 11n), Lk.Bd(15n)) == True{} : Bool}:
  +KV = Nat.add(String.length(k), String.length(v))
  +Z = Nat.add(KV, 3n)
  +b = (Hd.slen(k) + Hd.slen(v) + 3 : U32)
  +hZ = Nt.lt.add2(KV, 65560n, 3n, 3n, hb, {==})
  +h11 = Arr.BP.lt.trans(Nat.add(Z, 11n), Nat.add(Nat.add(65560n, 3n), 11n), Lk.Bd(15n), Nt.lt.add2(Z, Nat.add(65560n, 3n), 11n, 11n, hZ, {==}), {==})
  Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(b), 11n), Lk.Bd(15n)), Nat.is_lt(Nat.add(Z, 11n), Lk.Bd(15n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, 11n), Lk.Bd(15n)), U32.to_nat(b), Z, EB(k, v, hb)), h11)

# the record's length
def ELEN(+k: String, +v: String, +R0: Nat, +hr: {U32.to_nat(Ustar.ndigits(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32)))) == 1n+R0 : Nat}) -> {String.length(Hd.rec(k, v)) == Nat.add(1n+R0, Nat.add(Nat.add(String.length(k), String.length(v)), 3n)) : Nat}:
  +L = Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))
  +K = U32.to_nat(Ustar.ndigits(L))
  +X = Ustar.decw(K, L, SNil{})
  +B = String.append(k, String.append("=", String.append(v, "\n")))
  +Y = String.append(" ", B)
  +W = Nat.add(1n, Nat.add(String.length(k), 1n+Nat.add(String.length(v), 1n)))
  +eB = Equal.trans(Nat, String.length(B), Nat.add(String.length(k), String.length(String.append("=", String.append(v, "\n")))), Nat.add(String.length(k), 1n+Nat.add(String.length(v), 1n)), T1.slen.app(k, String.append("=", String.append(v, "\n"))), Equal.cong(Nat, Nat, z => Nat.add(String.length(k), 1n+z), String.length(String.append(v, "\n")), Nat.add(String.length(v), 1n), T1.slen.app(v, "\n")))
  +eX = Equal.trans(Nat, String.length(X), Nat.add(K, 0n), Nat.add(1n+R0, 0n), PX.len.w(K, L, SNil{}), Equal.cong(Nat, Nat, z => Nat.add(z, 0n), K, 1n+R0, hr))
  +e1 = T1.slen.app(X, Y)
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(z, String.length(Y)), String.length(X), Nat.add(1n+R0, 0n), eX)
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(1n+R0, 0n), 1n+z), String.length(B), Nat.add(String.length(k), 1n+Nat.add(String.length(v), 1n)), eB)
  Equal.trans(Nat, String.length(String.append(X, Y)), Nat.add(String.length(X), String.length(Y)), Nat.add(1n+R0, Nat.add(Nat.add(String.length(k), String.length(v)), 3n)), e1,
    Equal.trans(Nat, Nat.add(String.length(X), String.length(Y)), Nat.add(Nat.add(1n+R0, 0n), String.length(Y)), Nat.add(1n+R0, Nat.add(Nat.add(String.length(k), String.length(v)), 3n)), e2,
      Equal.trans(Nat, Nat.add(Nat.add(1n+R0, 0n), String.length(Y)), Nat.add(Nat.add(1n+R0, 0n), W), Nat.add(1n+R0, Nat.add(Nat.add(String.length(k), String.length(v)), 3n)), e3, NID(R0, String.length(k), String.length(v)))))

# a nonempty string's first byte decides head_digit_dec
def HDA(A: String, +T: String, +n: Nat, +h: {String.length(A) == 1n+n : Nat}) -> {Ustar.head_digit_dec(String.append(A, T)) == Ustar.head_digit_dec(A) : Bool}:
  match A:
    case SNil{}:
      Arr.C1.Bool.clash.ft({Ustar.head_digit_dec(String.append(SNil{}, T)) == Ustar.head_digit_dec(SNil{}) : Bool}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), 0n, 1n+n, h))
    case SCon{Chr{+c}, +t}:
      {==}

# key_go over a key without '='
def KG(k: String, +V: String, +acc: String, +h: {noeq(k) == True{} : Bool}) -> {Tar.key_go(String.append(k, String.append("=", V)), acc, Ustar.head_is(String.append(k, String.append("=", V)), 61)) == (Ustar.srev(Ustar.srev(k, acc), ""), V) : String & String}:
  match k:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +t}:
      +nf = PX.notT(U32.is_eq(c, 61), Arr.BP.and.l(Bool.not(U32.is_eq(c, 61)), noeq(t), h))
      %Equal.sym(Bool, U32.is_eq(c, 61), False{}, nf) : {Tar.key_go(SCon{Chr{c}, String.append(t, String.append("=", V))}, acc, _) == (Ustar.srev(Ustar.srev(SCon{Chr{c}, t}, acc), ""), V) : String & String}
      KG(t, V, SCon{Chr{c}, acc}, Arr.BP.and.r(Bool.not(U32.is_eq(c, 61)), noeq(t), h))

def KG0(+k: String, +V: String, +h: {noeq(k) == True{} : Bool}) -> {Tar.key_go(String.append(k, String.append("=", V)), "", Ustar.head_is(String.append(k, String.append("=", V)), 61)) == (k, V) : String & String}:
  Equal.trans(String & String, Tar.key_go(String.append(k, String.append("=", V)), "", Ustar.head_is(String.append(k, String.append("=", V)), 61)), (Ustar.srev(Ustar.srev(k, ""), ""), V), (k, V), KG(k, V, "", h), Equal.cong(String, String & String, z => (z, V), Ustar.srev(Ustar.srev(k, ""), ""), k, PX.srr0(k)))

# the value without its newline
def VTK(+v: String, +hb: {Nat.is_lt(String.length(v), 65560n) == True{} : Bool}) -> {Ustar.stake(U32.to_nat((Ustar.slen(String.append(v, "\n"), 0) - 1 : U32)), String.append(v, "\n")) == v : String}:
  +N = String.length(v)
  +V = String.append(v, "\n")
  +eN = Equal.trans(Nat, String.length(V), Nat.add(N, 1n), 1n+N, T1.slen.app(v, "\n"), Arr.C4.Nat.add_comm(N, 1n))
  +hv = Arr.BP.lt.trans(Nat.add(String.length(V), 0n), 65561n, Lk.Bd(15n), Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(V), 0n), 65561n), Nat.is_lt(1n+N, 65561n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 65561n), Nat.add(String.length(V), 0n), 1n+N, Equal.trans(Nat, Nat.add(String.length(V), 0n), String.length(V), 1n+N, Arr.C4.Nat.add_zero(String.length(V)), eN)), hb), {==})
  +es = Equal.trans(Nat, U32.to_nat(Ustar.slen(V, 0)), Nat.add(String.length(V), 0n), 1n+N, PX.SLNd(15n, {==}, V, 0, 0n, {==}, hv), Equal.trans(Nat, Nat.add(String.length(V), 0n), String.length(V), 1n+N, Arr.C4.Nat.add_zero(String.length(V)), eN))
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(V, 0)), U32.to_nat(1)), Nat.is_lt(1n+N, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n), U32.to_nat(Ustar.slen(V, 0)), 1n+N, es), Arr.V.Lt.no0(N))
  +eM = Equal.trans(Nat, U32.to_nat((Ustar.slen(V, 0) - 1 : U32)), Nat.sub(U32.to_nat(Ustar.slen(V, 0)), 1n), N, Arr.BP.U.sub(Ustar.slen(V, 0), 1, h1), Equal.trans(Nat, Nat.sub(U32.to_nat(Ustar.slen(V, 0)), 1n), Nat.sub(N, 0n), N, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Ustar.slen(V, 0)), 1n+N, es), PX.sub0(N)))
  +eT = Equal.trans(String, Ustar.stake_rev(N, V, SNil{}), Ustar.stake_rev(Nat.add(N, 0n), V, SNil{}), Ustar.srev(v, SNil{}), Equal.cong(Nat, String, z => Ustar.stake_rev(z, V, SNil{}), N, Nat.add(N, 0n), Equal.sym(Nat, Nat.add(N, 0n), N, Arr.C4.Nat.add_zero(N))), T1.srt(v, 0n, "\n", SNil{}))
  Equal.trans(String, Ustar.stake(U32.to_nat((Ustar.slen(V, 0) - 1 : U32)), V), Ustar.stake(N, V), v, Equal.cong(Nat, String, z => Ustar.stake(z, V), U32.to_nat((Ustar.slen(V, 0) - 1 : U32)), N, eM),
    Equal.trans(String, Ustar.srev(Ustar.stake_rev(N, V, SNil{}), SNil{}), Ustar.srev(Ustar.srev(v, SNil{}), SNil{}), v, Equal.cong(String, String, z => Ustar.srev(z, SNil{}), Ustar.stake_rev(N, V, SNil{}), Ustar.srev(v, SNil{}), eT), PX.srr0(v)))

# rec_go's step on a record, with rec_len's digits
def RSTEP.m(+p: Nat, +k: String, +v: String, +T: String, +m: Hd.Mh, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}, +hk: {noeq(k) == True{} : Bool}, rl: DGL.RLX<(Hd.slen(k) + Hd.slen(v) + 3 : U32), Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))>) -> {Tar.rec_go(1n+p, String.append(Hd.rec(k, v), T), m) == Tar.rec_go(p, T, Tar.px_set(k, v, m)) : Hd.Mh}:
  match rl:
    case DGL.RLX{+R0, +hr, +hl, +hh}:
      +b = (Hd.slen(k) + Hd.slen(v) + 3 : U32)
      +L = Ustar.rec_len(b)
      +tL = U32.to_nat(L)
      +K = U32.to_nat(Ustar.ndigits(L))
      +X = Ustar.decw(K, L, SNil{})
      +B = String.append(k, String.append("=", String.append(v, "\n")))
      +Y = String.append(" ", B)
      +A = String.append(X, Y)
      +s = String.append(A, T)
      +Z = Nat.add(Nat.add(String.length(k), String.length(v)), 3n)
      +VN = String.append(v, "\n")
      +eTL = Equal.trans(Nat, tL, Nat.add(1n+R0, U32.to_nat(b)), Nat.add(1n+R0, Z), hl, Equal.cong(Nat, Nat, z => Nat.add(1n+R0, z), U32.to_nat(b), Z, EB(k, v, hb)))
      +eA = Equal.trans(Nat, String.length(A), Nat.add(1n+R0, Z), tL, ELEN(k, v, R0, hr), Equal.sym(Nat, tL, Nat.add(1n+R0, Z), eTL))
      +eAs = Equal.sym(Nat, String.length(A), tL, eA)
      +hd0 = PX.alld.w(K, L, SNil{}, {==})
      +a1 = Equal.cong(String, U32, z => Ustar.unoctal_dec(z, 0, Ustar.head_digit_dec(z)), s, String.append(X, String.append(Y, T)), T1.sapp.assoc(X, Y, T))
      +a2 = PX.UA(X, String.append(Y, T), 0, hd0)
      +hvL = Equal.trans(Bool, Nat.is_lt(tL, PX.E10(K)), Nat.is_lt(tL, PX.E10(1n+R0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(tL, PX.E10(z)), K, 1n+R0, hr), hh)
      +a3 = Nt.uinj(PX.uall(X, 0), L, PX.UVAL(K, L, hvL))
      +eL = Equal.trans(U32, Tar.pdec(s), Ustar.unoctal_dec(String.append(X, String.append(Y, T)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, T)))), L, a1, Equal.trans(U32, Ustar.unoctal_dec(String.append(X, String.append(Y, T)), 0, Ustar.head_digit_dec(String.append(X, String.append(Y, T)))), PX.uall(X, 0), L, a2, a3))
      +eA0 = Equal.trans(Nat, tL, String.length(A), Nat.add(String.length(A), 0n), eAs, Equal.sym(Nat, Nat.add(String.length(A), 0n), String.length(A), Arr.C4.Nat.add_zero(String.length(A))))
      +er = Equal.trans(String, Ustar.sdrop(tL, s), Ustar.sdrop(Nat.add(String.length(A), 0n), s), T, Equal.cong(Nat, String, z => Ustar.sdrop(z, s), tL, Nat.add(String.length(A), 0n), eA0), T1.sdr(A, 0n, T))
      +st = Equal.trans(String, Ustar.stake(tL, s), Ustar.stake(String.length(A), s), A, Equal.cong(Nat, String, z => Ustar.stake(z, s), tL, String.length(A), eAs), Equal.trans(String, Ustar.stake(String.length(A), s), Ustar.stake(String.length(A), A), A, R6.STA(String.length(A), A, T, Nt.le.refl(String.length(A))), PX.STK(A)))
      +hdA = HDA(A, T, Nat.add(R0, Z), Equal.trans(Nat, String.length(A), tL, Nat.add(1n+R0, Z), eA, eTL))
      +b1 = Equal.cong(String, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(z, Ustar.head_digit_dec(s))), Ustar.stake(tL, s), A, st)
      +b2 = Equal.cong(Bool, String, z => Ustar.sdrop(1n, Ustar.sdrop_digits(A, z)), Ustar.head_digit_dec(s), Ustar.head_digit_dec(A), hdA)
      +b3 = Equal.cong(String, String, z => Ustar.sdrop(1n, z), Ustar.sdrop_digits(A, Ustar.head_digit_dec(A)), Ustar.sdrop_digits(Y, Ustar.head_digit_dec(Y)), PX.SDD(X, Y, hd0))
      +BD = Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(tL, s), Ustar.head_digit_dec(s)))
      +eb2 = Equal.trans(String, BD, Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(s))), B, b1, Equal.trans(String, Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(s))), Ustar.sdrop(1n, Ustar.sdrop_digits(A, Ustar.head_digit_dec(A))), B, b2, b3))
      +G0 = Tar.rec_go(1n+p, s, m)
      +G1 = Tar.rec_go(p, Ustar.sdrop(tL, s), Tar.rec_kv(Tar.key_go(BD, "", Ustar.head_is(BD, 61)), m))
      +G2 = Tar.rec_go(p, T, Tar.rec_kv(Tar.key_go(BD, "", Ustar.head_is(BD, 61)), m))
      +G3 = Tar.rec_go(p, T, Tar.rec_kv(Tar.key_go(B, "", Ustar.head_is(B, 61)), m))
      +G4 = Tar.rec_go(p, T, Tar.rec_kv((k, VN), m))
      +G5 = Tar.rec_go(p, T, Tar.px_set(k, v, m))
      +c1 = Equal.cong(U32, Hd.Mh, z => Tar.rec_go(p, Ustar.sdrop(U32.to_nat(z), s), Tar.rec_kv(Tar.key_go(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(z), s), Ustar.head_digit_dec(s))), "", Ustar.head_is(Ustar.sdrop(1n, Ustar.sdrop_digits(Ustar.stake(U32.to_nat(z), s), Ustar.head_digit_dec(s))), 61)), m)), Tar.pdec(s), L, eL)
      +c2 = Equal.cong(String, Hd.Mh, z => Tar.rec_go(p, z, Tar.rec_kv(Tar.key_go(BD, "", Ustar.head_is(BD, 61)), m)), Ustar.sdrop(tL, s), T, er)
      +c3 = Equal.cong(String, Hd.Mh, z => Tar.rec_go(p, T, Tar.rec_kv(Tar.key_go(z, "", Ustar.head_is(z, 61)), m)), BD, B, eb2)
      +c4 = Equal.cong(String & String, Hd.Mh, z => Tar.rec_go(p, T, Tar.rec_kv(z, m)), Tar.key_go(B, "", Ustar.head_is(B, 61)), (k, VN), KG0(k, String.append(v, "\n"), hk))
      +hv = Nt.le.lt(String.length(v), Nat.add(String.length(k), String.length(v)), 65560n, Nt.le.addl(String.length(k), String.length(v)), hb)
      +c5 = Equal.cong(String, Hd.Mh, z => Tar.rec_go(p, T, Tar.px_set(k, z, m)), Ustar.stake(U32.to_nat((Ustar.slen(VN, 0) - 1 : U32)), VN), v, VTK(v, hv))
      Equal.trans(Hd.Mh, G0, G1, G5, c1, Equal.trans(Hd.Mh, G1, G2, G5, c2, Equal.trans(Hd.Mh, G2, G3, G5, c3, Equal.trans(Hd.Mh, G3, G4, G5, c4, c5))))

def RSTEP(+p: Nat, +k: String, +v: String, +T: String, +m: Hd.Mh, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}, +hk: {noeq(k) == True{} : Bool}) -> {Tar.rec_go(1n+p, String.append(Hd.rec(k, v), T), m) == Tar.rec_go(p, T, Tar.px_set(k, v, m)) : Hd.Mh}:
  RSTEP.m(p, k, v, T, m, hb, hk, DGL.RLN((Hd.slen(k) + Hd.slen(v) + 3 : U32), 15n, {==}, HBB(k, v, hb)))

# a record is at least 8 bytes when k and v are at least 4
def RL7.m(+k: String, +v: String, +h3: {Nat.is_lt(3n, Nat.add(String.length(k), String.length(v))) == True{} : Bool}, rl: DGL.RLX<(Hd.slen(k) + Hd.slen(v) + 3 : U32), Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))>) -> {Nat.is_lt(7n, String.length(Hd.rec(k, v))) == True{} : Bool}:
  match rl:
    case DGL.RLX{+R0, +hr, +hl, +hh}:
      +KV = Nat.add(String.length(k), String.length(v))
      +Z = Nat.add(KV, 3n)
      +h6 = Nt.lt.le(Z, 6n, Nat.add(R0, Z), Nt.lt.add2(3n, KV, 3n, 3n, h3, {==}), Nt.le.addl(R0, Z))
      Equal.trans(Bool, Nat.is_lt(7n, String.length(Hd.rec(k, v))), Nat.is_lt(7n, Nat.add(1n+R0, Z)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(7n, z), String.length(Hd.rec(k, v)), Nat.add(1n+R0, Z), ELEN(k, v, R0, hr)), h6)

def RL7(+k: String, +v: String, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}, +h3: {Nat.is_lt(3n, Nat.add(String.length(k), String.length(v))) == True{} : Bool}) -> {Nat.is_lt(7n, String.length(Hd.rec(k, v))) == True{} : Bool}:
  RL7.m(k, v, h3, DGL.RLN((Hd.slen(k) + Hd.slen(v) + 3 : U32), 15n, {==}, HBB(k, v, hb)))

# Many records
# ------------

# nothing left: no change
def RE(q: Nat, +m: Hd.Mh) -> {Tar.rec_go(q, "", m) == m : Hd.Mh}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Hd.Mh, Tar.rec_go(1n+p, "", m), Tar.rec_go(p, "", m), m, {==}, RE(p, m))

def RGOF(l: RL, +F: Nat, +T: String, +m: Hd.Mh, +hok: {rok(l) == True{} : Bool}, +hF: {Nat.is_lt(cnt(l), 1n+F) == True{} : Bool}) -> {Tar.rec_go(F, String.append(rcat(l), T), m) == Tar.rec_go(Nat.sub(F, cnt(l)), T, rapp(l, m)) : Hd.Mh}:
  match l:
    case RNil{}:
      Equal.cong(Nat, Hd.Mh, z => Tar.rec_go(z, T, m), F, Nat.sub(F, 0n), Equal.sym(Nat, Nat.sub(F, 0n), F, PX.sub0(F)))
    case RCon{c, +k, +v, +t}:
      match c:
        case False{}:
          RGOF(t, F, T, m, hok, hF)
        case True{}:
          match F:
            case 0n:
              Arr.C1.Bool.clash.ft({Tar.rec_go(0n, String.append(rcat(RCon{True{}, k, v, t}), T), m) == Tar.rec_go(Nat.sub(0n, cnt(RCon{True{}, k, v, t})), T, rapp(RCon{True{}, k, v, t}, m)) : Hd.Mh}, Equal.trans(Bool, False{}, Nat.is_lt(cnt(t), 0n), True{}, Equal.sym(Bool, Nat.is_lt(cnt(t), 0n), False{}, Arr.V.Lt.no0(cnt(t))), hF))
            case 1n+(+p):
              +KV = Nat.add(String.length(k), String.length(v))
              +h1 = Arr.BP.and.l(rok1(True{}, k, v), rok(t), hok)
              +hkt = Arr.BP.and.r(rok1(True{}, k, v), rok(t), hok)
              +hk = Arr.BP.and.l(noeq(k), Bool.and(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV)), h1)
              +hb = Arr.BP.and.l(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV), Arr.BP.and.r(noeq(k), Bool.and(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV)), h1))
              +A = Hd.rec(k, v)
              +RT = String.append(rcat(t), T)
              +e1 = Equal.cong(String, Hd.Mh, z => Tar.rec_go(1n+p, z, m), String.append(String.append(A, rcat(t)), T), String.append(A, RT), T1.sapp.assoc(A, rcat(t), T))
              +e2 = RSTEP(p, k, v, RT, m, hb, hk)
              +e3 = RGOF(t, p, T, Tar.px_set(k, v, m), hkt, hF)
              Equal.trans(Hd.Mh, Tar.rec_go(1n+p, String.append(String.append(A, rcat(t)), T), m), Tar.rec_go(1n+p, String.append(A, RT), m), Tar.rec_go(Nat.sub(p, cnt(t)), T, rapp(t, Tar.px_set(k, v, m))), e1, Equal.trans(Hd.Mh, Tar.rec_go(1n+p, String.append(A, RT), m), Tar.rec_go(p, RT, Tar.px_set(k, v, m)), Tar.rec_go(Nat.sub(p, cnt(t)), T, rapp(t, Tar.px_set(k, v, m))), e2, e3))

def ddd(+c: Nat) -> Nat:
  Nat.double(Nat.double(Nat.double(c)))

# 8 bytes a record at least
def LB(l: RL, +hok: {rok(l) == True{} : Bool}) -> {Nat.is_lt(ddd(cnt(l)), 1n+String.length(rcat(l))) == True{} : Bool}:
  match l:
    case RNil{}:
      {==}
    case RCon{c, +k, +v, +t}:
      match c:
        case False{}:
          LB(t, hok)
        case True{}:
          +KV = Nat.add(String.length(k), String.length(v))
          +h1 = Arr.BP.and.l(rok1(True{}, k, v), rok(t), hok)
          +hkt = Arr.BP.and.r(rok1(True{}, k, v), rok(t), hok)
          +h23 = Arr.BP.and.r(noeq(k), Bool.and(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV)), h1)
          +hb = Arr.BP.and.l(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV), h23)
          +h3 = Arr.BP.and.r(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV), h23)
          +A = Hd.rec(k, v)
          +D = ddd(cnt(t))
          +h8 = Nt.add.le(8n, D, String.length(A), String.length(rcat(t)), RL7(k, v, hb, h3), LB(t, hkt))
          Equal.trans(Bool, Nat.is_lt(Nat.add(8n, D), 1n+String.length(String.append(A, rcat(t)))), Nat.is_lt(Nat.add(8n, D), 1n+Nat.add(String.length(A), String.length(rcat(t)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(8n, D), 1n+z), String.length(String.append(A, rcat(t))), Nat.add(String.length(A), String.length(rcat(t))), T1.slen.app(A, rcat(t))), h8)

# a U32's shift is not above it
def SHLEw(b: Bool, +t: Word(31n)) -> {Nat.is_lt(Word.to_nat(31n, t), 1n+Word.to_nat(32n, WCon{b, t})) == True{} : Bool}:
  match b:
    case True{}:
      Nt.lt.succ(Word.to_nat(31n, t), 1n+Nat.double(Word.to_nat(31n, t)), Nt.LE2(Word.to_nat(31n, t)))
    case False{}:
      Nt.LE2(Word.to_nat(31n, t))

def SHLE(x: U32) -> {Nat.is_lt(U32.to_nat(U32.shr(x)), 1n+U32.to_nat(x)) == True{} : Bool}:
  match x:
    case U32{WCon{+b, +t}}:
      %Equal.sym(Nat, Word.to_nat(32n, Word.shr(32n, WCon{b, t})), Word.to_nat(31n, t), Arr.AR.shr.val(31n, b, t)) : {Nat.is_lt(_, 1n+Word.to_nat(32n, WCon{b, t})) == True{} : Bool}
      SHLEw(b, t)

def LEtr(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  Nt.le.lt(a, b, 1n+c, h1, h2)

def LTS(+a: Nat, +B: Nat, +h: {Nat.is_lt(a, B) == True{} : Bool}) -> {Nat.is_lt(1n+a, 1n+B) == True{} : Bool}:
  h

# all the records, with (n >> 3) + 1 as fuel
def RALL(+l: RL, +n: U32, +m: Hd.Mh, +hok: {rok(l) == True{} : Bool}, +hn: {U32.to_nat(n) == String.length(rcat(l)) : Nat}, +hlen: {Nat.is_lt(String.length(rcat(l)), Lk.Bd(18n)) == True{} : Bool}) -> {Tar.rec_go(U32.to_nat(((n >> 3n : U32) + 1 : U32)), rcat(l), m) == rapp(l, m) : Hd.Mh}:
  +c = cnt(l)
  +N = U32.to_nat(n)
  +n1 = U32.shr(n)
  +n2 = U32.shr(n1)
  +n3 = U32.shr(n2)
  +M = U32.to_nat(n3)
  +h0 = Equal.trans(Bool, Nat.is_lt(ddd(c), 1n+N), Nat.is_lt(ddd(c), 1n+String.length(rcat(l))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(ddd(c), 1n+z), N, String.length(rcat(l)), hn), LB(l, hok))
  +g1 = R7.HSTEP(n, Nat.double(Nat.double(c)), h0)
  +g2 = R7.HSTEP(n1, Nat.double(c), g1)
  +hc = R7.HSTEP(n2, c, g2)
  +hMN = LEtr(M, U32.to_nat(n2), N, SHLE(n2), LEtr(U32.to_nat(n2), U32.to_nat(n1), N, SHLE(n1), SHLE(n)))
  +hNB = Equal.trans(Bool, Nat.is_lt(N, Lk.Bd(18n)), Nat.is_lt(String.length(rcat(l)), Lk.Bd(18n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(18n)), N, String.length(rcat(l)), hn), hlen)
  +hMB = Nt.le.lt(M, N, Lk.Bd(18n), hMN, hNB)
  +hM32 = Nt.le.lt(1n+M, Lk.Bd(18n), Arr.C4.Nat.up(32n, 1n), LTS(M, Lk.Bd(18n), hMB), Lk.Bd.lt(18n, {==}))
  +eF = Nt.succ.gen(n3, M, {==}, hM32)
  +e1 = Equal.cong(Nat, Hd.Mh, z => Tar.rec_go(z, rcat(l), m), U32.to_nat((n3 + 1 : U32)), 1n+M, eF)
  +e2 = Equal.cong(String, Hd.Mh, z => Tar.rec_go(1n+M, z, m), rcat(l), String.append(rcat(l), ""), Equal.sym(String, String.append(rcat(l), ""), rcat(l), T1.sapp.nil(rcat(l))))
  +e3 = RGOF(l, 1n+M, "", m, hok, Nt.lt.succ(c, 1n+M, hc))
  +e4 = RE(Nat.sub(1n+M, c), rapp(l, m))
  Equal.trans(Hd.Mh, Tar.rec_go(U32.to_nat((n3 + 1 : U32)), rcat(l), m), Tar.rec_go(1n+M, rcat(l), m), rapp(l, m), e1, Equal.trans(Hd.Mh, Tar.rec_go(1n+M, rcat(l), m), Tar.rec_go(1n+M, String.append(rcat(l), ""), m), rapp(l, m), e2, Equal.trans(Hd.Mh, Tar.rec_go(1n+M, String.append(rcat(l), ""), m), Tar.rec_go(Nat.sub(1n+M, c), "", rapp(l, m)), rapp(l, m), e3, e4)))

# Lengths
# -------

# a record is below 65600 bytes
def RCAP.m(+k: String, +v: String, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}, rl: DGL.RLX<(Hd.slen(k) + Hd.slen(v) + 3 : U32), Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))>, nd: DGL.NDX<Ustar.ndigits(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))), U32.to_nat(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32)))>) -> {Nat.is_lt(String.length(Hd.rec(k, v)), 65600n) == True{} : Bool}:
  match rl:
    case DGL.RLX{+R0, +hr, +hl, +hh}:
      match nd:
        case DGL.NDX{+R1, +hr1, +h91, +hl1, +hh1}:
          +K = U32.to_nat(Ustar.ndigits(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))))
          +KV = Nat.add(String.length(k), String.length(v))
          +Z = Nat.add(KV, 3n)
          +e01 = Equal.trans(Nat, 1n+R0, K, 1n+R1, Equal.sym(Nat, K, 1n+R0, hr), hr1)
          +h10 = Equal.trans(Bool, Nat.is_lt(1n+R0, 11n), Nat.is_lt(1n+R1, 11n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 11n), 1n+R0, 1n+R1, e01), h91)
          +hZ = Nt.lt.add2(KV, 65560n, 3n, 3n, hb, {==})
          +hs = Nt.lt.add2(1n+R0, 11n, Z, Nat.add(65560n, 3n), h10, Nt.lt.succ(Z, Nat.add(65560n, 3n), hZ))
          +h6 = Arr.BP.lt.trans(Nat.add(1n+R0, Z), Nat.add(11n, Nat.add(65560n, 3n)), 65600n, hs, {==})
          Equal.trans(Bool, Nat.is_lt(String.length(Hd.rec(k, v)), 65600n), Nat.is_lt(Nat.add(1n+R0, Z), 65600n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 65600n), String.length(Hd.rec(k, v)), Nat.add(1n+R0, Z), ELEN(k, v, R0, hr)), h6)

def RCAP(+k: String, +v: String, +hb: {Nat.is_lt(Nat.add(String.length(k), String.length(v)), 65560n) == True{} : Bool}) -> {Nat.is_lt(String.length(Hd.rec(k, v)), 65600n) == True{} : Bool}:
  RCAP.m(k, v, hb, DGL.RLN((Hd.slen(k) + Hd.slen(v) + 3 : U32), 15n, {==}, HBB(k, v, hb)), DGL.ND(Ustar.rec_len((Hd.slen(k) + Hd.slen(v) + 3 : U32))))

# 65600 bytes a record at most
def rcap(l: RL) -> Nat:
  match l:
    case RNil{}:
      0n
    case RCon{c, k, v, t}:
      Nat.add(rcap(t), 65600n)

def RLENB(l: RL, +hok: {rok(l) == True{} : Bool}) -> {Nat.is_lt(String.length(rcat(l)), 1n+rcap(l)) == True{} : Bool}:
  match l:
    case RNil{}:
      {==}
    case RCon{c, +k, +v, +t}:
      match c:
        case False{}:
          Nt.le.lt(String.length(rcat(t)), rcap(t), 1n+Nat.add(rcap(t), 65600n), RLENB(t, hok), Nt.le.addr(rcap(t), 65600n))
        case True{}:
          +KV = Nat.add(String.length(k), String.length(v))
          +h1 = Arr.BP.and.l(rok1(True{}, k, v), rok(t), hok)
          +hkt = Arr.BP.and.r(rok1(True{}, k, v), rok(t), hok)
          +h23 = Arr.BP.and.r(noeq(k), Bool.and(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV)), h1)
          +hb = Arr.BP.and.l(Nat.is_lt(KV, 65560n), Nat.is_lt(3n, KV), h23)
          +A = Hd.rec(k, v)
          +LA = String.length(A)
          +LR = String.length(rcat(t))
          +CP = Nat.add(1n, Nat.add(rcap(t), 65600n))
          +h8 = Nt.add.le(LR, LA, rcap(t), 65600n, RLENB(t, hkt), Nt.lt.succ(LA, 65600n, RCAP(k, v, hb)))
          +e1 = Equal.trans(Nat, String.length(String.append(A, rcat(t))), Nat.add(LA, LR), Nat.add(LR, LA), T1.slen.app(A, rcat(t)), Arr.C4.Nat.add_comm(LA, LR))
          Equal.trans(Bool, Nat.is_lt(String.length(String.append(A, rcat(t))), CP), Nat.is_lt(Nat.add(LR, LA), CP), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, CP), String.length(String.append(A, rcat(t))), Nat.add(LR, LA), e1), h8)

# the cap as a word: 65600 a record, summed in U32 (rcok: no partial sum
# reaches 2^24, so no wrap); RCN: rcap is its value, proved once over l
def rcu(l: RL) -> U32:
  match l:
    case RNil{}:
      0
    case RCon{c, k, v, t}:
      (rcu(t) + 65600 : U32)

def rcok(l: RL) -> Bool:
  match l:
    case RNil{}:
      True{}
    case RCon{c, k, v, +t}:
      Bool.and(U32.is_lt(rcu(t), Arr.AR.A.pow(24n)), rcok(t))

# the one closed 65600 (one Nat.cmp walk of 65600; a {==} would recurse
# 65600 deep)
def V65600() -> {U32.to_nat(65600) == 65600n : Nat}:
  Pk.eq.true(U32.to_nat(65600), 65600n, {==})

def RCN(l: RL, +h: {rcok(l) == True{} : Bool}) -> {rcap(l) == U32.to_nat(rcu(l)) : Nat}:
  match l:
    case RNil{}:
      {==}
    case RCon{+c, +k, +v, +t}:
      +ha = Arr.BP.and.l(U32.is_lt(rcu(t), Arr.AR.A.pow(24n)), rcok(t), h)
      +ht = Arr.BP.and.r(U32.is_lt(rcu(t), Arr.AR.A.pow(24n)), rcok(t), h)
      Equal.trans(Nat, Nat.add(rcap(t), 65600n), Nat.add(U32.to_nat(rcu(t)), 65600n), U32.to_nat((rcu(t) + 65600 : U32)),
        Equal.cong(Nat, Nat, z => Nat.add(z, 65600n), rcap(t), U32.to_nat(rcu(t)), RCN(t, ht)),
        UB.AD(rcu(t), 65600, U32.to_nat(rcu(t)), 65600n, {==}, V65600(), ha, {==}))
