# tar_entries, create half, gzip (bridge-gzo 12), step 3g2: the FILL's
# frame, on cg3g's word frame WL. A batch fill (core's cf_go) started on a
# sink Sink{toArr t, 2^D, pos} whose words below w0 are t0's and with
# w0 <= q4(pos) ends with every array it holds still t0's below w0 (CR):
#   CfFull{_, ob, _} / CfScan{_, ob}: ob = Sink{toArr t', 2^D, p'}, perf t',
#     WL(D, t', w0) == WL(D, t0, w0), w0 <= q4(p'), p' <= L;
#   CfNeed{.., a, start, n, cap, pos, _}: a = toArr t', cap = 2^D, the same
#     frame with w0 <= q4(start), pos = start + n <= L.
# No bytes fact: heads are put_str of any chars (cg3g PSW); padding / zero
# blocks only move pos; a data step only asks for a read. Heads need HO
# (ce4 srcok's head facts: len = |h|, L + len < U, U = 2^32 kept
# symbolic); the room is
# 16 + L < Bd(D). WBW: the read's answer (wb_go of any list from start)
# keeps the words below q4(start).
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./cg3g.bend as CG3G

# Nats
# ----

# q4(a) <= q4(k + a)
def Q4K(k: Nat, +a: Nat) -> {Nat.is_lt(Pk.q4(a), 1n+Pk.q4(Nat.add(k, a))) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(Pk.q4(a))
    case 1n+(+j):
      Nt.le.trans(Pk.q4(a), Pk.q4(Nat.add(j, a)), Pk.q4(1n+Nat.add(j, a)), Q4K(j, a), CG3G.Q4M(Nat.add(j, a)))

# w0 <= q4(P) and X = P + T: w0 <= q4(X)
def QSTEP(+w0: Nat, +P: Nat, +T: Nat, +X: Nat, +hw: {Nat.is_lt(w0, 1n+Pk.q4(P)) == True{} : Bool}, +e: {X == Nat.add(P, T) : Nat}) -> {Nat.is_lt(w0, 1n+Pk.q4(X)) == True{} : Bool}:
  +a = Nt.le.rwb(Pk.q4(P), Pk.q4(Nat.add(T, P)), Pk.q4(Nat.add(P, T)), Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(T, P), Nat.add(P, T), Nt.add.comm(T, P)), Q4K(T, P))
  Nt.le.rwb(w0, Pk.q4(Nat.add(P, T)), Pk.q4(X), Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(P, T), X, Equal.sym(Nat, X, Nat.add(P, T), e)),
    Nt.le.trans(w0, Pk.q4(P), Pk.q4(Nat.add(P, T)), hw, a))

def SBL(s: String) -> {Pk.lenn(BL.str_bytes(s)) == String.length(s) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(BL.str_bytes(t)), String.length(t), SBL(t))

# the position after xs from p (at n): n + |xs|
def POSN(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, xs: List<&2, U32>, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat},
    +hb: {Nat.is_lt(Nat.add(Pk.lenn(xs), n), Lk.Bd(d)) == True{} : Bool}) -> {U32.to_nat(Lk.posn(xs, p)) == Nat.add(Pk.lenn(xs), n) : Nat}:
  match xs:
    case Nil{}:
      hP
    case Con{+x, +r}:
      +lr = Pk.lenn(r)
      +e = Arr.C4.Nat.add_succ(lr, n)
      +hb1 = Nt.lt.rw(Nat.add(lr, 1n+n), 1n+Nat.add(lr, n), Lk.Bd(d), e, hb)
      +h1 = Nt.le.lt(1n+n, Nat.add(lr, 1n+n), Lk.Bd(d), Nt.le.addl(lr, 1n+n), hb1)
      Equal.trans(Nat, U32.to_nat(Lk.posn(r, (p + 1 : U32))), Nat.add(lr, 1n+n), 1n+Nat.add(lr, n),
        POSN(d, h2, r, (p + 1 : U32), 1n+n, Lk.succ.ok(d, h2, p, n, hP, h1), hb1), e)

# The read's answer: wb_go from start keeps the words below q4(start)
# -------------------------------------------------------------------

def WBR(+d: Nat, +t: Arr.D.BT, +xs: List<&2, U32>, +p: U32, +n: Nat) -> Type:
  Sigma<&1, &1, Arr.D.BT, t2 =>
  Sigma<&1, &1, {Tar.wb_go(xs, Arr.AR.toArr(t), p) == Arr.AR.toArr(t2) : Array<U32>}, _ =>
  Sigma<&1, &1, {Arr.AR.perf(d, t2) == True{} : Bool}, _ =>
  {CG3G.WL(d, t2, Pk.q4(n)) == CG3G.WL(d, t, Pk.q4(n)) : List<&2, U32>}>>>

def WBK(+d: Nat, +t: Arr.D.BT, +t1: Arr.D.BT, +x: U32, +r: List<&2, U32>, +p: U32, +n: Nat,
    +e5: {Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), U32.shrn(p, 2n)), U32.shrn(p, 2n), U32.shln(U32.and(p, 3), 3n), x) == Arr.AR.toArr(t1) : Array<U32>},
    +w1: {CG3G.WL(d, t1, Pk.q4(n)) == CG3G.WL(d, t, Pk.q4(n)) : List<&2, U32>}, ih: WBR(d, t1, r, (p + 1 : U32), 1n+n)) -> WBR(d, t, Con{x, r}, p, n):
  match ih:
    case (+t2, (+e6, (+pf2, +w2))):
      (t2, (Equal.trans(Array<U32>, Tar.wb_go(r, Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), U32.shrn(p, 2n)), U32.shrn(p, 2n), U32.shln(U32.and(p, 3), 3n), x), (p + 1 : U32)), Tar.wb_go(r, Arr.AR.toArr(t1), (p + 1 : U32)), Arr.AR.toArr(t2),
             Equal.cong(Array<U32>, Array<U32>, a => Tar.wb_go(r, a, (p + 1 : U32)), Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), U32.shrn(p, 2n)), U32.shrn(p, 2n), U32.shln(U32.and(p, 3), 3n), x), Arr.AR.toArr(t1), e5), e6),
        (pf2, CG3G.WFT(d, t2, t1, t, Pk.q4(n), Pk.q4(1n+n), Pk.q4(n), w2, w1, CG3G.Q4M(n), Nt.le.refl(Pk.q4(n))))))

def WBW(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, xs: List<&2, U32>, +t: Arr.D.BT,
    +h: {Arr.AR.perf(d, t) == True{} : Bool}, +p: U32, +n: Nat, +hP: {U32.to_nat(p) == n : Nat},
    +hb: {Nat.is_lt(Nat.add(n, Pk.lenn(xs)), Lk.Bd(d)) == True{} : Bool}) -> WBR(d, t, xs, p, n):
  match xs:
    case Nil{}:
      (t, ({==}, (h, CG3G.WFR(d, t, Pk.q4(n)))))
    case Con{+x, +r}:
      +lr = Pk.lenn(r)
      +Q = U32.shrn(p, 2n)
      +S = U32.shln(U32.and(p, 3), 3n)
      +W = Arr.AR.A.at(d, t, U32.to_nat(Q))
      +V = U32.or(U32.and(W, U32.xor(U32.shln(255, U32.to_nat(S)), 4294967295)), U32.shln(U32.and(x, 255), U32.to_nat(S)))
      +t1 = Arr.AR.A.put(d, t, U32.to_nat(Q), V)
      +hn = Nt.le.lt(n, Nat.add(n, 1n+lr), Lk.Bd(d), Nt.le.addr(n, 1n+lr), hb)
      +hi = Lk.hi.of(d, p, n, hP, hn)
      +e2 = Equal.cong(Array<U32> & U32, Array<U32>, z => Tar.wb_set(z, Q, S, x), Array.get(U32, Arr.AR.toArr(t), Q), (Arr.AR.toArr(t), W), Arr.AR.get.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, Q, hi))
      +e4 = Arr.AR.set.ok(d, Arr.AR.toArr(t), t, {==}, h, hd, Q, V, hi)
      +e5 = Equal.trans(Array<U32>, Tar.wb_set(Array.get(U32, Arr.AR.toArr(t), Q), Q, S, x), Tar.wb_set((Arr.AR.toArr(t), W), Q, S, x), Arr.AR.toArr(t1), e2, e4)
      +eq = Equal.sym(Nat, U32.to_nat(Q), Pk.q4(n), Equal.trans(Nat, U32.to_nat(Q), Pk.q4(U32.to_nat(p)), Pk.q4(n), Pk.idx.q(p), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(p), n, hP)))
      +w1 = CG3G.WPUT(d, t, U32.to_nat(Q), V, h, hi, Pk.q4(n), Nt.le.rwb(Pk.q4(n), Pk.q4(n), U32.to_nat(Q), eq, Nt.le.refl(Pk.q4(n))))
      +hb1 = Nt.lt.rw(Nat.add(1n+n, lr), Nat.add(n, 1n+lr), Lk.Bd(d), Equal.sym(Nat, Nat.add(n, 1n+lr), 1n+Nat.add(n, lr), Arr.C4.Nat.add_succ(n, lr)), hb)
      +h1 = Nt.le.lt(1n+n, Nat.add(1n+n, lr), Lk.Bd(d), Nt.le.addr(1n+n, lr), hb1)
      WBK(d, t, t1, x, r, p, n, e5, w1, WBW(d, hd, h2, r, t1, Arr.AR.perf.put(d, t, U32.to_nat(Q), V, h), (p + 1 : U32), 1n+n, Lk.succ.ok(d, h2, p, n, hP, h1), hb1))

# The fill's result
# -----------------

# a head's facts (ce4 srcok's hlen / hlim: len = |h|, L + len < 2^32); every other source: none
def HO(s: Tar.Cs, +L: U32, +U: Nat) -> Bool:
  match s:
    case Tar.CsHead{+h, +len, fd, size, path}:
      Bool.and(Nat.is_eq(U32.to_nat(len), String.length(h)), Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(len)), U))
    case _:
      True{}

def HOP(b: Bool, -x: Tar.Cs, -y: Tar.Cs, +L: U32, +U: Nat, +hx: {HO(x, L, U) == True{} : Bool}, +hy: {HO(y, L, U) == True{} : Bool}) -> {HO(Bool.pick(Tar.Cs, b, x, y), L, U) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

# a sink framed below w0, position at most L
def FW(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, -ob: Words.Sink) -> Type:
  Sigma<&1, &1, Arr.D.BT, t =>
  Sigma<&1, &1, U32, p =>
  Sigma<&1, &1, {ob == Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), p} : Words.Sink}, _ =>
  Sigma<&1, &1, {Arr.AR.perf(D, t) == True{} : Bool}, _ =>
  Sigma<&1, &1, {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>}, _ =>
  Sigma<&1, &1, {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(p))) == True{} : Bool}, _ =>
  {Nat.is_lt(U32.to_nat(p), 1n+U32.to_nat(L)) == True{} : Bool}>>>>>>

def CR(cf: Tar.Cf, +D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32) -> Type:
  match cf:
    case Tar.CfFull{s, ob, done}:
      FW(D, t0, w0, L, ob)
    case Tar.CfScan{fuel, ob}:
      FW(D, t0, w0, L, ob)
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      Sigma<&1, &1, Arr.D.BT, t =>
      Sigma<&1, &1, {a == Arr.AR.toArr(t) : Array<U32>}, _ =>
      Sigma<&1, &1, {cap == U32.shln(1, D) : U32}, _ =>
      Sigma<&1, &1, {Arr.AR.perf(D, t) == True{} : Bool}, _ =>
      Sigma<&1, &1, {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>}, _ =>
      Sigma<&1, &1, {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(start))) == True{} : Bool}, _ =>
      Sigma<&1, &1, {U32.to_nat(pos) == Nat.add(U32.to_nat(start), U32.to_nat(n)) : Nat}, _ =>
      {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(L)) == True{} : Bool}>>>>>>>

# the fill on from any framed sink (the induction hypothesis, at fuel p)
def IH(+p: Nat, +D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat) -> Type:
  @m: Bool -> @s: Tar.Cs -> @t: Arr.D.BT -> @pp: U32 ->
  @h: {Arr.AR.perf(D, t) == True{} : Bool} ->
  @hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>} ->
  @hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool} ->
  @hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool} ->
  @hs: {HO(s, L, U) == True{} : Bool} ->
  CR(Tar.cf_go(p, m, s, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}, L), D, t0, w0, L)

# Padding and zero blocks: pos moves, nothing is written
# -----------------------------------------------------

def ZS_P(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +p: Nat, ih: IH(p, D, t0, w0, L, U), +t: Arr.D.BT, +pp: U32, +left: U32,
    +h: {Arr.AR.perf(D, t) == True{} : Bool}, +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    pt: CE4.PTF(left, pp, L, CE4.ptk(left, pp, L)))
    -> CR(Tar.cf_go(1n+p, True{}, Tar.CsPad{left}, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}, L), D, t0, w0, L):
  match pt:
    case (+e1, (+e2, (+e3, +e4))):
      +T = CE4.ptk(left, pp, L)
      +nl = (left - T : U32)
      +np = (pp + T : U32)
      ih(U32.is_lt(np, L), Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsNext{}, Tar.CsPad{nl}), t, np, h, hw,
        QSTEP(w0, U32.to_nat(pp), U32.to_nat(T), U32.to_nat(np), hq, e3),
        Nt.le.rw(U32.to_nat(np), Nat.add(U32.to_nat(pp), U32.to_nat(T)), U32.to_nat(L), e3, e4),
        HOP(U32.is_eq(nl, 0), Tar.CsNext{}, Tar.CsPad{nl}, L, U, {==}, {==}))

def ZS_Z(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +p: Nat, ih: IH(p, D, t0, w0, L, U), +t: Arr.D.BT, +pp: U32, +left: U32,
    +h: {Arr.AR.perf(D, t) == True{} : Bool}, +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    pt: CE4.PTF(left, pp, L, CE4.ptk(left, pp, L)))
    -> CR(Tar.cf_go(1n+p, True{}, Tar.CsZero{left}, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}, L), D, t0, w0, L):
  match pt:
    case (+e1, (+e2, (+e3, +e4))):
      +T = CE4.ptk(left, pp, L)
      +nl = (left - T : U32)
      +np = (pp + T : U32)
      ih(U32.is_lt(np, L), Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsDone{}, Tar.CsZero{nl}), t, np, h, hw,
        QSTEP(w0, U32.to_nat(pp), U32.to_nat(T), U32.to_nat(np), hq, e3),
        Nt.le.rw(U32.to_nat(np), Nat.add(U32.to_nat(pp), U32.to_nat(T)), U32.to_nat(L), e3, e4),
        HOP(U32.is_eq(nl, 0), Tar.CsDone{}, Tar.CsZero{nl}, L, U, {==}, {==}))

# A head: put_str of any chars when it fits
# -----------------------------------------

def HTK(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +p: Nat, ih: IH(p, D, t0, w0, L, U), +t: Arr.D.BT, +pp: U32,
    +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String,
    +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>}, +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +hP2: {U32.to_nat(Lk.posn(BL.str_bytes(h), pp)) == Nat.add(U32.to_nat(pp), U32.to_nat(len)) : Nat},
    +hfit: {Nat.is_lt(Nat.add(U32.to_nat(pp), U32.to_nat(len)), 1n+U32.to_nat(L)) == True{} : Bool},
    ps: CG3G.PSR(D, t, h, pp, U32.shln(1, D), U32.to_nat(pp)))
    -> CR(Tar.cf_go(p, U32.is_lt((pp + len : U32), L), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), Words.put_str(h, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}), L), D, t0, w0, L):
  match ps:
    case (+eW, (+pf2, +w2)):
      +P = U32.to_nat(pp)
      +Ln = U32.to_nat(len)
      +nx = (pp + len : U32)
      +t2 = CG3G.PS(h, D, t, pp)
      +np2 = Lk.posn(BL.str_bytes(h), pp)
      %Equal.sym(Words.Sink, Words.put_str(h, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}), Words.Sink{Arr.AR.toArr(t2), U32.shln(1, D), np2}, eW) : CR(Tar.cf_go(p, U32.is_lt(nx, L), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), _, L), D, t0, w0, L)
      ih(U32.is_lt(nx, L), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), t2, np2, pf2,
        CG3G.WFT(D, t2, t, t0, w0, Pk.q4(P), w0, w2, hw, hq, Nt.le.refl(w0)),
        QSTEP(w0, P, Ln, U32.to_nat(np2), hq, hP2),
        Nt.le.rw(U32.to_nat(np2), Nat.add(P, Ln), U32.to_nat(L), hP2, hfit),
        HOP(U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}, L, U, {==}, {==}))

def HT(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +p: Nat, ih: IH(p, D, t0, w0, L, U), +t: Arr.D.BT, +pp: U32,
    +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String,
    +hpf: {Arr.AR.perf(D, t) == True{} : Bool}, +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hlen: {U32.to_nat(len) == String.length(h) : Nat}, +hLn: {Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(len)), U) == True{} : Bool},
    +hc: {U32.is_le((pp + len : U32), L) == True{} : Bool})
    -> CR(Tar.cf_go(p, U32.is_lt((pp + len : U32), L), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), Words.put_str(h, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}), L), D, t0, w0, L):
  +Ln = U32.to_nat(len)
  +P = U32.to_nat(pp)
  +Lim = U32.to_nat(L)
  +sb = BL.str_bytes(h)
  +lsb = Pk.lenn(sb)
  +nx = (pp + len : U32)
  +elsb = Equal.trans(Nat, lsb, String.length(h), Ln, SBL(h), Equal.sym(Nat, Ln, String.length(h), hlen))
  +hLU = Equal.trans(Bool, Nat.is_lt(Nat.add(Lim, Ln), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(Lim, Ln), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Lim, Ln), z), Arr.C4.Nat.up(32n, 1n), U, eU), hLn)
  +hPL = Nt.le.lt(Nat.add(P, Ln), Nat.add(Lim, Ln), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(P, Lim, Ln, hl), hLU)
  +eNx = Arr.BP.U.add(pp, len, hPL)
  +hf2 = Nt.not.t(Nat.is_lt(Lim, U32.to_nat(nx)), Equal.trans(Bool, True{}, U32.is_le(nx, L), Bool.not(Nat.is_lt(Lim, U32.to_nat(nx))), Equal.sym(Bool, U32.is_le(nx, L), True{}, hc), Arr.BP.U.le(nx, L)))
  +hfit = Nt.le.rw(Nat.add(P, Ln), U32.to_nat(nx), Lim, Equal.sym(Nat, U32.to_nat(nx), Nat.add(P, Ln), eNx), Nt.nlt.le(U32.to_nat(nx), Lim, hf2))
  +h16 = Nt.le.lt(Nat.add(16n, Nat.add(P, Ln)), Nat.add(16n, Lim), Lk.Bd(D), Nt.add.le.r(16n, Nat.add(P, Ln), Lim, hfit), hB)
  +ePL = Equal.cong(Nat, Nat, z => Nat.add(P, z), lsb, Ln, elsb)
  +hBs = Nt.lt.rw(Nat.add(16n, Nat.add(P, lsb)), Nat.add(16n, Nat.add(P, Ln)), Lk.Bd(D), Equal.cong(Nat, Nat, z => Nat.add(16n, z), Nat.add(P, lsb), Nat.add(P, Ln), ePL), h16)
  +eSP = Equal.trans(Nat, Nat.add(lsb, P), Nat.add(P, lsb), Nat.add(P, Ln), Nt.add.comm(lsb, P), ePL)
  +hbx = Nt.lt.rw(Nat.add(lsb, P), Nat.add(P, Ln), Lk.Bd(D), eSP, Nt.lt.k(16n, Nat.add(P, Ln), Lk.Bd(D), h16))
  +hP2 = Equal.trans(Nat, U32.to_nat(Lk.posn(sb, pp)), Nat.add(lsb, P), Nat.add(P, Ln), POSN(D, h2, sb, pp, P, {==}, hbx), eSP)
  HTK(D, t0, w0, L, U, p, ih, t, pp, h, len, fd, size, path, hw, hq, hP2, hfit, CG3G.PSW(D, hd, h2, h, t, hpf, pp, P, {==}, hBs))

def HSTEP(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +p: Nat, ih: IH(p, D, t0, w0, L, U), +t: Arr.D.BT, +pp: U32,
    +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String,
    +hpf: {Arr.AR.perf(D, t) == True{} : Bool}, +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hs: {HO(Tar.CsHead{h, len, fd, size, path}, L, U) == True{} : Bool},
    c: Bool, +hc: {U32.is_le((pp + len : U32), L) == c : Bool})
    -> CR(Tar.cf_go(p, Bool.and(c, U32.is_lt((pp + len : U32), L)), Tar.cs_after(c, h, len, fd, size, path), Tar.cs_put(c, h, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}), L), D, t0, w0, L):
  match c:
    case False{}:
      ih(False{}, Tar.CsHead{h, len, fd, size, path}, t, pp, hpf, hw, hq, hl, hs)
    case True{}:
      +a = Nat.is_eq(U32.to_nat(len), String.length(h))
      +b = Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(len)), U)
      HT(D, t0, w0, L, U, eU, hd, h2, hB, p, ih, t, pp, h, len, fd, size, path, hpf, hw, hq, hl,
        CE5.NEQ(U32.to_nat(len), String.length(h), CG3G.ANDL(a, b, hs)), CG3G.ANDR(a, b, hs), hc)

# A data step: a read of what fits
# --------------------------------

def DSTEP(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +p: Nat, +t: Arr.D.BT, +pp: U32,
    +fd: U32, +size: U64.U64, +at: U64.U64, +path: String,
    +hpf: {Arr.AR.perf(D, t) == True{} : Bool}, +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool})
    -> CR(Tar.cf_go(1n+p, True{}, Tar.CsData{fd, size, at, path}, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}, L), D, t0, w0, L):
  +P = U32.to_nat(pp)
  +Lim = U32.to_nat(L)
  +sub = U64.sub(size, at)
  +room = (L - pp : U32)
  +take = U64.clamp(sub, room)
  +TN = U32.to_nat(take)
  +np = (pp + take : U32)
  +eR = Arr.BP.U.sub(L, pp, Nt.le.flip(P, Lim, hl))
  +eT = CE5.CLAMP(sub, room)
  +hT2 = Nt.le.rwb(TN, U32.to_nat(room), Nat.sub(Lim, P), eR, Nt.le.rw(TN, Nat.min(U64.to_nat(sub), U32.to_nat(room)), U32.to_nat(room), eT, CE5.MINR(U64.to_nat(sub), U32.to_nat(room))))
  +hPT = CE5.ASLE(P, Lim, TN, hT2, hl)
  +eNp = Arr.BP.U.add(pp, take, Nt.le.lt(Nat.add(P, TN), Lim, Arr.C4.Nat.up(32n, 1n), hPT, Nt.u.val(L)))
  (t, ({==}, ({==}, (hpf, (hw, (hq, (eNp, Nt.le.rw(U32.to_nat(np), Nat.add(P, TN), Lim, eNp, hPT))))))))

# The fill
# --------

def CFW(+D: Nat, +t0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    fuel: Nat, more: Bool, src: Tar.Cs, +t: Arr.D.BT, +pp: U32,
    +h: {Arr.AR.perf(D, t) == True{} : Bool}, +hw: {CG3G.WL(D, t, w0) == CG3G.WL(D, t0, w0) : List<&2, U32>},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hs: {HO(src, L, U) == True{} : Bool})
    -> CR(Tar.cf_go(fuel, more, src, Words.Sink{Arr.AR.toArr(t), U32.shln(1, D), pp}, L), D, t0, w0, L):
  match fuel more src:
    case 0n False{} Tar.CsNext{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n False{} Tar.CsHead{h0, len, fd, size, path}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n False{} Tar.CsData{fd, size, at, path}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n False{} Tar.CsPad{left}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n False{} Tar.CsZero{left}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n False{} Tar.CsDone{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n True{} Tar.CsNext{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n True{} Tar.CsHead{h0, len, fd, size, path}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n True{} Tar.CsData{fd, size, at, path}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n True{} Tar.CsPad{left}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n True{} Tar.CsZero{left}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 0n True{} Tar.CsDone{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p False{} Tar.CsNext{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p False{} Tar.CsHead{h0, len, fd, size, path}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p False{} Tar.CsData{fd, size, at, path}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p False{} Tar.CsPad{left}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p False{} Tar.CsZero{left}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p False{} Tar.CsDone{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p True{} Tar.CsNext{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+p True{} Tar.CsDone{}:
      (t, (pp, ({==}, (h, (hw, (hq, hl))))))
    case 1n+(+p) True{} Tar.CsHead{+h0, +len, +fd, +size, +path}:
      HSTEP(D, t0, w0, L, U, eU, hd, h2, hB, p, m => s => t2 => q2 => h3 => hw2 => hq2 => hl2 => hs2 => CFW(D, t0, w0, L, U, eU, hd, h2, hB, p, m, s, t2, q2, h3, hw2, hq2, hl2, hs2),
        t, pp, h0, len, fd, size, path, h, hw, hq, hl, hs, U32.is_le((pp + len : U32), L), {==})
    case 1n+(+p) True{} Tar.CsData{+fd, +size, +at, +path}:
      DSTEP(D, t0, w0, L, p, t, pp, fd, size, at, path, h, hw, hq, hl)
    case 1n+(+p) True{} Tar.CsPad{+left}:
      ZS_P(D, t0, w0, L, U, p, m => s => t2 => q2 => h3 => hw2 => hq2 => hl2 => hs2 => CFW(D, t0, w0, L, U, eU, hd, h2, hB, p, m, s, t2, q2, h3, hw2, hq2, hl2, hs2),
        t, pp, left, h, hw, hq, hl, CE4.PT(left, pp, L, hl))
    case 1n+(+p) True{} Tar.CsZero{+left}:
      ZS_Z(D, t0, w0, L, U, p, m => s => t2 => q2 => h3 => hw2 => hq2 => hl2 => hs2 => CFW(D, t0, w0, L, U, eU, hd, h2, hB, p, m, s, t2, q2, h3, hw2, hq2, hl2, hs2),
        t, pp, left, h, hw, hq, hl, CE4.PT(left, pp, L, hl))
