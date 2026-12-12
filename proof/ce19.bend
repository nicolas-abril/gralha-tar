# tar_entries, create half: the configuration facts and the world facts
# CE_PLAIN needs. CFG: for every thread count, tar c's plain configuration
# m_cfg(False, level, threads, True) has depth D < 30 and payload L with
# 16 + L < Bd(D) (ce17's hd, h2, hBL) and cap 2^D (hcap). The thread count
# is split as in phase 1's cf.bend (below 16: each literal; else the
# budget is 60); per literal the facts are U32 WORD computations (cfgok),
# turned into Nat facts with the exponent abstract (no closed 2^k Nat).
# WORLD: rt_ok and small_b taken apart into cr20 RUNM's hypotheses and
# cr7's kbr (ce16 RFR for the roots' fullness), as cr20 TC does.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./cr6.bend as C6
import ./cr7.bend as C7
import ./fsm1.bend as F1
import ./ce16.bend as CE16

# The configuration
# -----------------

# the facts as U32 words: d < 29, 16 <= 2^(2 + d), L < 2^(2 + d) - 16
def cfgok(+d: U32, +L: U32) -> Bool:
  +A = Arr.AR.A.pow(2n+U32.to_nat(d))
  Bool.and(U32.is_lt(d, 29), Bool.and(U32.is_le(16, A), U32.is_lt(L, (A - 16 : U32))))

def NOTT(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# a < b - c (Nat) -> c + a < b
def LTSUB(+a: Nat, b: Nat, c: Nat, h: {Nat.is_lt(a, Nat.sub(b, c)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, a), b) == True{} : Bool}:
  match b, c:
    case +b, 0n:
      %Lk.sub0(b) : {Nat.is_lt(a, _) == True{} : Bool}
      h
    case 0n, 1n+q:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Nat.add(1n+q, a), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h))
    case 1n+p, 1n+q:
      LTSUB(a, p, q, h)

def DLT(+d: U32, +L: U32, +h: {cfgok(d, L) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(d), 29n) == True{} : Bool}:
  Nt.u.lt(d, 29, Arr.BP.and.l(U32.is_lt(d, 29), Bool.and(U32.is_le(16, Arr.AR.A.pow(2n+U32.to_nat(d))), U32.is_lt(L, (Arr.AR.A.pow(2n+U32.to_nat(d)) - 16 : U32))), h))

def CHD(+d: U32, +L: U32, +h: {cfgok(d, L) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(d), 32n) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(d), 29n, 32n, DLT(d, L, h), {==})

def CH2(+d: U32, +L: U32, +h: {cfgok(d, L) == True{} : Bool}) -> {Nat.is_lt(2n+U32.to_nat(d), 32n) == True{} : Bool}:
  Arr.BP.lt.trans(U32.to_nat(d), 29n, 30n, DLT(d, L, h), {==})

def CBL(+d: U32, +L: U32, +h: {cfgok(d, L) == True{} : Bool}) -> {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(d))) == True{} : Bool}:
  +D = U32.to_nat(d)
  +A = Arr.AR.A.pow(2n+D)
  +hr = Arr.BP.and.r(U32.is_lt(d, 29), Bool.and(U32.is_le(16, A), U32.is_lt(L, (A - 16 : U32))), h)
  +h16 = Arr.BP.and.l(U32.is_le(16, A), U32.is_lt(L, (A - 16 : U32)), hr)
  +hL = Nt.u.lt(L, (A - 16 : U32), Arr.BP.and.r(U32.is_le(16, A), U32.is_lt(L, (A - 16 : U32)), hr))
  +nz = NOTT(Nat.is_lt(U32.to_nat(A), U32.to_nat(16)), Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(A), U32.to_nat(16))), U32.is_le(16, A), True{}, Equal.sym(Bool, U32.is_le(16, A), Bool.not(Nat.is_lt(U32.to_nat(A), U32.to_nat(16))), Arr.BP.U.le(16, A)), h16))
  +es = Arr.BP.U.sub(A, 16, nz)
  +ep = Arr.AR.pow.val(2n+D, CH2(d, L, h))
  +e2 = Equal.trans(Nat, U32.to_nat((A - 16 : U32)), Nat.sub(U32.to_nat(A), 16n), Nat.sub(Arr.AR.P2(2n+D), 16n), es,
    Equal.cong(Nat, Nat, z => Nat.sub(z, 16n), U32.to_nat(A), Arr.AR.P2(2n+D), ep))
  +h3 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(L), Nat.sub(Arr.AR.P2(2n+D), 16n)), Nat.is_lt(U32.to_nat(L), U32.to_nat((A - 16 : U32))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(L), z), Nat.sub(Arr.AR.P2(2n+D), 16n), U32.to_nat((A - 16 : U32)), Equal.sym(Nat, U32.to_nat((A - 16 : U32)), Nat.sub(Arr.AR.P2(2n+D), 16n), e2)), hL)
  LTSUB(U32.to_nat(L), Arr.AR.P2(2n+D), 16n, h3)

# tar c's plain configuration
def C0(+level: U32, +threads: U32) -> Tar.Cfg:
  Tar.m_cfg(False{}, level, threads, True{})

def L0(+level: U32, +threads: U32) -> U32:
  Tar.bx_limit(Tar.Bx{0, 0, 0, U64.zero(), False{}, C0(level, threads)})

def ck(+level: U32, +th: U32) -> Bool:
  cfgok(Tar.cfg_depth(C0(level, th)), L0(level, th))

# th is a small literal k
def TK(+level: U32, +th: U32, +k: U32, +e: {U32.to_nat(th) == U32.to_nat(k) : Nat}, +hk: {ck(level, k) == True{} : Bool}) -> {ck(level, th) == True{} : Bool}:
  Equal.trans(Bool, ck(level, th), ck(level, k), True{}, Equal.cong(U32, Bool, t => ck(level, t), th, k, Nt.uinj(th, k, e)), hk)

def LO(n: Nat, +level: U32, +th: U32, +e: {U32.to_nat(th) == n : Nat}, +h: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {ck(level, th) == True{} : Bool}:
  match n:
    case 0n:
      TK(level, th, 0, e, {==})
    case 1n:
      TK(level, th, 1, e, {==})
    case 2n:
      TK(level, th, 2, e, {==})
    case 3n:
      TK(level, th, 3, e, {==})
    case 4n:
      TK(level, th, 4, e, {==})
    case 5n:
      TK(level, th, 5, e, {==})
    case 6n:
      TK(level, th, 6, e, {==})
    case 7n:
      TK(level, th, 7, e, {==})
    case 8n:
      TK(level, th, 8, e, {==})
    case 9n:
      TK(level, th, 9, e, {==})
    case 10n:
      TK(level, th, 10, e, {==})
    case 11n:
      TK(level, th, 11, e, {==})
    case 12n:
      TK(level, th, 12, e, {==})
    case 13n:
      TK(level, th, 13, e, {==})
    case 14n:
      TK(level, th, 14, e, {==})
    case 15n:
      TK(level, th, 15, e, {==})
    case 16n+x:
      Arr.C1.Bool.clash.ft({ck(level, th) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), h))

def ne0(n: Nat, h: {Nat.is_lt(n, 16n) == False{} : Bool}) -> {Cmp.is_eq(Nat.cmp(n, 0n)) == False{} : Bool}:
  match n:
    case 0n:
      Arr.C1.Bool.clash.tf({Cmp.is_eq(Nat.cmp(0n, 0n)) == False{} : Bool}, h)
    case 1n+p:
      {==}

def gt(n: Nat, m: Nat, h: {Nat.is_lt(n, 1n+m) == False{} : Bool}) -> {Cmp.is_gt(Nat.cmp(n, m)) == True{} : Bool}:
  match n m:
    case 0n m:
      Arr.C1.Bool.clash.tf({Cmp.is_gt(Nat.cmp(0n, m)) == True{} : Bool}, h)
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      gt(a, b, h)

# th >= 16: the budget is 60
def B60(+th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {Tar.batch_chunk_budget(th) == 60 : U32}:
  +n = U32.to_nat(th)
  +h0 = Equal.trans(Bool, U32.is_eq(th, 0), Cmp.is_eq(Nat.cmp(n, 0n)), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(th, 0), Nat.cmp(n, U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(n, U32.to_nat(0)), U32.cmp(th, 0), Arr.BP.U.cmp(th, 0))), ne0(n, hb))
  +h15 = Equal.trans(Bool, U32.is_gt(th, 15), Cmp.is_gt(Nat.cmp(n, 15n)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), U32.cmp(th, 15), Nat.cmp(n, U32.to_nat(15)), Equal.sym(Cmp, Nat.cmp(n, U32.to_nat(15)), U32.cmp(th, 15), Arr.BP.U.cmp(th, 15))), gt(n, 15n, hb))
  +e1 = Equal.cong(Bool, U32, b => Tar.pick(U32.is_gt(Tar.pick(b, 1, th), 15), 60, (Tar.pick(b, 1, th) * 4 : U32)), U32.is_eq(th, 0), False{}, h0)
  +e2 = Equal.cong(Bool, U32, b => Tar.pick(b, 60, (th * 4 : U32)), U32.is_gt(th, 15), True{}, h15)
  Equal.trans(U32, Tar.batch_chunk_budget(th), Tar.pick(U32.is_gt(th, 15), 60, (th * 4 : U32)), 60, e1, e2)

def ckc(+c: U32) -> Bool:
  +dp = Tar.batch_depth(c)
  cfgok(dp, (0 + (c * 253952 : U32) : U32))

def HI(+level: U32, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == False{} : Bool}) -> {ck(level, th) == True{} : Bool}:
  +e = Equal.cong(U32, Bool, c => ckc(c), Tar.batch_chunk_budget(th), 60, B60(th, hb))
  Equal.trans(Bool, ck(level, th), ckc(60), True{}, e, {==})

def SP(b: Bool, +level: U32, +th: U32, +hb: {Nat.is_lt(U32.to_nat(th), 16n) == b : Bool}) -> {ck(level, th) == True{} : Bool}:
  match b:
    case True{}:
      LO(U32.to_nat(th), level, th, {==}, hb)
    case False{}:
      HI(level, th, hb)

def CK(+level: U32, +th: U32) -> {ck(level, th) == True{} : Bool}:
  SP(Nat.is_lt(U32.to_nat(th), 16n), level, th, {==})

# ce17's hd, h2, hBL, hcap at tar c's plain configuration, handed to k
def CFG(+level: U32, +threads: U32, -R: Type,
    k: @hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C0(level, threads))), 32n) == True{} : Bool} ->
       @h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C0(level, threads))), 32n) == True{} : Bool} ->
       @hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L0(level, threads))), Lk.Bd(U32.to_nat(Tar.cfg_depth(C0(level, threads))))) == True{} : Bool} ->
       @hcap: {Tar.cfg_cap(C0(level, threads)) == U32.shln(1, U32.to_nat(Tar.cfg_depth(C0(level, threads)))) : U32} -> R) -> R:
  +d = Tar.cfg_depth(C0(level, threads))
  +L = L0(level, threads)
  +h = CK(level, threads)
  k(CHD(d, L, h), CH2(d, L, h), CBL(d, L, h), {==})

# The world
# ---------

# rt_ok and small_b (any bounds) taken apart: cr20 RUNM's world hypotheses
# and cr7's kbr, handed to k
def WORLD(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +ok: {Wo.rt_ok(w, roots0) == True{} : Bool}, +sm: {Sm.small_b(w, roots0, U, B40, B64) == True{} : Bool}, -R: Type,
    k: @hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool} ->
       @hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool} ->
       @hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool} ->
       @hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool} ->
       @hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool} ->
       @hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool} ->
       @hk: {C7.kbr(roots0, w, B40) == True{} : Bool} -> R) -> R:
  +fok = F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))), ok)
  +fs = F1.andl(M.fs_ok(w), M.ids_ok(w), fok)
  +hsm = F1.andr(Bool.and(Bool.and(Nat.is_le(M.nlen(Fs.nodes(w)), B64), Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U)), Bool.and(Sm.sz_ok(Fs.nodes(w), B64), Sm.kb_roots(roots0, w, B40))), Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U), sm)
  +hab = F1.andl(Bool.and(Bool.and(Nat.is_le(M.nlen(Fs.nodes(w)), B64), Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U)), Bool.and(Sm.sz_ok(Fs.nodes(w), B64), Sm.kb_roots(roots0, w, B40))), Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U), sm)
  +ha = F1.andl(Bool.and(Nat.is_le(M.nlen(Fs.nodes(w)), B64), Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U)), Bool.and(Sm.sz_ok(Fs.nodes(w), B64), Sm.kb_roots(roots0, w, B40)), hab)
  +hb = F1.andr(Bool.and(Nat.is_le(M.nlen(Fs.nodes(w)), B64), Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U)), Bool.and(Sm.sz_ok(Fs.nodes(w), B64), Sm.kb_roots(roots0, w, B40)), hab)
  +hnlen = C6.LE_LT1(M.nlen(Fs.nodes(w)), B64, F1.andl(Nat.is_le(M.nlen(Fs.nodes(w)), B64), Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U), ha))
  +hnl = F1.andr(Nat.is_le(M.nlen(Fs.nodes(w)), B64), Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U), ha)
  +hkb = F1.andr(Sm.sz_ok(Fs.nodes(w), B64), Sm.kb_roots(roots0, w, B40), hb)
  +hsz = F1.andl(Sm.sz_ok(Fs.nodes(w), B64), Sm.kb_roots(roots0, w, B40), hb)
  +hcd = F1.andr(M.is_dir(M.nget(Fs.nodes(w), Fs.root(w))), M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))), F1.andl(Bool.and(M.is_dir(M.nget(Fs.nodes(w), Fs.root(w))), M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w)))), Bool.and(M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.root(w))), Fs.nodes(w)), M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)))), fs))
  +hno = F1.andl(M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.root(w))), Fs.nodes(w)), M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w))), F1.andr(Bool.and(M.is_dir(M.nget(Fs.nodes(w), Fs.root(w))), M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w)))), Bool.and(M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.root(w))), Fs.nodes(w)), M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)))), fs))
  k(hsm, hnl, hnlen, hsz, hno, hcd, C7.KBR(roots0, w, B40, hkb, CE16.RFR(w, roots0, ok)))
