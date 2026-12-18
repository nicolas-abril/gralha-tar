# tar t (run_list), part 2: the start, plain input. From S0(z, False),
# two steps: QWho (OqY answers AWho{1, 1, 18}: not root) and the first
# read of the standard input (m_other: the window's bytes are z's first
# wcap()), then in_first/in_peek: z's first two bytes x, y are not gzip's
# magic (mg(x, y) == False, the form gzip.bend's word test takes on a
# packed window: mgw MAGW), so in_go(False, ..) starts the walk's first
# look at the window toArr(T0(z, K)) (K = to_nat(wcap())), CIn{got, 0,
# got < wcap(), "/dev/stdin"}.
#   XIN_P (oracle-free, Go level): the SXIn answer's step, any x and v.
#   START1: m_steps(1, S0(z, False)) == Mt{SXIn{..}, Mr{AData{..},
#     mw_new(OqY{0}, w_empty(), z, 1), False}} (STEP1 then steps it).
#   FIRST: the two composed, the first look with o (== u64_max()) and k0
#     (== wcap()) kept as variables (closed 2^20 / 2^20-ish Nats in a
#     conversion overflow the checker).
# HLk, WINk, W0k, W1k are gzr8's (copied: gzr8 imports the gzip run).
import Base
import ../core.bend as Tar
import ./ls1.bend as L1
import ./mgw.bend as Mg
import ./sk1.bend as S1
import ./aw.bend as Aw
import ./ak.bend as AK
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/bytes.bend as By
import ../../bend2-libs/u64/u64.bend as U64

# the first window's word tree: z's first K bytes
def T0(+z: List<&2, U32>, +K: Nat) -> Arr.D.BT:
  Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, K), []))

# gzip.bend's magic test on a window whose bytes 0 and 1 are x, y
def mg(+x: U32, +y: U32) -> Bool:
  U32.is_eq(By.b4(By.byte0(U32.and(x, 255)), By.byte0(U32.and(y, 255)), Word.zero(8n), Word.zero(8n)), 35615)

def HLk(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(List.take(&2, U32, z, K), [])), Lk.Bd(18n)) == True{} : Bool}:
  +L = Pk.lenn(List.take(&2, U32, z, K))
  +h1 = Nt.le.trans(L, K, U32.to_nat(Tar.wcap()), Mg.TKL(z, K), hK)
  +h2 = Nt.lelt(L, U32.to_nat(Tar.wcap()), Lk.Bd(18n), h1, Mg.BD18())
  %Equal.sym(Nat, Pk.lenn(Lk.rev_onto(List.take(&2, U32, z, K), [])), L, Lk.ro.len0(List.take(&2, U32, z, K))) : {Nat.is_lt(_, Lk.Bd(18n)) == True{} : Bool}
  h2

def W0k(+x: U32, +y: U32, +s: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}) -> {S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, K), [])), 0) == U32.and(x, 255) : U32}:
  +b = Mg.BYT(18n, {==}, List.take(&2, U32, Con{x, Con{y, s}}, K), HLk(Con{x, Con{y, s}}, K, hK), 0, 0n, {==}, Mg.bd0(Arr.AR.P2(18n), Arr.AR.p2.pos(18n)))
  Equal.trans(U32, S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, K), [])), 0), Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, K), 0n), U32.and(x, 255), b, Mg.A0(x, y, s, K, h2))

def W1k(+x: U32, +y: U32, +s: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}) -> {S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, K), [])), 1) == U32.and(y, 255) : U32}:
  +b = Mg.BYT(18n, {==}, List.take(&2, U32, Con{x, Con{y, s}}, K), HLk(Con{x, Con{y, s}}, K, hK), 1, 1n, {==}, Mg.bd1(Arr.AR.P2(18n), Arr.AR.p2.pos(18n)))
  Equal.trans(U32, S1.BV(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, Con{x, Con{y, s}}, K), [])), 1), Lk.at(List.take(&2, U32, Con{x, Con{y, s}}, K), 1n), U32.and(y, 255), b, Mg.A1(x, y, s, K, h2))

def WINk(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0) == Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, K), []))) : Array<U32>}:
  +e0 = Equal.cong(List<&2, U32>, Array<U32>, xs => Tar.wb_go(List.take(&2, U32, xs, K), Array.new(U32, 18n, 0), 0), List.drop(&2, U32, z, U64.to_nat(U64.zero())), z, Mg.DZ0(z))
  Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Tar.wb_go(List.take(&2, U32, z, K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, K), []))), e0, Aw.wb.new(18n, {==}, {==}, List.take(&2, U32, z, K), HLk(z, K, hK)))

# WINk with the window named T0 (the fold kept off the window's array)
def WINT(+z: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0) == Arr.AR.toArr(T0(z, K)) : Array<U32>}:
  Equal.trans(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, K), []))), Arr.AR.toArr(T0(z, K)),
    WINk(z, K, hK), Equal.cong(Arr.D.BT, Array<U32>, t => Arr.AR.toArr(t), Pk.packr(18n, Lk.rev_onto(List.take(&2, U32, z, K), [])), T0(z, K), {==}))

# the magic test on the first window
def MGF(+x: U32, +y: U32, +s: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}) -> {Gz.is_gzip(Arr.AR.toArr(T0(Con{x, Con{y, s}}, K))) == (Arr.AR.toArr(T0(Con{x, Con{y, s}}, K)), mg(x, y)) : Array<U32> & Bool}:
  Mg.MAGW(T0(Con{x, Con{y, s}}, K), U32.and(x, 255), U32.and(y, 255), W0k(x, y, s, K, hK, h2), W1k(x, y, s, K, hK, h2))

# in_go with no gzip: the walk's first look
def IG(+m: Bool, +hm: {m == False{} : Bool}, +sh: Bool, -A: Array<U32>, +g: U32, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +X: Tar.Xs, +v: Bool) -> {Tar.in_go(m, sh, A, g, Tar.u64_max(), X, v) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, A, Tar.CIn{g, U64.zero(), sh, "/dev/stdin"}}, X, v) : Tar.Go}:
  %Equal.sym(Bool, m, False{}, hm) : {Tar.in_go(_, sh, A, g, Tar.u64_max(), X, v) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, A, Tar.CIn{g, U64.zero(), sh, "/dev/stdin"}}, X, v) : Tar.Go}
  %ho : {Tar.in_go(False{}, sh, A, g, _, X, v) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, A, Tar.CIn{g, U64.zero(), sh, "/dev/stdin"}}, X, v) : Tar.Go}
  {==}

def IP(+x: U32, +y: U32, +s: List<&2, U32>, +K: Nat, +hK: {Nat.is_lt(K, 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +h2: {Nat.is_lt(1n, K) == True{} : Bool}, +hm: {mg(x, y) == False{} : Bool}, +g: U32, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +X: Tar.Xs, +v: Bool) -> {Tar.in_peek(Gz.is_gzip(Arr.AR.toArr(T0(Con{x, Con{y, s}}, K))), g, False{}, X, v) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(Con{x, Con{y, s}}, K)), Tar.CIn{g, U64.zero(), U32.is_lt(g, Tar.wcap()), "/dev/stdin"}}, X, v) : Tar.Go}:
  %Equal.sym(Array<U32> & Bool, Gz.is_gzip(Arr.AR.toArr(T0(Con{x, Con{y, s}}, K))), (Arr.AR.toArr(T0(Con{x, Con{y, s}}, K)), mg(x, y)), MGF(x, y, s, K, hK, h2)) : {Tar.in_peek(_, g, False{}, X, v) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(Con{x, Con{y, s}}, K)), Tar.CIn{g, U64.zero(), U32.is_lt(g, Tar.wcap()), "/dev/stdin"}}, X, v) : Tar.Go}
  IG(mg(x, y), hm, U32.is_lt(g, Tar.wcap()), Arr.AR.toArr(T0(Con{x, Con{y, s}}, K)), g, o, ho, X, v)

# the first read's answer, stepped (Go level, any oracle): the first look
def XIN_P(+x: U32, +y: U32, +s: List<&2, U32>, +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +hm: {mg(x, y) == False{} : Bool}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +X: Tar.Xs, +v: Bool) -> {Tar.step(Tar.SXIn{False{}, X, v}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, Con{x, Con{y, s}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, Con{x, Con{y, s}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(Con{x, Con{y, s}}, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, Con{x, Con{y, s}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, Con{x, Con{y, s}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, X, v) : Tar.Go}:
  +z : List<&2, U32> = Con{x, Con{y, s}}
  +K = U32.to_nat(k0)
  +g = Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), 0)
  +hK = Equal.trans(Bool, Nat.is_lt(U32.to_nat(k0), 1n+U32.to_nat(Tar.wcap())), Nat.is_lt(U32.to_nat(Tar.wcap()), 1n+U32.to_nat(Tar.wcap())), True{}, Equal.cong(U32, Bool, u => Nat.is_lt(U32.to_nat(u), 1n+U32.to_nat(Tar.wcap())), k0, Tar.wcap(), ek), Nt.lt.self(U32.to_nat(Tar.wcap())))
  +h2 = Equal.trans(Bool, Nat.is_lt(1n, U32.to_nat(k0)), Nat.is_lt(1n, U32.to_nat(Tar.wcap())), True{}, Equal.cong(U32, Bool, u => Nat.is_lt(1n, U32.to_nat(u)), k0, Tar.wcap(), ek), Mg.UNTm(1, Tar.wcap(), {==}))
  %Equal.sym(Array<U32>, Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), K), Array.new(U32, 18n, 0), 0), Arr.AR.toArr(T0(z, K)), WINT(z, K, hK)) : {Tar.step(Tar.SXIn{False{}, X, v}, Tar.AData{(_, g)}) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, K)), Tar.CIn{g, U64.zero(), U32.is_lt(g, Tar.wcap()), "/dev/stdin"}}, X, v) : Tar.Go}
  IP(x, y, s, K, hK, h2, hm, g, o, ho, X, v)

# run_list's first step, in pieces whose conversions stay generic (a
# conversion that meets the read's answer at the literal wcap() expands
# it): OqY answers QWho with AWho{1, 1, 18} (not root), x_in asks the
# first read, m_turn hands it to m_answer
def MW0(+xt: U32, +z: List<&2, U32>) -> Tar.Mw:
  Tar.mw_new(Tar.OqY{0}, Tar.w_empty(), z, xt)

def MT(-q: Tar.Req, -st: Tar.St, -mw: Tar.Mw) -> {Tar.m_turn(Tar.Go{q, st}, mw) == Tar.Mt{st, Tar.m_answer(q, mw)} : Tar.Mt}:
  {==}

def QW(+xt: U32, +z: List<&2, U32>) -> {Tar.m_answer(Tar.QWho{}, MW0(xt, z)) == Tar.Mr{Tar.AWho{1, 1, 18}, MW0(xt, z), False{}} : Tar.Mr}:
  {==}

def SW(-mw: Tar.Mw) -> {Tar.m_steps(1n, Tar.Mt{Tar.SXWho{False{}, False{}, "-"}, Tar.Mr{Tar.AWho{1, 1, 18}, mw, False{}}}) == Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(False{}), False{}, "-"), mw) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.Mt{Tar.SXWho{False{}, False{}, "-"}, Tar.Mr{Tar.AWho{1, 1, 18}, mw, False{}}}), Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(U32.is_eq(1, 0)), False{}, "-"), mw), Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(False{}), False{}, "-"), mw),
    AK.SWK(False{}, False{}, "-", 1, 1, 18, mw), Equal.cong(Bool, Tar.Mt, b => Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(b), False{}, "-"), mw), U32.is_eq(1, 0), False{}, {==}))

def XI() -> {Tar.x_in(False{}, Tar.xs_new(False{}), False{}, "-") == Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}} : Tar.Go}:
  AK.XIK(False{}, Tar.xs_new(False{}), False{})

def START1(+xt: U32, +z: List<&2, U32>) -> {Tar.m_steps(1n, L1.S0(xt, z, False{})) == Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, MW0(xt, z))} : Tar.Mt}:
  -A : Tar.Mt = Tar.Mt{Tar.SXWho{False{}, False{}, "-"}, Tar.Mr{Tar.AWho{1, 1, 18}, MW0(xt, z), False{}}}
  -Bm : Tar.Mt = Tar.Mt{Tar.SXWho{False{}, False{}, "-"}, Tar.m_answer(Tar.QWho{}, MW0(xt, z))}
  +e0 = Equal.trans(Tar.Mt, L1.S0(xt, z, False{}), Bm, A, MT(Tar.QWho{}, Tar.SXWho{False{}, False{}, "-"}, MW0(xt, z)), Equal.cong(Tar.Mr, Tar.Mt, r => Tar.Mt{Tar.SXWho{False{}, False{}, "-"}, r}, Tar.m_answer(Tar.QWho{}, MW0(xt, z)), Tar.Mr{Tar.AWho{1, 1, 18}, MW0(xt, z), False{}}, QW(xt, z)))
  +e1 = Equal.cong(Tar.Mt, Tar.Mt, t => Tar.m_steps(1n, t), L1.S0(xt, z, False{}), A, e0)
  +e2 = Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, MW0(xt, z)), Tar.x_in(False{}, Tar.xs_new(False{}), False{}, "-"), Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}}, XI())
  Equal.trans(Tar.Mt, Tar.m_steps(1n, L1.S0(xt, z, False{})), Tar.m_steps(1n, A), Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, MW0(xt, z))}, e1, Equal.trans(Tar.Mt, Tar.m_steps(1n, A), Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(False{}), False{}, "-"), MW0(xt, z)), Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, MW0(xt, z))}, SW(MW0(xt, z)), Equal.trans(Tar.Mt, Tar.m_turn(Tar.x_in(False{}, Tar.xs_new(False{}), False{}, "-"), MW0(xt, z)), Tar.m_turn(Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}}, MW0(xt, z)), Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, MW0(xt, z))}, e2, MT(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, MW0(xt, z)))))

# the read's answer (m_other), k0 a variable (instantiated by application:
# a conversion never meets to_nat(wcap()))
# (any window A: the answer only carries it)
def AQF.a(+xt: U32, +z: List<&2, U32>, +k0: U32, -A: Array<U32>) -> {Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), A, 0, k0}, MW0(xt, z)) == Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), A, 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}} : Tar.Mr}:
  {==}

def AQF(+xt: U32, +z: List<&2, U32>, +k0: U32) -> {Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, k0}, MW0(xt, z)) == Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}} : Tar.Mr}:
  AQF.a(xt, z, k0, Array.new(U32, 18n, 0))

# a running state, one step
def STEP1(-st: Tar.St, -a: Tar.Ans, -mw: Tar.Mw) -> {Tar.m_steps(1n, Tar.Mt{st, Tar.Mr{a, mw, False{}}}) == Tar.m_turn(Tar.step(st, a), mw) : Tar.Mt}:
  {==}

# the magic test's value on any input of two bytes or more (else True:
# the start lemma refutes it)
def mgz(+z: List<&2, U32>) -> Bool:
  match z:
    case Con{x, t}:
      match t:
        case Con{y, s}:
          mg(x, y)
        case Nil{}:
          True{}
    case Nil{}:
      True{}

# XIN_P at a variable input
def XIN_Z(+z: List<&2, U32>, +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +hm: {mgz(z) == False{} : Bool}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}) -> {Tar.step(Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}) : Tar.Go}:
  match z:
    case Con{+x, +t}:
      match t:
        case Con{+y, +s}:
          XIN_P(x, y, s, k0, ek, hm, o, ho, Tar.xs_new(False{}), False{})
        case Nil{}:
          Arr.C1.Bool.clash.tf({Tar.step(Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, Con{x, Nil{}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, Con{x, Nil{}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(Con{x, Nil{}}, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, Con{x, Nil{}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, Con{x, Nil{}}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}) : Tar.Go}, hm)
    case Nil{}:
      Arr.C1.Bool.clash.tf({Tar.step(Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, Nil{}, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, Nil{}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}) == Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(Nil{}, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, Nil{}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, Nil{}, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}) : Tar.Go}, hm)

# two steps are one and one (t a variable: no run is evaluated)
def MS2(t: Tar.Mt) -> {Tar.m_steps(2n, t) == Tar.m_steps(1n, Tar.m_steps(1n, t)) : Tar.Mt}:
  L1.MS_ADD(1n, 1n, t)

# so: two steps from S0 to the walk's first look at the window of z's
# first K = to_nat(k0) bytes, k0 == wcap(), o == u64_max() (z kept a
# variable: at a concrete z the read's answer would be computed)
def FIRST(+xt: U32, +z: List<&2, U32>, +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +hm: {mgz(z) == False{} : Bool}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}) -> {Tar.m_steps(2n, L1.S0(xt, z, False{})) == Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}), MW0(xt, z)) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(2n, L1.S0(xt, z, False{})), Tar.m_steps(1n, Tar.m_steps(1n, L1.S0(xt, z, False{}))), Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}), MW0(xt, z)), MS2(L1.S0(xt, z, False{})), Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_steps(1n, L1.S0(xt, z, False{}))), Tar.m_steps(1n, Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}}}), Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}), MW0(xt, z)), Equal.cong(Tar.Mt, Tar.Mt, t => Tar.m_steps(1n, t), Tar.m_steps(1n, L1.S0(xt, z, False{})), Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}}}, Equal.trans(Tar.Mt, Tar.m_steps(1n, L1.S0(xt, z, False{})), Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, MW0(xt, z))}, Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}}}, START1(xt, z), Equal.trans(Tar.Mt, Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, MW0(xt, z))}, Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, k0}, MW0(xt, z))}, Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}}}, Equal.cong(U32, Tar.Mt, u => Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, u}, MW0(xt, z))}, Tar.wcap(), k0, Equal.sym(U32, k0, Tar.wcap(), ek)), Equal.cong(Tar.Mr, Tar.Mt, r => Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, r}, Tar.m_answer(Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, k0}, MW0(xt, z)), Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}}, AQF(xt, z, k0))))), Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.Mt{Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.Mr{Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z), False{}}}), Tar.m_turn(Tar.step(Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}), MW0(xt, z)), Tar.m_turn(Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}), MW0(xt, z)), STEP1(Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}, MW0(xt, z)), Equal.cong(Tar.Go, Tar.Mt, q => Tar.m_turn(q, MW0(xt, z)), Tar.step(Tar.SXIn{False{}, Tar.xs_new(False{}), False{}}, Tar.AData{(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), Array.new(U32, 18n, 0), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0))}), Tar.pl_go(Tar.xinner(o), o, Tar.AcWin{Tar.WHead{0}, Arr.AR.toArr(T0(z, U32.to_nat(k0))), Tar.CIn{Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), U64.zero(), U32.is_lt(Tar.llen(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(U64.zero())), U32.to_nat(k0)), 0), Tar.wcap()), "/dev/stdin"}}, Tar.xs_new(False{}), False{}), XIN_Z(z, k0, ek, hm, o, ho)))))
