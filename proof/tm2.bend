# tar_total on the real machine (route B), part 2: the potential and the
# walk. Every look of the walk (pl_go) spends a unit of its inner fuel f,
# every fs answer one too (x_spend), and a yield (f spent: f set to K =
# xinner(o) = 2^20 again) a unit of its U64 count o; so pot(f, o) = f +
# 2^21 o falls at each of them (YL: pot(K, o - 1) < pot(0, o)). A state
# waiting for an answer holds its (f, o) (SX and SXEntW in their Cx), and
# its potential sp is 4 pot(f, o) plus a small constant (at most 2: the
# few requests made between two spends, SXEntW -> SX, SOArr -> SXStop ->
# SX, SXMeta -> SXClose, SLv -> SOIn), so every step lowers it. The
# start's states sit above 4 Y (Y = 2^85 > pot(K, n) for any U64 n, VLE).
# Y is yq(gz) = 2^21 2^64 one(gz), one(gz) = 1 kept stuck on gz: the
# checker expands a closed 2^85 (or a 0-ary def of one) and overflows.
# xst says which states belong to tar x (the others' steps never come up).
#
# gok(g, G): a request whose state is fine (xst) with sp below G, or a stop
# (QDie, QDone, QExit with SDie or SEnd). The walk's lemmas (from WIN, RD
# down) take the walk at fuel (f, o) with 2 + 4 pot(f, o) < G and give
# what it does next with aok (a request as gok, or a look); arrays and
# states are not Data, so they hand on the value with its equation and
# fact (AR, GR) where the induction over pl_go (PL) needs it. The fs
# layer's lemmas need nothing of x_ans: x_spend spends first (XSP), then
# x_out (XOUT) takes any move. The deferred pass (x_fin, XF) and its
# wrapped form (walk_next's, XFW) end, die, or ask an fs call as SX at the
# walk's (f, o).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./tm1.bend as T1
import ./ak.bend as AK
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/u64/proof/nat.bend as Nx
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/gzip.bend as Gzip

# Arithmetic
# ----------

# a walk at inner fuel f with o yields left
def pot(+f: Nat, o: U64.U64) -> Nat:
  Nat.add(f, U64.up(21n, U64.to_nat(o)))

def qd(x: Nat) -> Nat:
  Nat.double(Nat.double(x))

# p < G from 1 + p < G
def LTP(+p: Nat, G: Nat, +h: {Nat.is_lt(1n+p, G) == True{} : Bool}) -> {Nat.is_lt(p, G) == True{} : Bool}:
  match G:
    case 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(p, 0n) == True{} : Bool}, h)
    case 1n+g:
      Arr.V.Lt.succ(p, g, h)

# x <= B from x == B
def LEB(+x: Nat, +B: Nat, +e: {x == B : Nat}) -> {Nat.is_lt(x, 1n+B) == True{} : Bool}:
  %e : {Nat.is_lt(x, 1n+_) == True{} : Bool}
  Nt.lt.self(x)

# 2x < 2y from x < y
def D1(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  LTP(Nat.double(a), Nat.double(b), Nt.DM(1n+a, b, h))

# 3 + 4a < 4b from a < b
def QLT(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(3n+qd(a), qd(b)) == True{} : Bool}:
  Nt.DM(2n+Nat.double(a), Nat.double(b), Nt.DM(1n+a, b, h))

# 4a <= 4b from a <= b
def QLE(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(qd(a), 1n+qd(b)) == True{} : Bool}:
  Nt.DM(Nat.double(a), Nat.double(b), Nt.DM(a, b, h))

# x < 2x for x > 0
def DBL(x: Nat, +h: {Nat.is_lt(0n, x) == True{} : Bool}) -> {Nat.is_lt(x, Nat.double(x)) == True{} : Bool}:
  match x:
    case 0n:
      h
    case 1n+(+y):
      Nt.LE2(y)

# xinner(o) is 2^20: the one closed compare of the inner fuel (is_eq of the
# two numbers, evaluated once; an EQUALITY by conversion overflows the
# checker). Everything else about xinner is stated over up(d, 1) (UPD at
# a symbolic d) and reached from here by rewriting.
# XIE / KLT / rl29 XGE take their exponent as d with e: d == K, so the
# closed K is met only in e (a statement off in its exponent fails there,
# not in a 2^20-long compare).
def XIE(o: U64.U64, +d: Nat, +e: {d == 20n : Nat}) -> {Tar.xinner(o) == U64.up(d, 1n) : Nat}:
  match o:
    case U64.U64{hi, lo}:
      %Equal.sym(Nat, d, 20n, e) : {Tar.xinner(U64.U64{hi, lo}) == U64.up(_, 1n) : Nat}
      Pk.eq.true(Tar.xinner(U64.U64{hi, lo}), U64.up(20n, 1n), {==})

# up(1 + d, v) is up(d, v) doubled (symbolic d)
def UPD(+d: Nat, +v: Nat) -> {U64.up(1n+d, v) == Nat.double(U64.up(d, v)) : Nat}:
  {==}

def KLT(+o: U64.U64, +d: Nat, +e: {d == 21n : Nat}) -> {Nat.is_lt(Tar.xinner(o), U64.up(d, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, d, 21n, e) : {Nat.is_lt(Tar.xinner(o), U64.up(_, 1n)) == True{} : Bool}
  +U = U64.up(20n, 1n)
  +e1 = Equal.cong(Nat, Bool, y => Nat.is_lt(y, U64.up(21n, 1n)), Tar.xinner(o), U, XIE(o, 20n, {==}))
  +f = Equal.cong(Nat, Bool, y => Nat.is_lt(U, y), U64.up(21n, 1n), Nat.double(U), UPD(20n, 1n))
  Equal.trans(Bool, Nat.is_lt(Tar.xinner(o), U64.up(21n, 1n)), Nat.is_lt(U, U64.up(21n, 1n)), True{}, e1,
    Equal.trans(Bool, Nat.is_lt(U, U64.up(21n, 1n)), Nat.is_lt(U, Nat.double(U)), True{}, f, DBL(U, Nx.pos0(20n))))

# u64's law is_zero (its proof's body)
def ISZ(+h: U32, +l: U32) -> {U64.is_zero(U64.U64{h, l}) == Nat.is_eq(U64.to_nat(U64.U64{h, l}), 0n) : Bool}:
  Equal.trans(Bool, Bool.and(U32.is_zero(h), U32.is_zero(l)), Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Nat.is_eq(Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), 0n),
    Equal.sym(Bool, Cmp.is_eq(U64.lex(U32.cmp(h, 0), U32.cmp(l, 0))), Bool.and(Cmp.is_eq(U32.cmp(h, 0)), Cmp.is_eq(U32.cmp(l, 0))), Nx.LEXEQ(U32.cmp(h, 0), U32.cmp(l, 0))),
    Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U64.cmp(U64.U64{h, l}, U64.zero()), Nat.cmp(U64.to_nat(U64.U64{h, l}), U64.to_nat(U64.zero())), UP.CMP(U64.U64{h, l}, U64.zero())))

def NZ1.n(t: Nat, +h: {Nat.is_eq(t, 0n) == False{} : Bool}) -> {Nat.is_lt(t, 1n) == False{} : Bool}:
  match t:
    case 0n:
      h
    case 1n+u:
      Arr.V.Lt.no0(u)

# a U64 that is not 0 is 1 + its predecessor (sub_u32(o, 1))
def NZ1(o: U64.U64, +h: {U64.is_zero(o) == False{} : Bool}) -> {Nat.is_lt(U64.to_nat(o), 1n) == False{} : Bool}:
  match o:
    case U64.U64{+hi, +lo}:
      NZ1.n(U64.to_nat(U64.U64{hi, lo}), Equal.trans(Bool, Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), U64.is_zero(U64.U64{hi, lo}), False{}, Equal.sym(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), ISZ(hi, lo)), h))

def SUB0(u: Nat) -> {Nat.sub(u, 0n) == u : Nat}:
  match u:
    case 0n:
      {==}
    case 1n+x:
      {==}

def PRED(+t: Nat, +h: {Nat.is_lt(t, 1n) == False{} : Bool}) -> {t == 1n+Nat.sub(t, 1n) : Nat}:
  match t:
    case 0n:
      Arr.C1.Bool.clash.ft({0n == 1n+Nat.sub(0n, 1n) : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+u):
      Equal.cong(Nat, Nat, z => 1n+z, u, Nat.sub(u, 0n), Equal.sym(Nat, Nat.sub(u, 0n), u, SUB0(u)))

def YL.g(+K: Nat, +t: Nat, +hK: {Nat.is_lt(K, U64.up(21n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, U64.up(21n, t)), U64.up(21n, 1n+t)) == True{} : Bool}:
  %Equal.sym(Nat, U64.up(21n, 1n+t), Nat.add(U64.up(21n, 1n), U64.up(21n, t)), Nx.up1(21n, t)) : {Nat.is_lt(Nat.add(K, U64.up(21n, t)), _) == True{} : Bool}
  Nt.lt.add2(K, U64.up(21n, 1n), U64.up(21n, t), U64.up(21n, t), hK, Nt.lt.self(U64.up(21n, t)))

# o's predecessor: to_nat(o) = 1 + to_nat(sub_u32(o, 1))
def YE(+o: U64.U64, +h: {U64.is_zero(o) == False{} : Bool}) -> {U64.to_nat(o) == 1n+U64.to_nat(U64.sub_u32(o, 1)) : Nat}:
  Equal.trans(Nat, U64.to_nat(o), 1n+Nat.sub(U64.to_nat(o), 1n), 1n+U64.to_nat(U64.sub_u32(o, 1)), PRED(U64.to_nat(o), NZ1(o, h)), Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(U64.to_nat(o), 1n), U64.to_nat(U64.sub_u32(o, 1)), Equal.sym(Nat, U64.to_nat(U64.sub_u32(o, 1)), Nat.sub(U64.to_nat(o), 1n), Equal.trans(Nat, U64.to_nat(U64.sub_u32(o, 1)), Nat.sub(U64.to_nat(o), U32.to_nat(1)), Nat.sub(U64.to_nat(o), 1n), UP.SUBU32LE(o, 1, Equal.trans(Bool, Nat.is_lt(U64.to_nat(o), U32.to_nat(1)), Nat.is_lt(U64.to_nat(o), 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U64.to_nat(o), z), U32.to_nat(1), 1n, Nt.one()), NZ1(o, h))), Equal.cong(Nat, Nat, z => Nat.sub(U64.to_nat(o), z), U32.to_nat(1), 1n, Nt.one())))))

# up(k, a) <= up(k, b) for a <= b
def UPLE(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(U64.up(k, a), 1n+U64.up(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      Nt.DM(U64.up(p, a), U64.up(p, b), UPLE(p, a, b, h))

# K + 2^21 t < 2^21 T for t < T and K < 2^21
def VLg(+K: Nat, +t: Nat, +T: Nat, +hK: {Nat.is_lt(K, U64.up(21n, 1n)) == True{} : Bool}, +ht: {Nat.is_lt(t, T) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, U64.up(21n, t)), U64.up(21n, T)) == True{} : Bool}:
  Nt.lt.le2(Nat.add(K, U64.up(21n, t)), U64.up(21n, 1n+t), U64.up(21n, T), YL.g(K, t, hK), UPLE(21n, 1n+t, T, ht))

# x < Y and Y = Z give x < Z
def LTR(+x: Nat, +Y: Nat, +Z: Nat, +e: {Y == Z : Nat}, +h: {Nat.is_lt(x, Y) == True{} : Bool}) -> {Nat.is_lt(x, Z) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(x, Z), Nat.is_lt(x, Y), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), Z, Y, Equal.sym(Nat, Y, Z, e)), h)

# K + 2^21 t < 2^21 T for T = 1 + t (T abstract: the checker would expand
# 2^21 (1 + t) when it meets pot)
def YL.h(+K: Nat, +t: Nat, +T: Nat, +hK: {Nat.is_lt(K, U64.up(21n, 1n)) == True{} : Bool}, +e: {T == 1n+t : Nat}) -> {Nat.is_lt(Nat.add(K, U64.up(21n, t)), U64.up(21n, T)) == True{} : Bool}:
  LTR(Nat.add(K, U64.up(21n, t)), U64.up(21n, 1n+t), U64.up(21n, T), Equal.cong(Nat, Nat, z => U64.up(21n, z), 1n+t, T, Equal.sym(Nat, T, 1n+t, e)), YL.g(K, t, hK))

# a yield lowers the potential: pot(K, o - 1) < pot(0, o)
def YL(+K: Nat, +hK: {Nat.is_lt(K, U64.up(21n, 1n)) == True{} : Bool}, +o: U64.U64, +h: {U64.is_zero(o) == False{} : Bool}) -> {Nat.is_lt(pot(K, U64.sub_u32(o, 1)), U64.up(21n, U64.to_nat(o))) == True{} : Bool}:
  YL.h(K, U64.to_nat(U64.sub_u32(o, 1)), U64.to_nat(o), hK, YE(o, h))

# pot(K, n) < 2^21 T for n < T (T abstract)
def VLE.h(+K: Nat, +hK: {Nat.is_lt(K, U64.up(21n, 1n)) == True{} : Bool}, +n: U64.U64, +T: Nat, +ht: {Nat.is_lt(U64.to_nat(n), T) == True{} : Bool}) -> {Nat.is_lt(pot(K, n), U64.up(21n, T)) == True{} : Bool}:
  VLg(K, U64.to_nat(n), T, hK, ht)

# 1 <= one(g) <= 1, its value kept folded behind g: a def whose unfolding
# is a closed 2^85 would be evaluated by the checker and expanded
def one(g: Bool) -> Nat:
  match g:
    case True{}:
      1n
    case False{}:
      1n

def ONE(+g: Bool) -> {Nat.is_lt(1n, 1n+one(g)) == True{} : Bool}:
  match g:
    case True{}:
      {==}
    case False{}:
      {==}

def ONE2(+g: Bool) -> {Nat.is_lt(one(g), 1n+1n) == True{} : Bool}:
  match g:
    case True{}:
      {==}
    case False{}:
      {==}

# 2^85 (2^21 2^64)
def yq(g: Bool) -> Nat:
  U64.up(21n, U64.up(64n, one(g)))

# the walk at the start of input n is below 4 yq: pot(K, n) < 2^21 2^64
def VQG(+n: U64.U64, +g: Bool) -> {Nat.is_lt(qd(pot(Tar.xinner(n), n)), 1n+qd(yq(g))) == True{} : Bool}:
  QLE(pot(Tar.xinner(n), n), yq(g), Arr.V.Lt.succ(pot(Tar.xinner(n), n), yq(g), VLE.h(Tar.xinner(n), KLT(n, 21n, {==}), n, U64.up(64n, one(g)), Nt.lt.le2(U64.to_nat(n), U64.up(64n, 1n), U64.up(64n, one(g)), UP.VAL(n), UPLE(64n, 1n, one(g), ONE(g))))))


# VQG with the inner fuel's xinner(m) apart from the yields' count n (x_gz's
# file walks, gzip'd and plain: xinner(size), u64_max())
def VQG2(+m: U64.U64, +n: U64.U64, +g: Bool) -> {Nat.is_lt(qd(pot(Tar.xinner(m), n)), 1n+qd(yq(g))) == True{} : Bool}:
  QLE(pot(Tar.xinner(m), n), yq(g), Arr.V.Lt.succ(pot(Tar.xinner(m), n), yq(g), VLE.h(Tar.xinner(m), KLT(m, 21n, {==}), n, U64.up(64n, one(g)), Nt.lt.le2(U64.to_nat(n), U64.up(64n, 1n), U64.up(64n, one(g)), UP.VAL(n), UPLE(64n, 1n, one(g), ONE(g))))))
# The potential
# -------------

# a Cx's walk fuel
def cpot(k: Tar.Cx) -> Nat:
  match k:
    case Tar.CxWalk{a, src, +f, o, v, off, size, n}:
      pot(f, o)
    case Tar.CxFin{rest, code, line, +f, o}:
      pot(f, o)

# the states of tar x
def xst(st: Tar.St) -> Bool:
  match st:
    case Tar.SXChk{gz, v, file}:
      True{}
    case Tar.SXChk2{gz, v, file}:
      True{}
    case Tar.SXWho{gz, v, file}:
      True{}
    case Tar.SXOpen{gz, x, v}:
      True{}
    case Tar.SXSize{gz, x, v, path}:
      True{}
    case Tar.SXIn{gz, x, v}:
      True{}
    case Tar.SXFirst{gz, x, v, path, size, k}:
      True{}
    case Tar.SOIn{s, src, f, o}:
      True{}
    case Tar.SLv{pre, t, post, k}:
      match k:
        case Tar.SOIn{s, src, f, o}:
          True{}
        case _:
          False{}
    case Tar.SOArr{w, src, f, o, x, v}:
      True{}
    case Tar.SXEntW{r, k}:
      True{}
    case Tar.SX{mc, xo, x, k}:
      True{}
    case Tar.SXMeta{fd, w, a, src, f, o, x, v}:
      True{}
    case Tar.SXClose{w, a, src, f, o, x, v}:
      True{}
    case Tar.SXStop{x, line, f, o}:
      True{}
    case Tar.SOIn2{w, base, keep, want, path, f, o, x, v}:
      True{}
    case Tar.SOFeed{w, s, start, k, path, f, o, x, v}:
      True{}
    case Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}:
      True{}
    case Tar.SOYield{w, s, path, f, o, x, v}:
      True{}
    case Tar.SOWin{w, a, src, o, x, v}:
      True{}
    case Tar.SORd{w, q, path, o, x, v}:
      True{}
    case _:
      False{}

# a state's potential
def sp(st: Tar.St) -> Nat:
  match st:
    case Tar.SXChk{gz, v, file}:
      5n+qd(yq(gz))
    case Tar.SXChk2{gz, v, file}:
      4n+qd(yq(gz))
    case Tar.SXWho{gz, v, file}:
      3n+qd(yq(gz))
    case Tar.SXOpen{gz, x, v}:
      2n+qd(yq(gz))
    case Tar.SXSize{gz, x, v, path}:
      1n+qd(yq(gz))
    case Tar.SXIn{gz, x, v}:
      qd(yq(gz))
    case Tar.SXFirst{gz, x, v, path, size, k}:
      qd(yq(gz))
    case Tar.SOIn{s, src, f, o}:
      qd(pot(f, o))
    case Tar.SLv{pre, t, post, k}:
      match k:
        case Tar.SOIn{s, src, f, o}:
          1n+qd(pot(f, o))
        case _:
          0n
    case Tar.SOArr{w, src, f, o, x, v}:
      2n+qd(pot(f, o))
    case Tar.SXEntW{r, k}:
      1n+qd(cpot(k))
    case Tar.SX{mc, xo, x, k}:
      qd(cpot(k))
    case Tar.SXMeta{fd, w, a, src, f, o, x, v}:
      1n+qd(pot(f, o))
    case Tar.SXClose{w, a, src, f, o, x, v}:
      qd(pot(f, o))
    case Tar.SXStop{x, line, f, o}:
      1n+qd(pot(f, o))
    case Tar.SOIn2{w, base, keep, want, path, f, o, x, v}:
      qd(pot(f, o))
    case Tar.SOFeed{w, s, start, k, path, f, o, x, v}:
      qd(pot(f, o))
    case Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}:
      qd(pot(f, o))
    case Tar.SOYield{w, s, path, f, o, x, v}:
      qd(pot(f, o))
    case Tar.SOWin{w, a, src, +o, x, v}:
      qd(pot(Tar.xinner(o), o))
    case Tar.SORd{w, q, path, +o, x, v}:
      qd(pot(Tar.xinner(o), o))
    case _:
      0n

# the run's invariant and potential (over its state)
def Ii(t: Tar.Mt) -> Bool:
  match t:
    case Tar.Mt{st, r}:
      xst(st)

def Pp(t: Tar.Mt) -> Nat:
  match t:
    case Tar.Mt{st, r}:
      sp(st)

# a request that ends the run
def stq(q: Tar.Req) -> Bool:
  match q:
    case Tar.QDie{l}:
      True{}
    case Tar.QDone{}:
      True{}
    case Tar.QExit{c, l}:
      True{}
    case _:
      False{}

# a request whose state is fine with potential below G, or an end
def gok(g: Tar.Go, +G: Nat) -> Bool:
  match g:
    case Tar.Go{q, st}:
      match st:
        case Tar.SDie{}:
          stq(q)
        case Tar.SEnd{}:
          stq(q)
        case Tar.SXChk{gz, v, file}:
          Nat.is_lt(5n+qd(yq(gz)), G)
        case Tar.SXChk2{gz, v, file}:
          Nat.is_lt(4n+qd(yq(gz)), G)
        case Tar.SXWho{gz, v, file}:
          Nat.is_lt(3n+qd(yq(gz)), G)
        case Tar.SXOpen{gz, x, v}:
          Nat.is_lt(2n+qd(yq(gz)), G)
        case Tar.SXSize{gz, x, v, path}:
          Nat.is_lt(1n+qd(yq(gz)), G)
        case Tar.SXIn{gz, x, v}:
          Nat.is_lt(qd(yq(gz)), G)
        case Tar.SXFirst{gz, x, v, path, size, k}:
          Nat.is_lt(qd(yq(gz)), G)
        case Tar.SOIn{s, src, f, o}:
          Nat.is_lt(qd(pot(f, o)), G)
        case Tar.SLv{pre, t, post, k}:
          match k:
            case Tar.SOIn{s, src, f, o}:
              Nat.is_lt(1n+qd(pot(f, o)), G)
            case _:
              False{}
        case Tar.SOArr{w, src, f, o, x, v}:
          Nat.is_lt(2n+qd(pot(f, o)), G)
        case Tar.SXEntW{r, k}:
          Nat.is_lt(1n+qd(cpot(k)), G)
        case Tar.SX{mc, xo, x, k}:
          Nat.is_lt(qd(cpot(k)), G)
        case Tar.SXMeta{fd, w, a, src, f, o, x, v}:
          Nat.is_lt(1n+qd(pot(f, o)), G)
        case Tar.SXClose{w, a, src, f, o, x, v}:
          Nat.is_lt(qd(pot(f, o)), G)
        case Tar.SXStop{x, line, f, o}:
          Nat.is_lt(1n+qd(pot(f, o)), G)
        case Tar.SOIn2{w, base, keep, want, path, f, o, x, v}:
          Nat.is_lt(qd(pot(f, o)), G)
        case Tar.SOFeed{w, s, start, k, path, f, o, x, v}:
          Nat.is_lt(qd(pot(f, o)), G)
        case Tar.SOFeedIn{w, s, off, start, k, path, f, o, x, v}:
          Nat.is_lt(qd(pot(f, o)), G)
        case Tar.SOYield{w, s, path, f, o, x, v}:
          Nat.is_lt(qd(pot(f, o)), G)
        case Tar.SOWin{w, a, src, +o, x, v}:
          Nat.is_lt(qd(pot(Tar.xinner(o), o)), G)
        case Tar.SORd{w, q2, path, +o, x, v}:
          Nat.is_lt(qd(pot(Tar.xinner(o), o)), G)
        case _:
          False{}

# what the walk does next: a request as gok, or a look
def aok(act: Tar.Act, +G: Nat) -> Bool:
  match act:
    case Tar.AcGo{g}:
      gok(g, G)
    case Tar.AcWin{w, a, src}:
      True{}
    case Tar.AcRd{w, q, path}:
      True{}

def AR(e: Tar.Act, +G: Nat) -> Type:
  Sigma<&1, &1, Tar.Act, y => Sigma<&1, &1, {e == y : Tar.Act}, _ => {aok(y, G) == True{} : Bool}>>

def GR(e: Tar.Go, +G: Nat) -> Type:
  Sigma<&1, &1, Tar.Go, y => Sigma<&1, &1, {e == y : Tar.Go}, _ => {gok(y, G) == True{} : Bool}>>

def AG(e: Tar.Go, +G: Nat, +h: {gok(e, G) == True{} : Bool}) -> AR(Tar.AcGo{e}, G):
  (Tar.AcGo{e}, ({==}, h))

def GRF(-e: Tar.Go, +G: Nat, r: GR(e, G)) -> {gok(e, G) == True{} : Bool}:
  match r:
    case (y, q):
      match q:
        case (eq, h):
          %Equal.sym(Tar.Go, e, y, eq) : {gok(_, G) == True{} : Bool}
          h

def HEG(-g0: Tar.Go, +G: Nat, r: GR(g0, G)) -> AR(Tar.AcGo{g0}, G):
  match r:
    case (g, q):
      match q:
        case (e, hg):
          (Tar.AcGo{g}, (Equal.cong(Tar.Go, Tar.Act, z => Tar.AcGo{z}, g0, g, e), hg))

# the walk's bound at (f, o) for the constants 1 and 0
def H1(+f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> {Nat.is_lt(1n+qd(pot(f, o)), G) == True{} : Bool}:
  LTP(1n+qd(pot(f, o)), G, hG)

def H0(+f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}:
  LTP(qd(pot(f, o)), G, H1(f, o, G, hG))

# The end and the deferred pass
# -----------------------------

def XEND(ok: Bool, bad: Bool, +line: String, +G: Nat) -> {gok(Tar.x_end(ok, bad, line), G) == True{} : Bool}:
  match ok:
    case True{}:
      match bad:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      {==}

# a deferred directory's first move, at the pass's (f, o)
def XQF(r: Tar.Fx, -t: List<&2, Tar.Dm>, +c: U32, +line: String, +f: Nat, +o: U64.U64, +G: Nat, +h0: {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}) -> {gok(Tar.x_q(r, Tar.CxFin{t, c, line, f, o}), G) == True{} : Bool}:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      h0
    case Tar.FxSkip{x}:
      {==}
    case Tar.FxData{x, fd, m}:
      {==}

def XFN(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +G: Nat, +h0: {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}) -> {gok(Tar.x_fin_next(rest, x, line, f, o), G) == True{} : Bool}:
  match rest:
    case Nil{}:
      XEND(String.eq(line, ""), Tar.xs_is_bad(x), line, G)
    case Con{d, +t}:
      match d:
        case Tar.Dm{+cs, +m, +dev, +ino}:
          XQF(Tar.x_go(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), t, 0, line, f, o, G, h0)

def XF(+x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +G: Nat, +h0: {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}) -> {gok(Tar.x_fin(x, line, f, o), G) == True{} : Bool}:
  XFN(Tar.xs_take_defer(x), Tar.xs_no_defer(x), line, f, o, G, h0)

# the same under wrap (walk_next's x_fin at no fuel: wrap gives it the
# walk's)
def XENDW(ok: Bool, bad: Bool, +line: String, -src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat) -> {gok(Tar.wrap(Tar.x_end(ok, bad, line), src, f, o), G) == True{} : Bool}:
  match ok:
    case True{}:
      match bad:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      {==}

def XQW(r: Tar.Fx, -t: List<&2, Tar.Dm>, +c: U32, +line: String, -f0: Nat, -o0: U64.U64, -src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +h0: {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}) -> {gok(Tar.wrap(Tar.x_q(r, Tar.CxFin{t, c, line, f0, o0}), src, f, o), G) == True{} : Bool}:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      h0
    case Tar.FxSkip{x}:
      {==}
    case Tar.FxData{x, fd, m}:
      {==}

def XFNW(rest: List<&2, Tar.Dm>, +x: Tar.Xs, +line: String, -f0: Nat, -o0: U64.U64, -src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +h0: {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}) -> {gok(Tar.wrap(Tar.x_fin_next(rest, x, line, f0, o0), src, f, o), G) == True{} : Bool}:
  match rest:
    case Nil{}:
      XENDW(String.eq(line, ""), Tar.xs_is_bad(x), line, src, f, o, G)
    case Con{d, +t}:
      match d:
        case Tar.Dm{+cs, +m, +dev, +ino}:
          XQW(Tar.x_go(Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), 0, True{}, Tar.mh_path(m), Tar.xs_stk(x), dev, ino), x), t, 0, line, f0, o0, src, f, o, G, h0)

def XFW(+x: Tar.Xs, +line: String, +f0: Nat, +o0: U64.U64, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +h0: {Nat.is_lt(qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.x_fin(x, line, f0, o0), src, f, o), G):
  (Tar.wrap(Tar.x_fin(x, line, f0, o0), src, f, o), ({==}, XFNW(Tar.xs_take_defer(x), Tar.xs_no_defer(x), line, f0, o0, src, f, o, G, h0)))

# stopped while it wants w: the data descriptor closed first (SXStop), or
# the pass
def XSTOP(w: Tar.Want, +x: Tar.Xs, +line: String, +f: Nat, +o: U64.U64, +G: Nat, +h1: {Nat.is_lt(1n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.x_stop(w, x, line, f, o), G):
  match w:
    case Tar.WData{+fd, +m, +left, +t, +pad}:
      (Tar.x_stop(Tar.WData{fd, m, left, t, pad}, x, line, f, o), ({==}, h1))
    case Tar.WHead{+t}:
      (Tar.x_stop(Tar.WHead{t}, x, line, f, o), ({==}, XF(x, line, f, o, G, LTP(qd(pot(f, o)), G, h1))))
    case Tar.WSkip{+left, +t, +pad}:
      (Tar.x_stop(Tar.WSkip{left, t, pad}, x, line, f, o), ({==}, XF(x, line, f, o, G, LTP(qd(pot(f, o)), G, h1))))
    case Tar.WEnd{}:
      (Tar.x_stop(Tar.WEnd{}, x, line, f, o), ({==}, XF(x, line, f, o, G, LTP(qd(pot(f, o)), G, h1))))
    case Tar.WMeta{+m, +t}:
      (Tar.x_stop(Tar.WMeta{m, t}, x, line, f, o), ({==}, XF(x, line, f, o, G, LTP(qd(pot(f, o)), G, h1))))

# a regular file's data written: its metadata (SXMeta)
def FMT(+fd: U32, +mh: Hd.Mh, -w: Tar.Want, -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +h1: {Nat.is_lt(1n+qd(pot(f, o)), G) == True{} : Bool}) -> {gok(Tar.x_fmeta(fd, mh, w, a, src, f, o, x, v), G) == True{} : Bool}:
  match mh:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      h1

# The member walk_next decides, wrapped
# -------------------------------------

def LVG(r: Tar.Lv, +t: U64.U64, +p: Nat, a: Array<U32>, +off: U32, +size: U64.U64, +n: U32, +x: Tar.Xs, +v: Bool, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.lv_go(r, t, p, a, off, size, n, x, v), src, f, o), G):
  match r:
    case Tar.Lv{+pre, +post, +uw, +gw}:
      (Tar.wrap(Tar.lv_go(Tar.Lv{pre, post, uw, gw}, t, p, a, off, size, n, x, v), src, f, o), ({==}, H1(f, o, G, hG)))

def LVB(r: Array<U32> & String, +g: U32, +x: Tar.Xs, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +p: Nat, +v: Bool, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.lv_begin(r, g, x, name, size, kind, off, n, p, v), src, f, o), G):
  match r:
    case (a, +gs):
      +x2 = Tar.xs_globals(gs, (off - g : U32), x)
      +m = Tar.x_meta(gs, (off - g : U32), x2, name, size, kind)
      LVG(Tar.lv_wd(x2, m, name), Tar.mh_mtime(m), p, a, off, size, n, x2, v, src, f, o, G, hG)

def LEM(verbose: Bool, +x: Tar.Xs, +kind: U32, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.list_emit(verbose, x, kind, p, a, name, size, off, n), src, f, o), G):
  match verbose:
    case False{}:
      (Tar.wrap(Tar.list_emit(False{}, x, kind, p, a, name, size, off, n), src, f, o), ({==}, H0(f, o, G, hG)))
    case True{}:
      +g = Tar.pick(U32.is_le(Tar.xs_at(x), off), Tar.xs_at(x), off)
      LVB(Ustar.bytes_str(a, g, (off + 512 - g : U32)), g, x, name, size, kind, off, n, p, True{}, src, f, o, G, hG)

def XBG(r: Array<U32> & String, +g: U32, +x: Tar.Xs, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +v: Bool, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.x_begin(r, g, x, name, size, kind, off, n, v), src, f, o), G):
  match r:
    case (a, +gs):
      (Tar.wrap(Tar.x_begin((a, gs), g, x, name, size, kind, off, n, v), src, f, o), ({==}, H1(f, o, G, hG)))

def WEM(on: Bool, +x: Tar.Xs, +kind: U32, +v: Bool, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.walk_emit(on, x, kind, v, p, a, name, size, off, n), src, f, o), G):
  match on:
    case False{}:
      LEM(v, x, kind, p, a, name, size, off, n, src, f, o, G, hG)
    case True{}:
      +g = Tar.pick(U32.is_le(Tar.xs_at(x), off), Tar.xs_at(x), off)
      XBG(Ustar.bytes_str(a, g, (off + 512 - g : U32)), g, x, name, size, kind, off, n, v, src, f, o, G, hG)

def WSM(bad: Bool, +x: Tar.Xs, +kind: U32, +v: Bool, +p: Nat, a: Array<U32>, +name: String, +size: U64.U64, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.walk_sum(bad, x, kind, v, p, a, name, size, off, n), src, f, o), G):
  match bad:
    case True{}:
      XFW(x, "tar: header checksum error", 0n, U64.zero(), src, f, o, G, H0(f, o, G, hG))
    case False{}:
      WEM(Tar.xs_on(x), x, kind, v, p, a, name, size, off, n, src, f, o, G, hG)

def WRN(a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, +x: Tar.Xs, +v: Bool, src: Tar.Src, +f: Nat, +o: U64.U64, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> GR(Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, name, size, kind, off, False{}}, n, x, v), src, f, o), G):
  WSM(U32.is_eq(kind, Ustar.bad_kind()), x, kind, v, 0n, a, name, size, off, n, src, f, o, G, hG)

# The walk
# --------

# a refill: a fill of the file (SOArr) or of the standard input (SOIn2),
# or the gzip source on
def RF(+f: Nat, +o: U64.U64, w: Tar.Want, +s: U32, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.refill(f, o, w, s, a, src, x, v), G):
  match src:
    case Tar.CFile{n, base, size, path}:
      (Tar.refill(f, o, w, s, a, Tar.CFile{n, base, size, path}, x, v), ({==}, hG))
    case Tar.CIn{n, base, eof, path}:
      (Tar.refill(f, o, w, s, a, Tar.CIn{n, base, eof, path}, x, v), ({==}, H0(f, o, G, hG)))
    case Tar.CGz{gs, n, eof, path}:
      (Tar.refill(f, o, w, s, a, Tar.CGz{gs, n, eof, path}, x, v), ({==}, {==}))

def HN(long: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_name(long, a, name, size, kind, off, n, src, f, o, x, v), G):
  match long:
    case True{}:
      (Tar.hd_name(True{}, a, name, size, kind, off, n, src, f, o, x, v), ({==}, XF(x, "tar: a name longer than 65536 bytes", f, o, G, H0(f, o, G, hG))))
    case False{}:
      HEG(Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, name, size, kind, off, False{}}, n, x, v), src, f, o), G, WRN(a, name, size, kind, off, n, x, v, src, f, o, G, hG))

def HK(meta: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_kind(meta, a, name, size, kind, off, n, src, f, o, x, v), G):
  match meta:
    case True{}:
      (Tar.hd_kind(True{}, a, name, size, kind, off, n, src, f, o, x, v), ({==}, {==}))
    case False{}:
      HN(U32.is_lt(65536, Ustar.slen(name, 0)), a, name, size, kind, off, n, src, f, o, x, v, G, hG)

def HEND(short: Bool, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_end(short, a, src, f, o, x), G):
  match short:
    case True{}:
      (Tar.hd_end(True{}, a, src, f, o, x), ({==}, XF(x, "tar: unexpected end of archive", f, o, G, H0(f, o, G, hG))))
    case False{}:
      (Tar.hd_end(False{}, a, src, f, o, x), ({==}, {==}))

def HL(h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_live(h, n, src, f, o, x, v), G):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
      match end:
        case True{}:
          HEND(U32.is_ne(off, n) && U32.is_lt(n, (off + 512 : U32)), a, src, f, o, x, G, hG)
        case False{}:
          HK(Tar.meta_kind(kind), a, name, size, kind, off, n, src, f, o, x, v, G, hG)

def HIN(fits: Bool, far: Bool, a: Array<U32>, +name: String, +size: U64.U64, +kind: U32, +off: U32, end: Bool, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_in(fits, far, a, name, size, kind, off, end, t, n, src, f, o, x, v), G):
  match fits:
    case True{}:
      HL(Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, Tar.xs_set_at(x, t), v, G, hG)
    case False{}:
      match far:
        case True{}:
          RF(f, o, Tar.WHead{t}, t, a, src, x, v, G, hG)
        case False{}:
          (Tar.hd_in(False{}, False{}, a, name, size, kind, off, end, t, n, src, f, o, x, v), ({==}, XF(x, "tar: a header larger than the window", f, o, G, H0(f, o, G, hG))))

def HF(h: Ustar.Hdr, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_fit(h, t, n, src, f, o, x, v), G):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, +end}:
      HIN(end || (U32.is_lt(off, 4294966784) && U32.is_le((off + 512 : U32), n)), U32.is_le(32768, t), a, name, size, kind, off, end, t, n, src, f, o, x, v, G, hG)

def HHG(h: Bool, a: Array<U32>, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_held_go(h, a, t, n, src, f, o, x, v), G):
  match h:
    case True{}:
      HL(Ustar.header_at_x(a, t, n), n, src, f, o, Tar.xs_set_at(x, t), v, G, hG)
    case False{}:
      RF(f, o, Tar.WHead{t}, t, a, src, x, v, G, hG)

def HH(r: Tar.Src & Bool, a: Array<U32>, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_held(r, a, t, n, f, o, x, v), G):
  match r:
    case (src, h):
      HHG(h, a, t, n, src, f, o, x, v, G, hG)

def HG(eof: Bool, room: Bool, a: Array<U32>, +t: U32, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.hd_go(eof, room, a, t, n, src, f, o, x, v), G):
  match eof:
    case True{}:
      HL(Ustar.header_at_x(a, t, n), n, src, f, o, Tar.xs_set_at(x, t), v, G, hG)
    case False{}:
      match room:
        case True{}:
          HF(Ustar.header_at_x(a, t, n), t, n, src, f, o, x, v, G, hG)
        case False{}:
          HH(Tar.src_held(src), a, t, n, f, o, x, v, G, hG)

def DT(done: Bool, none: Bool, eof: Bool, +fd: U32, +mh: Hd.Mh, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.dt_go(done, none, eof, fd, mh, left, take, t, pad, a, src, f, o, x, v), G):
  match done:
    case True{}:
      (Tar.dt_go(True{}, none, eof, fd, mh, left, take, t, pad, a, src, f, o, x, v), ({==}, FMT(fd, mh, Tar.WHead{(t + pad : U32)}, a, src, f, o, x, v, G, H1(f, o, G, hG))))
    case False{}:
      match none:
        case False{}:
          (Tar.dt_go(False{}, False{}, eof, fd, mh, left, take, t, pad, a, src, f, o, x, v), ({==}, hG))
        case True{}:
          match eof:
            case True{}:
              (Tar.dt_go(False{}, True{}, True{}, fd, mh, left, take, t, pad, a, src, f, o, x, v), ({==}, H1(f, o, G, hG)))
            case False{}:
              RF(f, o, Tar.WData{fd, mh, left, t, pad}, t, a, src, x, v, G, hG)

def SK(done: Bool, none: Bool, eof: Bool, +left: U64.U64, +take: U32, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.sk_go(done, none, eof, left, take, t, pad, a, src, f, o, x, v), G):
  match done:
    case True{}:
      (Tar.sk_go(True{}, none, eof, left, take, t, pad, a, src, f, o, x, v), ({==}, {==}))
    case False{}:
      match none:
        case False{}:
          (Tar.sk_go(False{}, False{}, eof, left, take, t, pad, a, src, f, o, x, v), ({==}, {==}))
        case True{}:
          match eof:
            case True{}:
              (Tar.sk_go(False{}, True{}, True{}, left, take, t, pad, a, src, f, o, x, v), ({==}, XF(x, "tar: unexpected end of archive", f, o, G, H0(f, o, G, hG))))
            case False{}:
              RF(f, o, Tar.WSkip{left, t, pad}, t, a, src, x, v, G, hG)

def EG(eof: Bool, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.end_go(eof, a, src, f, o, x, v), G):
  match eof:
    case True{}:
      (Tar.end_go(True{}, a, src, f, o, x, v), ({==}, XF(x, "", f, o, G, H0(f, o, G, hG))))
    case False{}:
      match src:
        case Tar.CGz{s, +n, e, path}:
          RF(f, o, Tar.WEnd{}, n, a, Tar.CGz{s, n, e, path}, x, v, G, hG)
        case Tar.CFile{n, b, z, path}:
          (Tar.end_go(False{}, a, Tar.CFile{n, b, z, path}, f, o, x, v), ({==}, XF(x, "", f, o, G, H0(f, o, G, hG))))
        case Tar.CIn{n, b, e, path}:
          (Tar.end_go(False{}, a, Tar.CIn{n, b, e, path}, f, o, x, v), ({==}, XF(x, "", f, o, G, H0(f, o, G, hG))))

# A pax or GNU header's read (WMeta): a look again, a refill, the pass, or
# the member through walk_next
def MSC(r: Tar.Ms & U32, src: Tar.Src, +G: Nat) -> AR(Tar.mx_scanned(r, src), G):
  match r:
    case (st, +t):
      match st:
        case Tar.Ms{m, a, go}:
          (Tar.mx_scanned((Tar.Ms{m, a, go}, t), src), ({==}, {==}))

def MKD(xh: Bool, sk: Bool, lh: Bool, kh: Bool, +m: Tar.Mx, h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_kind(xh, sk, lh, kh, m, h, n, src, f, o, x, v), G):
  match xh:
    case True{}:
      match m:
        case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err, +kv}:
          match h:
            case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
              (Tar.mt_kind(True{}, sk, lh, kh, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, {==}))
    case False{}:
      match sk:
        case True{}:
          match m:
            case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err, +kv}:
              match h:
                case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
                  (Tar.mt_kind(False{}, True{}, lh, kh, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, {==}))
        case False{}:
          match lh:
            case True{}:
              match m:
                case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err, +kv}:
                  match h:
                    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
                      (Tar.mt_kind(False{}, False{}, True{}, kh, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, {==}))
            case False{}:
              match kh:
                case True{}:
                  match m:
                    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err, +kv}:
                      match h:
                        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
                          (Tar.mt_kind(False{}, False{}, False{}, True{}, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, msize, hs, err, kv}, Ustar.Hdr{a, name, size, kind, off, end}, n, src, f, o, x, v), ({==}, {==}))
                case False{}:
                  match m:
                    case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +msize, +hs, +err, +kv}:
                      match h:
                        case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
                          HEG(Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, Ustar.pick_s(hp, Ustar.srev(path, ""), name), Bool.pick(U64.U64, hs, msize, size), kind, off, False{}}, n, Tar.xs_set_kv(x, kv), v), src, f, o), G, WRN(a, Ustar.pick_s(hp, Ustar.srev(path, ""), name), Bool.pick(U64.U64, hs, msize, size), kind, off, n, Tar.xs_set_kv(x, kv), v, src, f, o, G, hG))

def MHR(+m: Tar.Mx, h: Ustar.Hdr, +n: U32, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_hdr(m, h, n, src, f, o, x, v), G):
  match h:
    case Ustar.Hdr{a, +name, +size, +kind, +off, end}:
      match end:
        case True{}:
          (Tar.mt_hdr(m, Ustar.Hdr{a, name, size, kind, off, True{}}, n, src, f, o, x, v), ({==}, {==}))
        case False{}:
          MKD(U32.is_eq(kind, 120), U32.is_eq(kind, 103), U32.is_eq(kind, 76), U32.is_eq(kind, 75), m, Ustar.Hdr{a, name, size, kind, off, False{}}, n, src, f, o, x, v, G, hG)

def MHG(h: Bool, fits: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_held_go(h, fits, m, a, src, t, n, f, o, x, v), G):
  match h:
    case True{}:
      match fits:
        case True{}:
          MHR(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, G, hG)
        case False{}:
          RF(f, o, Tar.WMeta{m, t}, t, a, src, x, v, G, hG)
    case False{}:
      RF(f, o, Tar.WMeta{m, t}, t, a, src, x, v, G, hG)

def MHL(r: Tar.Src & Bool, fits: Bool, +m: Tar.Mx, a: Array<U32>, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_held(r, fits, m, a, t, n, f, o, x, v), G):
  match r:
    case (src, h):
      MHG(h, fits, m, a, src, t, n, f, o, x, v, G, hG)

def MHD(far: Bool, eof: Bool, fits: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_head(far, eof, fits, m, a, src, t, n, f, o, x, v), G):
  match far:
    case True{}:
      MHR(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, G, hG)
    case False{}:
      match eof:
        case True{}:
          match fits:
            case True{}:
              MHR(m, Ustar.header_at(a, t, n), n, src, f, o, x, v, G, hG)
            case False{}:
              (Tar.mt_head(False{}, True{}, False{}, m, a, src, t, n, f, o, x, v), ({==}, XF(x, "tar: unexpected end of archive", f, o, G, H0(f, o, G, hG))))
        case False{}:
          MHL(Tar.src_held(src), fits, m, a, t, n, f, o, x, v, G, hG)

def MTK(md: Tar.Md, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +G: Nat) -> AR(Tar.mt_take(md, m, a, src, t, room), G):
  match md:
    case Tar.MSkip{}:
      (Tar.mt_take(Tar.MSkip{}, m, a, src, t, room), ({==}, {==}))
    case Tar.MVal{}:
      (Tar.mt_take(Tar.MVal{}, m, a, src, t, room), ({==}, {==}))
    case Tar.MHead{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MLen{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MKey{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MPath{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MSize{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MName{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MKeep{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)
    case Tar.MLink{}:
      MSC(Tar.mx_scan(U32.to_nat(U64.clamp(Tar.mx_left(m), room)), Tar.Ms{m, a, True{}}, t), src, G)

def MDT(done: Bool, none: Bool, eof: Bool, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +room: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_data(done, none, eof, m, a, src, t, room, f, o, x, v), G):
  match done:
    case True{}:
      match m:
        case Tar.Mx{+md, +left, +pad, +rl, +dg, +key, +path, +pl, +hp, +size, +hs, +err, +kv}:
          (Tar.mt_data(True{}, none, eof, Tar.Mx{md, left, pad, rl, dg, key, path, pl, hp, size, hs, err, kv}, a, src, t, room, f, o, x, v), ({==}, {==}))
    case False{}:
      match none:
        case False{}:
          MTK(Tar.mx_md_of(m), m, a, src, t, room, G)
        case True{}:
          match eof:
            case True{}:
              (Tar.mt_data(False{}, True{}, True{}, m, a, src, t, room, f, o, x, v), ({==}, XF(x, "tar: unexpected end of archive", f, o, G, H0(f, o, G, hG))))
            case False{}:
              RF(f, o, Tar.WMeta{m, t}, t, a, src, x, v, G, hG)

def MER(e1: Bool, e2: Bool, md: Tar.Md, +m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +room: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_err(e1, e2, md, m, a, src, t, n, room, eof, f, o, x, v), G):
  match e1:
    case True{}:
      (Tar.mt_err(True{}, e2, md, m, a, src, t, n, room, eof, f, o, x, v), ({==}, XF(x, "tar: a name longer than 65536 bytes", f, o, G, H0(f, o, G, hG))))
    case False{}:
      match e2:
        case True{}:
          (Tar.mt_err(False{}, True{}, md, m, a, src, t, n, room, eof, f, o, x, v), ({==}, XF(x, "tar: bad pax size record", f, o, G, H0(f, o, G, hG))))
        case False{}:
          match md:
            case Tar.MHead{}:
              MHD(U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), eof, U32.is_lt(t, n) && U32.is_le(512, room), m, a, src, t, n, f, o, x, v, G, hG)
            case Tar.MSkip{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MLen{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MKey{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MPath{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MSize{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MVal{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MName{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MKeep{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)
            case Tar.MLink{}:
              MDT(U64.is_zero(Tar.mx_left(m)), U32.is_eq(room, 0), eof, m, a, src, t, room, f, o, x, v, G, hG)

def MG(+m: Tar.Mx, a: Array<U32>, src: Tar.Src, +t: U32, +n: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.mt_go(m, a, src, t, n, eof, f, o, x, v), G):
  MER(U32.is_eq(Tar.mx_err(m), 1), U32.is_eq(Tar.mx_err(m), 2), Tar.mx_md_of(m), m, a, src, t, n, Tar.room_at(t, n), eof, f, o, x, v, G, hG)

def WW(w: Tar.Want, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.win_want(w, a, src, n, eof, f, o, x, v), G):
  match w:
    case Tar.WHead{+t}:
      HG(eof, U32.is_lt(32768, n) && U32.is_le(t, (n - 32768 : U32)), a, t, n, src, f, o, x, v, G, hG)
    case Tar.WData{+fd, +mh, +left, +t, +pad}:
      +take = U64.clamp(left, Tar.room_at(t, n))
      DT(U64.is_zero(left), U32.is_eq(take, 0), eof, fd, mh, left, take, t, pad, a, src, f, o, x, v, G, hG)
    case Tar.WSkip{+left, +t, +pad}:
      +take = U64.clamp(left, Tar.room_at(t, n))
      SK(U64.is_zero(left), U32.is_eq(take, 0), eof, left, take, t, pad, a, src, f, o, x, v, G, hG)
    case Tar.WEnd{}:
      EG(eof, a, src, f, o, x, v, G, hG)
    case Tar.WMeta{+m, +t}:
      MG(m, a, src, t, n, eof, f, o, x, v, G, hG)

def WIN(src: Tar.Src, w: Tar.Want, a: Array<U32>, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.win_go(Tar.src_win(src), w, a, f, o, x, v), G):
  match src:
    case Tar.CFile{+n, +base, +size, path}:
      WW(w, a, Tar.CFile{n, base, size, path}, n, U64.le(U64.sub(size, base), U64.from_u32(n)), f, o, x, v, G, hG)
    case Tar.CIn{+n, base, +eof, path}:
      WW(w, a, Tar.CIn{n, base, eof, path}, n, eof, f, o, x, v, G, hG)
    case Tar.CGz{s, +n, +eof, path}:
      WW(w, a, Tar.CGz{s, n, eof, path}, n, eof, f, o, x, v, G, hG)

def GZF(seq: Bool, w: Tar.Want, a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, s: Rr.Gs, +path: U32, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.gz_fill(seq, w, a, off, start, k, s, path, f, o, x, v), G):
  match seq:
    case True{}:
      (Tar.gz_fill(True{}, w, a, off, start, k, s, path, f, o, x, v), ({==}, H0(f, o, G, hG)))
    case False{}:
      (Tar.gz_fill(False{}, w, a, off, start, k, s, path, f, o, x, v), ({==}, H0(f, o, G, hG)))

def RD(+f: Nat, +o: U64.U64, w: Tar.Want, q: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, +G: Nat, +hG: {Nat.is_lt(2n+qd(pot(f, o)), G) == True{} : Bool}) -> AR(Tar.rd_step(f, o, w, q, path, x, v), G):
  match q:
    case Rr.GWin{a, n, eof, s}:
      (Tar.rd_step(f, o, w, Rr.GWin{a, n, eof, s}, path, x, v), ({==}, {==}))
    case Rr.GFill{a, +off, +start, +k, s}:
      GZF(U32.is_eq(path, Tar.in_fd()), w, a, off, start, k, s, path, f, o, x, v, G, hG)
    case Rr.GYield{s}:
      (Tar.rd_step(f, o, w, Rr.GYield{s}, path, x, v), ({==}, H0(f, o, G, hG)))
    case Rr.GBad{st}:
      HEG(Tar.x_stop(w, x, Tar.gz_msg(st), f, o), G, XSTOP(w, x, Tar.gz_msg(st), f, o, G, H1(f, o, G, hG)))

# the inner fuel spent: a yield (one of o spent, its state's potential
# lower) or the step limit
def PKW(z: Bool, +o: U64.U64, +hz: {U64.is_zero(o) == z : Bool}, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(0n, o)), 1n+G) == True{} : Bool}) -> GR(Tar.park_win(z, o, w, a, src, x, v), G):
  match z:
    case True{}:
      (Tar.park_win(True{}, o, w, a, src, x, v), ({==}, {==}))
    case False{}:
      +o2 = U64.sub_u32(o, 1)
      (Tar.park_win(False{}, o, w, a, src, x, v), ({==}, Nt.lt.le2(qd(pot(Tar.xinner(o2), o2)), qd(pot(0n, o)), G, D1(Nat.double(pot(Tar.xinner(o2), o2)), Nat.double(pot(0n, o)), D1(pot(Tar.xinner(o2), o2), pot(0n, o), YL(Tar.xinner(o2), KLT(o2, 21n, {==}), o, hz))), hf)))

def PKR(z: Bool, +o: U64.U64, +hz: {U64.is_zero(o) == z : Bool}, w: Tar.Want, q: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(0n, o)), 1n+G) == True{} : Bool}) -> GR(Tar.park_rd(z, o, w, q, path, x, v), G):
  match z:
    case True{}:
      (Tar.park_rd(True{}, o, w, q, path, x, v), ({==}, {==}))
    case False{}:
      +o2 = U64.sub_u32(o, 1)
      (Tar.park_rd(False{}, o, w, q, path, x, v), ({==}, Nt.lt.le2(qd(pot(Tar.xinner(o2), o2)), qd(pot(0n, o)), G, D1(Nat.double(pot(Tar.xinner(o2), o2)), Nat.double(pot(0n, o)), D1(pot(Tar.xinner(o2), o2), pot(0n, o), YL(Tar.xinner(o2), KLT(o2, 21n, {==}), o, hz))), hf)))

# 4 + x < G from 6 + x < G (the walk's bound one look on)
def L4(+x: Nat, +G: Nat, +h: {Nat.is_lt(4n+x, G) == True{} : Bool}) -> {Nat.is_lt(x, G) == True{} : Bool}:
  LTP(x, G, LTP(1n+x, G, LTP(2n+x, G, LTP(3n+x, G, h))))

# the walk until its next request (the walk from act0, given as its value
# and fact): a request whose state is below G
def PL(+F: Nat, +o: U64.U64, -act0: Tar.Act, +G: Nat, r: AR(act0, G), +x: Tar.Xs, +v: Bool, +hG: {Nat.is_lt(2n+qd(pot(F, o)), G) == True{} : Bool}) -> GR(Tar.pl_go(F, o, act0, x, v), G):
  match F:
    case 0n:
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GR(Tar.pl_go(0n, o, _, x, v), G)
                  (g, ({==}, hy))
            case Tar.AcWin{w, a, src}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GR(Tar.pl_go(0n, o, _, x, v), G)
                  PKW(U64.is_zero(o), o, {==}, w, a, src, x, v, G, Arr.V.Lt.succ(qd(pot(0n, o)), G, H0(0n, o, G, hG)))
            case Tar.AcRd{w, b, path}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GR(Tar.pl_go(0n, o, _, x, v), G)
                  PKR(U64.is_zero(o), o, {==}, w, b, path, x, v, G, Arr.V.Lt.succ(qd(pot(0n, o)), G, H0(0n, o, G, hG)))
    case 1n+(+p):
      match r:
        case (y, q):
          match y:
            case Tar.AcGo{g}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcGo{g}, e) : GR(Tar.pl_go(1n+p, o, _, x, v), G)
                  (g, ({==}, hy))
            case Tar.AcWin{w, a, src}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcWin{w, a, src}, e) : GR(Tar.pl_go(1n+p, o, _, x, v), G)
                  PL(p, o, Tar.win_go(Tar.src_win(src), w, a, p, o, x, v), G, WIN(src, w, a, p, o, x, v, G, L4(2n+qd(pot(p, o)), G, hG)), x, v, L4(2n+qd(pot(p, o)), G, hG))
            case Tar.AcRd{w, b, path}:
              match q:
                case (e, hy):
                  %Equal.sym(Tar.Act, act0, Tar.AcRd{w, b, path}, e) : GR(Tar.pl_go(1n+p, o, _, x, v), G)
                  PL(p, o, Tar.rd_step(p, o, w, b, path, x, v), G, RD(p, o, w, b, path, x, v, G, L4(2n+qd(pot(p, o)), G, hG)), x, v, L4(2n+qd(pot(p, o)), G, hG))

# a look at the window (or the source) from a state at least 4 pot(f, o):
# a request below it
def PLT(+f: Nat, +o: U64.U64, w: Tar.Want, a: Array<U32>, src: Tar.Src, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.pl_go(f, o, Tar.AcWin{w, a, src}, x, v), G):
  match f:
    case 0n:
      PKW(U64.is_zero(o), o, {==}, w, a, src, x, v, G, hf)
    case 1n+(+q):
      PL(q, o, Tar.win_go(Tar.src_win(src), w, a, q, o, x, v), G, WIN(src, w, a, q, o, x, v, G, LTP(2n+qd(pot(q, o)), G, hf)), x, v, LTP(2n+qd(pot(q, o)), G, hf))

def PLTR(+f: Nat, +o: U64.U64, w: Tar.Want, b: Rr.Gq, +path: U32, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.pl_go(f, o, Tar.AcRd{w, b, path}, x, v), G):
  match f:
    case 0n:
      PKR(U64.is_zero(o), o, {==}, w, b, path, x, v, G, hf)
    case 1n+(+q):
      PL(q, o, Tar.rd_step(q, o, w, b, path, x, v), G, RD(q, o, w, b, path, x, v, G, LTP(2n+qd(pot(q, o)), G, hf)), x, v, LTP(2n+qd(pot(q, o)), G, hf))

# The fs layer
# ------------

# the fs layer's move taken at the walk's fuel k: its request (SX), on
# with the walk (the data skipped) or with the pass, or the data written
def XOUT(r: Tar.Fx, k: Tar.Cx, +G: Nat, +hG: {Nat.is_lt(2n+qd(cpot(k)), G) == True{} : Bool}) -> GR(Tar.x_out(r, k), G):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      match k:
        case Tar.CxWalk{a, src, +f, +o, v, off, size, n}:
          (Tar.x_out(Tar.FxQ{q, xo, mc, x}, Tar.CxWalk{a, src, f, o, v, off, size, n}), ({==}, H0(f, o, G, hG)))
        case Tar.CxFin{rest, code, line, +f, +o}:
          (Tar.x_out(Tar.FxQ{q, xo, mc, x}, Tar.CxFin{rest, code, line, f, o}), ({==}, H0(f, o, G, hG)))
    case Tar.FxSkip{+x}:
      match k:
        case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
          PLT(f, o, Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, a, src, x, v, G, Arr.V.Lt.succ(qd(pot(f, o)), G, H0(f, o, G, hG)))
        case Tar.CxFin{+rest, +code, +line, +f, +o}:
          (Tar.x_out(Tar.FxSkip{x}, Tar.CxFin{rest, code, line, f, o}), ({==}, XFN(rest, x, line, f, o, G, H0(f, o, G, hG))))
    case Tar.FxData{x, fd, m}:
      match k:
        case Tar.CxWalk{a, src, f, o, v, off, size, n}:
          (Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxWalk{a, src, f, o, v, off, size, n}), ({==}, hG))
        case Tar.CxFin{rest, code, line, f, o}:
          (Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxFin{rest, code, line, f, o}), ({==}, {==}))

# 2 + 4 pot(K, o - 1) < G from 4 pot(0, o) <= G (a unit of o spent)
def YQ(+o: U64.U64, +hz: {U64.is_zero(o) == False{} : Bool}, +G: Nat, +hB: {Nat.is_lt(qd(pot(0n, o)), 1n+G) == True{} : Bool}) -> {Nat.is_lt(2n+qd(pot(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1))), G) == True{} : Bool}:
  +o2 = U64.sub_u32(o, 1)
  LTP(2n+qd(pot(Tar.xinner(o2), o2)), G, Nt.lt.le2(3n+qd(pot(Tar.xinner(o2), o2)), qd(pot(0n, o)), G, QLT(pot(Tar.xinner(o2), o2), pot(0n, o), YL(Tar.xinner(o2), KLT(o2, 21n, {==}), o, hz)), hB))

def XPKW(z: Bool, +o: U64.U64, +hz: {U64.is_zero(o) == z : Bool}, r: Tar.Fx, a: Array<U32>, src: Tar.Src, +v: Bool, +off: U32, +size: U64.U64, +n: U32, +G: Nat, +hB: {Nat.is_lt(qd(pot(0n, o)), 1n+G) == True{} : Bool}) -> GR(Tar.x_park(z, r, Tar.CxWalk{a, src, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), v, off, size, n}), G):
  match z:
    case True{}:
      (Tar.x_park(True{}, r, Tar.CxWalk{a, src, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), v, off, size, n}), ({==}, {==}))
    case False{}:
      XOUT(r, Tar.CxWalk{a, src, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), v, off, size, n}, G, YQ(o, hz, G, hB))

def XPKF(z: Bool, +o: U64.U64, +hz: {U64.is_zero(o) == z : Bool}, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +G: Nat, +hB: {Nat.is_lt(qd(pot(0n, o)), 1n+G) == True{} : Bool}) -> GR(Tar.x_park(z, r, Tar.CxFin{rest, code, line, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1)}), G):
  match z:
    case True{}:
      (Tar.x_park(True{}, r, Tar.CxFin{rest, code, line, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1)}), ({==}, {==}))
    case False{}:
      XOUT(r, Tar.CxFin{rest, code, line, Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1)}, G, YQ(o, hz, G, hB))

def XSPW(f: Nat, +o: U64.U64, r: Tar.Fx, a: Array<U32>, src: Tar.Src, +v: Bool, +off: U32, +size: U64.U64, +n: U32, +G: Nat, +hB: {Nat.is_lt(qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.x_spend_w(f, o, r, a, src, v, off, size, n), G):
  match f:
    case 0n:
      XPKW(U64.is_zero(o), o, {==}, r, a, src, v, off, size, n, G, hB)
    case 1n+(+p):
      XOUT(r, Tar.CxWalk{a, src, p, o, v, off, size, n}, G, LTP(2n+qd(pot(p, o)), G, hB))

def XSPF(f: Nat, +o: U64.U64, r: Tar.Fx, +rest: List<&2, Tar.Dm>, +code: U32, +line: String, +G: Nat, +hB: {Nat.is_lt(qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.x_spend_f(f, o, r, rest, code, line), G):
  match f:
    case 0n:
      XPKF(U64.is_zero(o), o, {==}, r, rest, code, line, G, hB)
    case 1n+(+p):
      XOUT(r, Tar.CxFin{rest, code, line, p, o}, G, LTP(2n+qd(pot(p, o)), G, hB))

# an fs answer: a unit spent, then the move
def XSP(r: Tar.Fx, k: Tar.Cx, +G: Nat, +hB: {Nat.is_lt(qd(cpot(k)), 1n+G) == True{} : Bool}) -> GR(Tar.x_spend(r, k), G):
  match k:
    case Tar.CxWalk{a, src, +f, +o, +v, +off, +size, +n}:
      XSPW(f, o, r, a, src, v, off, size, n, G, hB)
    case Tar.CxFin{+rest, +code, +line, +f, +o}:
      XSPF(f, o, r, rest, code, line, G, hB)

# a member's start answered: its first fs move
def XQ(r: Tar.Fx, k: Tar.Cx, +G: Nat, +h: {Nat.is_lt(qd(cpot(k)), G) == True{} : Bool}) -> GR(Tar.x_q(r, k), G):
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      (Tar.x_q(Tar.FxQ{q, xo, mc, x}, k), ({==}, h))
    case Tar.FxSkip{x}:
      (Tar.x_q(Tar.FxSkip{x}, k), ({==}, {==}))
    case Tar.FxData{x, fd, m}:
      (Tar.x_q(Tar.FxData{x, fd, m}, k), ({==}, {==}))

# a data write answered: on with the walk, or stopped
def XW(ok: Bool, +err: U32, w: Tar.Want, a: Array<U32>, src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +h: {Nat.is_lt(2n+qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.x_wrote(ok, err, w, a, src, f, o, x, v), G):
  match ok:
    case True{}:
      PLT(f, o, w, a, src, x, v, G, Arr.V.Lt.succ(qd(pot(f, o)), G, LTP(qd(pot(f, o)), G, h)))
    case False{}:
      XSTOP(w, x, "tar: write error (errno " ++ Ustar.dec(err, "") ++ ")", f, o, G, h)

# The input
# ---------

def INM(r: Array<U32> & U32, w: Tar.Want, +base: U64.U64, +keep: U32, +want: U32, +path: String, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.in_more(r, w, base, keep, want, path, f, o, x, v), G):
  match r:
    case (a, +got):
      PLT(f, o, w, a, Tar.CIn{(keep + got : U32), base, U32.is_lt(got, want), path}, x, v, G, hf)

def FDI(r: Array<U32> & U32, w: Tar.Want, s: Rr.Gs, +off: U64.U64, +start: U32, +k: U32, +path: String, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(f, o)), 1n+G) == True{} : Bool}) -> GR(Tar.fed_in(r, w, s, off, start, k, path, f, o, x, v), G):
  match r:
    case (a, +got):
      PLTR(f, o, w, Tar.gz_fed(a, start, got, Tar.gs_sized(U32.is_lt(got, k), s, U64.add_u32(off, got))), Tar.in_fd(), x, v, G, hf)

def ING(z: Bool, +short: Bool, a: Array<U32>, +got: U32, +o: U64.U64, +x: Tar.Xs, +v: Bool, +G: Nat, +hf: {Nat.is_lt(qd(pot(Tar.xinner(o), o)), 1n+G) == True{} : Bool}) -> GR(Tar.in_go(z, short, a, got, o, x, v), G):
  match z:
    case True{}:
      %Equal.sym(Tar.Go, Tar.in_go(True{}, short, a, got, o, x, v), Tar.pl_go(Tar.xinner(o), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(a, got, Bool.pick(U64.U64, short, U64.from_u32(got), o), 1048576), Tar.in_fd()}, x, v), AK.IGK(short, a, got, o, x, v)) : GR(_, G)
      PLTR(Tar.xinner(o), o, Tar.WHead{0}, Tar.gz_start(a, got, Bool.pick(U64.U64, short, U64.from_u32(got), o), 1048576), Tar.in_fd(), x, v, G, hf)
    case False{}:
      PLT(Tar.xinner(o), o, Tar.WHead{0}, a, Tar.CIn{got, U64.zero(), short, "/dev/stdin"}, x, v, G, hf)

def INP(r: Array<U32> & Bool, +got: U32, +gz: Bool, +x: Tar.Xs, +v: Bool, +G: Nat, +hY: {Nat.is_lt(qd(yq(gz)), 1n+G) == True{} : Bool}) -> GR(Tar.in_peek(r, got, gz, x, v), G):
  match r:
    case (a, +magic):
      ING(gz || magic, U32.is_lt(got, Tar.wcap()), a, got, Tar.u64_max(), x, v, G, Nt.le.trans(qd(pot(Tar.xinner(Tar.u64_max()), Tar.u64_max())), qd(yq(gz)), G, VQG(Tar.u64_max(), gz), hY))

def INF(r: Array<U32> & U32, +gz: Bool, +x: Tar.Xs, +v: Bool, +G: Nat, +hY: {Nat.is_lt(qd(yq(gz)), 1n+G) == True{} : Bool}) -> GR(Tar.in_first(r, gz, x, v), G):
  match r:
    case (a, +got):
      INP(Gzip.is_gzip(a), got, gz, x, v, G, hY)

def XGZ(z: Bool, a: Array<U32>, +x: Tar.Xs, +v: Bool, +path: U32, +size: U64.U64, +k: U32, +gz: Bool, +G: Nat, +hY: {Nat.is_lt(qd(yq(gz)), 1n+G) == True{} : Bool}) -> GR(Tar.x_gz(z, a, x, v, path, size, k), G):
  match z:
    case True{}:
      %Equal.sym(Tar.Go, Tar.x_gz(True{}, a, x, v, path, size, k), Tar.pl_go(Tar.xinner(size), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(a, k, size, 1048576), path}, x, v), AK.XGK(a, x, v, path, size, k)) : GR(_, G)
      PLTR(Tar.xinner(size), Tar.u64_max(), Tar.WHead{0}, Tar.gz_start(a, k, size, 1048576), path, x, v, G, Nt.le.trans(qd(pot(Tar.xinner(size), Tar.u64_max())), qd(yq(gz)), G, VQG2(size, Tar.u64_max(), gz), hY))
    case False{}:
      PLT(Tar.xinner(size), Tar.u64_max(), Tar.WHead{0}, a, Tar.CFile{k, U64.zero(), size, path}, x, v, G, Nt.le.trans(qd(pot(Tar.xinner(size), Tar.u64_max())), qd(yq(gz)), G, VQG2(size, Tar.u64_max(), gz), hY))

def XFR(r: Array<U32> & Bool, +gz: Bool, +x: Tar.Xs, +v: Bool, +path: U32, +size: U64.U64, +k: U32, +G: Nat, +hY: {Nat.is_lt(qd(yq(gz)), 1n+G) == True{} : Bool}) -> GR(Tar.x_first(r, gz, x, v, path, size, k), G):
  match r:
    case (a, +magic):
      XGZ(gz || magic, a, x, v, path, size, k, gz, G, hY)

def XDSH(dash: Bool, +gz: Bool, +x: Tar.Xs, +v: Bool, +file: String, +G: Nat, +h: {Nat.is_lt(2n+qd(yq(gz)), G) == True{} : Bool}) -> {gok(Tar.x_dash(dash, gz, x, v, file), G) == True{} : Bool}:
  match dash:
    case True{}:
      LTP(qd(yq(gz)), G, LTP(1n+qd(yq(gz)), G, h))
    case False{}:
      h

# the archive opened: its fstat; else death
def XOPD(ok: Bool, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +G: Nat, +h: {Nat.is_lt(1n+qd(yq(gz)), G) == True{} : Bool}) -> {gok(Tar.x_opened(ok, gz, x, v, fd), G) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

# the size known: the first read; else death
def XSZD(ok: Bool, +gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, st: Tar.Stt, +G: Nat, +h: {Nat.is_lt(qd(yq(gz)), G) == True{} : Bool}) -> {gok(Tar.x_sized(ok, gz, x, v, fd, st), G) == True{} : Bool}:
  match ok:
    case True{}:
      match st:
        case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          h
    case False{}:
      {==}

# a read of the archive file: all of it, or death
def RDF(ok: Bool, -g: Tar.Go, +G: Nat, r: GR(g, G)) -> GR(Tar.rd_full(ok, g), G):
  match ok:
    case True{}:
      r
    case False{}:
      (Tar.die("tar: error reading the archive"), ({==}, {==}))

def XCHK(ok: Bool, +fd: U32, +gz: Bool, +v: Bool, +file: String, +G: Nat, +h: {Nat.is_lt(4n+qd(yq(gz)), G) == True{} : Bool}) -> {gok(Tar.x_chk(ok, fd, gz, v, file), G) == True{} : Bool}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}
