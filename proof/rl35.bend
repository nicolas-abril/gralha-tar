# bridge-real, layer 35: the data phase's arithmetic and fuel, for the
# window loop over rl34. With L = to_nat(left), R = to_nat(room), K =
# clamp(left, room):
#   TK_ALL:  L <= R: to_nat(K) == L and left - K is zero (the write takes
#            all that is left: next look is DT_DONE);
#   TK_PART: R < L: to_nat(K) == R and left - K is not zero (the write
#            fills the room: next look sees room 0 and refills);
#   RM0:     the room at t + (n - t) for t < n is 0, and a clamp to room
#            0 is 0 (TK0), so the look after a filling write is DT_REFILL.
#   READY:   any look of the walk (kz(f, o) false: not the step limit) is
#            reached at fuel 1 + f2 after c in {0, 1} steps (a park:
#            rl34 PARK + XNZ/FS), keeping lw: lw(f, o) <= 1 + lw(1 + f2, o2)
#            (rl29's measure; a park raises it).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl34.bend as RL34
import ./rx15.bend as R15
import ./tm2.bend as T2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# Nat facts
# ---------

def MLE(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      Nt.lt0.no({Nat.min(1n+x, 0n) == 1n+x : Nat}, x, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.min(x, y), x, MLE(x, y, h))

def MGE(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.min(a, b) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.tf({Nat.min(0n, 1n+y) == 1n+y : Nat}, h)
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(x, y), y, MGE(x, y, h))

def SS(a: Nat) -> {Nat.sub(a, a) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      SS(x)

def SNZ(r: Nat, l: Nat, h: {Nat.is_lt(r, l) == True{} : Bool}) -> {Nat.is_eq(Nat.sub(l, r), 0n) == False{} : Bool}:
  match r l:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(Nat.sub(0n, 0n), 0n) == False{} : Bool}, h)
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(Nat.sub(0n, 1n+x), 0n) == False{} : Bool}, h)
    case 1n+x 1n+y:
      SNZ(x, y, h)

# clamp is the smaller (u64 Laws.clamp, typed)
def CLAMP(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# is_zero by the value
def ZV(x: U64.U64, +b: Bool, +h: {Nat.is_eq(U64.to_nat(x), 0n) == b : Bool}) -> {U64.is_zero(x) == b : Bool}:
  match x:
    case U64.U64{+hi, +lo}:
      Equal.trans(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), b, R15.ISZ(hi, lo), h)

# Takes
# -----

def TK_ALL(+left: U64.U64, +room: U32, +h: {Nat.is_lt(U64.to_nat(left), 1n+U32.to_nat(room)) == True{} : Bool})
    -> Sigma<&1, &1, {U32.to_nat(U64.clamp(left, room)) == U64.to_nat(left) : Nat}, e => {U64.is_zero(U64.sub_u32(left, U64.clamp(left, room))) == True{} : Bool}>:
  +L = U64.to_nat(left)
  +K = U64.clamp(left, room)
  +ek = Equal.trans(Nat, U32.to_nat(K), Nat.min(L, U32.to_nat(room)), L, CLAMP(left, room), MLE(L, U32.to_nat(room), h))
  +hl = Equal.trans(Bool, Nat.is_lt(L, U32.to_nat(K)), Nat.is_lt(L, L), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), U32.to_nat(K), L, ek), Pk.lt.irrefl(L))
  +es = Equal.trans(Nat, U64.to_nat(U64.sub_u32(left, K)), Nat.sub(L, U32.to_nat(K)), 0n, UP.SUBU32LE(left, K, hl),
    Equal.trans(Nat, Nat.sub(L, U32.to_nat(K)), Nat.sub(L, L), 0n, Equal.cong(Nat, Nat, z => Nat.sub(L, z), U32.to_nat(K), L, ek), SS(L)))
  +ez = ZV(U64.sub_u32(left, K), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U64.to_nat(U64.sub_u32(left, K)), 0n, es))
  (ek, ez)

def TK_PART(+left: U64.U64, +room: U32, +h: {Nat.is_lt(U32.to_nat(room), U64.to_nat(left)) == True{} : Bool}, +h2: {Nat.is_lt(U64.to_nat(left), U32.to_nat(room)) == False{} : Bool})
    -> Sigma<&1, &1, {U32.to_nat(U64.clamp(left, room)) == U32.to_nat(room) : Nat}, e => {U64.is_zero(U64.sub_u32(left, U64.clamp(left, room))) == False{} : Bool}>:
  +L = U64.to_nat(left)
  +R = U32.to_nat(room)
  +K = U64.clamp(left, room)
  +ek = Equal.trans(Nat, U32.to_nat(K), Nat.min(L, R), R, CLAMP(left, room), MGE(L, R, h2))
  +hl = Equal.trans(Bool, Nat.is_lt(L, U32.to_nat(K)), Nat.is_lt(L, R), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), U32.to_nat(K), R, ek), h2)
  +es = Equal.trans(Nat, U64.to_nat(U64.sub_u32(left, K)), Nat.sub(L, U32.to_nat(K)), Nat.sub(L, R), UP.SUBU32LE(left, K, hl), Equal.cong(Nat, Nat, z => Nat.sub(L, z), U32.to_nat(K), R, ek))
  +ez = ZV(U64.sub_u32(left, K), False{}, Equal.trans(Bool, Nat.is_eq(U64.to_nat(U64.sub_u32(left, K)), 0n), Nat.is_eq(Nat.sub(L, R), 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), U64.to_nat(U64.sub_u32(left, K)), Nat.sub(L, R), es), SNZ(R, L, h)))
  (ek, ez)

def MZ(a: Nat) -> {Nat.min(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+x:
      {==}

def TK0b(+k: U32, +h: {U32.to_nat(k) == 0n : Nat}) -> {U32.is_eq(k, 0) == True{} : Bool}:
  +e1 = Equal.sym(Cmp, Nat.cmp(U32.to_nat(k), U32.to_nat(0)), U32.cmp(k, 0), Arr.BP.U.cmp(k, 0))
  +e2 = Equal.cong(Nat, Cmp, z => Nat.cmp(z, U32.to_nat(0)), U32.to_nat(k), 0n, h)
  +e3 = Equal.cong(Nat, Cmp, z => Nat.cmp(0n, z), U32.to_nat(0), 0n, Arr.BP.U.zero())
  +e = Equal.trans(Cmp, U32.cmp(k, 0), Nat.cmp(U32.to_nat(k), U32.to_nat(0)), Nat.cmp(0n, 0n), e1, Equal.trans(Cmp, Nat.cmp(U32.to_nat(k), U32.to_nat(0)), Nat.cmp(0n, U32.to_nat(0)), Nat.cmp(0n, 0n), e2, e3))
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(k, 0), Nat.cmp(0n, 0n), e)

# a clamp to no room is 0
def TK0(x: U64.U64) -> {U32.is_eq(U64.clamp(x, 0), 0) == True{} : Bool}:
  match x:
    case U64.U64{+hi, +lo}:
      TK0b(U64.clamp(U64.U64{hi, lo}, 0), Equal.trans(Nat, U32.to_nat(U64.clamp(U64.U64{hi, lo}, 0)), Nat.min(U64.to_nat(U64.U64{hi, lo}), U32.to_nat(0)), 0n, CLAMP(U64.U64{hi, lo}, 0),
        Equal.trans(Nat, Nat.min(U64.to_nat(U64.U64{hi, lo}), U32.to_nat(0)), Nat.min(U64.to_nat(U64.U64{hi, lo}), 0n), 0n, Equal.cong(Nat, Nat, z => Nat.min(U64.to_nat(U64.U64{hi, lo}), z), U32.to_nat(0), 0n, Arr.BP.U.zero()), MZ(U64.to_nat(U64.U64{hi, lo})))))

# Ready to look
# -------------

def RDY(+f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, c => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
    Sigma<&1, &1, {Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
      e => {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}>>>>

def READY(f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {RL28.kz(f, o) == False{} : Bool}) -> RDY(f, o, W, a, src, x, v, ps, inp, out, th, tr, ms, log):
  match f:
    case 1n+(+q):
      (0n, (q, (o, ({==}, Nt.lt.succ(RL29.lw(1n+q, o), 1n+RL29.lw(1n+q, o), Nt.lt.self2(RL29.lw(1n+q, o)))))))
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      +X = Tar.xinner(o2)
      +O2 = U64.to_nat(o2)
      +eq = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})),
        Tar.m_turn(Tar.pl_go(X, o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
        Tar.m_turn(Tar.pl_go(1n+RL34.pf(X), o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
        RL34.PARK(o, W, a, src, x, v, ps, inp, out, th, tr, ms, log, hz),
        Equal.cong(Nat, Tar.Mt, k => Tar.m_turn(Tar.pl_go(k, o2, Tar.AcWin{W, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), X, 1n+RL34.pf(X), RL34.FS(X, RL34.XNZ(o2))))
      +bd = Equal.trans(Bool, Nat.is_lt(U64.to_nat(o), 3n+Nat.add(RL34.pf(X), O2)), Nat.is_lt(1n+O2, 3n+Nat.add(RL34.pf(X), O2)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 3n+Nat.add(RL34.pf(X), O2)), U64.to_nat(o), 1n+O2, T2.YE(o, hz)),
        Nt.lt.succ(O2, 1n+Nat.add(RL34.pf(X), O2), Nt.le.addl(RL34.pf(X), O2)))
      (1n, (RL34.pf(X), (o2, (eq, bd))))
