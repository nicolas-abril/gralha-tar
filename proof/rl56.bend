# bridge-real, layer 56: the end of a member's step on the standard input
# (tar x, OqM), from the fs layer's x_out (rl55 XEQ's right side) to the
# look at the next head, with rl53 INV there.
#   SZ: a size the walk calls zero is 0; EA (ls17's): t + pad does not wrap.
#   OFFA (rl52's, copied: rl52 is heavy): t + HL does not wrap below n.
#   SKW (ls10's, copied): a size-0 skip is the look at the next head.
#   SKIP(.., w: rl45 WJ at off + 512 for zeros(pad) ++ R, base and off
#     multiples of 4, n >= off + 512, na, RX(x2, ps, X), xq(x2), size
#     zero, 0 < lw(f, o)): from m_turn(x_out(FxSkip{x2}, CxWalk{toArr T,
#     CIn{n, base, eof, stdin}, f, o, False, off, size, n0}), Mw{OqM, ps,
#     ..}) C steps (READYq, then SKW) reach rl53's look at Lx{f3, o3, T,
#     (off + 512) + pad, n, base, eof, x2, ps, tr, ms, log} with INV for R
#     at X; lw(f, o) < 3 + lw(f3, o3).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl4.bend as RL4
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl53.bend as RL53
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/head.bend as UH
import ../../bend2-libs/ustar/proof/hx.bend as HX
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# Words and lists
# ---------------

# a zero size: to_nat(size) == 0
def SZ(+size: U64.U64, +hz: {U64.is_zero(size) == True{} : Bool}) -> {U64.to_nat(size) == 0n : Nat}:
  match size:
    case U64.U64{+h, +l}:
      +eh = Nt.ueq(h, 0, Arr.BP.and.l(U32.is_zero(h), U32.is_zero(l), hz))
      +el = Nt.ueq(l, 0, Arr.BP.and.r(U32.is_zero(h), U32.is_zero(l), hz))
      Equal.trans(Nat, Nat.add(U64.up(32n, U32.to_nat(h)), U32.to_nat(l)), Nat.add(U64.up(32n, U32.to_nat(0)), U32.to_nat(l)), 0n,
        Equal.cong(U32, Nat, z => Nat.add(U64.up(32n, U32.to_nat(z)), U32.to_nat(l)), h, 0, eh),
        Equal.cong(U32, Nat, z => Nat.add(U64.up(32n, U32.to_nat(0)), U32.to_nat(z)), l, 0, el))

# no wrap: t + pad, t inside a window (t <= n <= wcap), pad < 512 (ls17 EA's)
def EA(+t: U32, +n: U32, +pad: U32, +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(pad), 512n) == True{} : Bool})
    -> {U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}:
  +B = Lk.Bd(18n)
  +hnB = Nt.le.lt(U32.to_nat(n), U32.to_nat(Tar.wcap()), B, hN, RL43.WB18())
  +htB = Nt.le.lt(U32.to_nat(t), U32.to_nat(n), B, Nt.nlt.le(U32.to_nat(t), U32.to_nat(n), htn), hnB)
  +h512 = Nt.lt.le1(512n, B, RL43.BDG(512, 18n, {==}, {==}))
  +hpB = Nt.lt.le(512n, U32.to_nat(pad), B, hp, h512)
  +h4 = Nt.lt.add2(U32.to_nat(t), B, U32.to_nat(pad), B, htB, Nt.lt.le1(U32.to_nat(pad), B, hpB))
  +h5 = Nt.lt.sub(Nat.add(B, B), Nat.double(B), Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Nat.double(B), Nat.add(B, B), Nt.dbl.add(B)), Lk.Bd.lt(19n, {==}))
  Arr.BP.U.add(t, pad, Nt.lt.le(Nat.add(B, B), Nat.add(U32.to_nat(t), U32.to_nat(pad)), Arr.C4.Nat.up(32n, 1n), h4, Nt.lt.le1(Nat.add(B, B), Arr.C4.Nat.up(32n, 1n), h5)))

def X32(+t: U32, +n: U32, +HL: U32, +hf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(HL))) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(HL)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +hXN = Nt.nlt.le(Nat.add(U32.to_nat(t), U32.to_nat(HL)), U32.to_nat(n), hf)
  +hXW = Nt.le.trans(Nat.add(U32.to_nat(t), U32.to_nat(HL)), U32.to_nat(n), U32.to_nat(Tar.wcap()), hXN, hN)
  Nt.le.lt(Nat.add(U32.to_nat(t), U32.to_nat(HL)), U32.to_nat(Tar.wcap()), Arr.C4.Nat.up(32n, 1n), hXW, Nt.u.val(Tar.wcap()))

def OFFA(+t: U32, +n: U32, +HL: U32, +hf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), U32.to_nat(HL))) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}) -> {U32.to_nat((t + HL : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(HL)) : Nat}:
  Arr.BP.U.add(t, HL, X32(t, n, HL, hf, hN))

# SJ for the stream after the pad
def SJR(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +R: List<&2, U32>, +P: Nat,
    +eD: {List.drop(&2, U32, BL.app(BL.zeros(P), R), P) == R : List<&2, U32>}, j: RL48.SJ(T, t, n, base, eof, inp, List.drop(&2, U32, BL.app(BL.zeros(P), R), P))) -> RL48.SJ(T, t, n, base, eof, inp, R):
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+hN, j3):
              match j3:
                case (+hB, j4):
                  match j4:
                    case (hq, he):
                      match hq:
                        case (+q, +eq):
                          RL48.MKSJ(T, t, n, base, eof, inp, R, hp,
                            Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(inp, base, n)), U32.to_nat(t)), List.drop(&2, U32, BL.app(BL.zeros(P), R), P), R, hJ, eD),
                            hN, hB, q, eq, he)

def DZ(X: List<&2, U32>) -> {List.drop(&2, U32, X, 0n) == X : List<&2, U32>}:
  match X:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def DPZ(p: Nat, +X: List<&2, U32>) -> {List.drop(&2, U32, BL.app(BL.zeros(p), X), p) == X : List<&2, U32>}:
  match p:
    case 0n:
      DZ(X)
    case 1n+q:
      DPZ(q, X)

# The skip of a size-0 member
# ---------------------------

def SKW(+f2: Nat, +o2: U64.U64, +size: U64.U64, +s0: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, -mw: Tar.Mw,
    +hz: {U64.is_zero(size) == True{} : Bool})
    -> {Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), mw)
        == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), mw) : Tar.Mt}:
  %Equal.sym(Bool, U64.is_zero(size), True{}, hz) : {Tar.m_turn(Tar.pl_go(f2, o2, Tar.sk_go(_, U32.is_eq(U64.clamp(size, Tar.room_at(s0, n)), 0), eof, size, U64.clamp(size, Tar.room_at(s0, n)), s0, Ustar.padding(size), Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}, f2, o2, x, False{}), x, False{}), mw) == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), mw) : Tar.Mt}
  {==}

# the look after the member
def nx(+f3: Nat, +o3: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +ps: M.Ps, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> RL53.Lx:
  RL53.Lx{f3, o3, T, t, n, base, eof, x, ps, tr, ms, log}

def SKR(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +x2: Tar.Xs, +off: U32, +size: U64.U64, +n0: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +R: List<&2, U32>, +X: M.Xs) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.x_out(Tar.FxSkip{x2}, Tar.CxWalk{Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, f, o, False{}, off, size, n0}), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
    == RL53.look(nx(f3, o3, T, (((off + 512 : U32)) + Ustar.padding(size) : U32), n, base, eof, x2, ps, tr, ms, log), inp, out, th) : Tar.Mt}, e =>
  Sigma<&1, &1, RL53.INV(nx(f3, o3, T, (((off + 512 : U32)) + Ustar.padding(size) : U32), n, base, eof, x2, ps, tr, ms, log), inp, R, X), i =>
  {Nat.is_lt(RL29.lw(f, o), 3n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>

def SKIP.r(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +x2: Tar.Xs, +off: U32, +size: U64.U64, +n0: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +R: List<&2, U32>, +X: M.Xs, i: @+f3: Nat -> @+o3: U64.U64 -> RL53.INV(nx(f3, o3, T, (((off + 512 : U32)) + Ustar.padding(size) : U32), n, base, eof, x2, ps, tr, ms, log), inp, R, X),
    +hz: {U64.is_zero(size) == True{} : Bool},
    r: RL48.RDYq(f, o, Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x2, False{}, Tar.OqM{}, ps, inp, out, th, tr, ms, log))
    -> SKR(f, o, T, n, base, eof, x2, off, size, n0, ps, inp, out, th, tr, ms, log, R, X):
  match r:
    case (+c, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +b):
                  +s0 = (off + 512 : U32)
                  -MW = {Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log} : Tar.Mw}
                  +e2 = Equal.trans(Tar.Mt, Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x2, False{}), MW)),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x2, False{}), MW),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x2, False{}), MW),
                    e, SKW(f2, o2, size, s0, T, n, base, eof, "/dev/stdin", x2, MW, hz))
                  (c, (f2, (o2, (e2, (i(f2, o2), b)))))

def SKIP(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +x2: Tar.Xs, +off: U32, +size: U64.U64, +n0: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +R: List<&2, U32>, +X: M.Xs,
    w: RL45.WJ(T, (off + 512 : U32), n, base, eof, inp, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R)),
    +qb: Nat, +eqb: {U64.to_nat(base) == RL41.dd(qb) : Nat},
    +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},
    +ho: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool},
    +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool},
    rx: RL4.RX(x2, ps, X), +hx: {RL53.xq(x2) == True{} : Bool},
    +hz: {U64.is_zero(size) == True{} : Bool},
    +h1: {Nat.is_lt(1n, 1n+RL29.lw(f, o)) == True{} : Bool})
    -> SKR(f, o, T, n, base, eof, x2, off, size, n0, ps, inp, out, th, tr, ms, log, R, X):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      +s0 = (off + 512 : U32)
                      +P = Ustar.padding(size)
                      +PN = U32.to_nat(P)
                      +S0N = U32.to_nat(s0)
                      +Z = BL.app(BL.zeros(PN), R)
                      +SN = U64.to_nat(size)
                      +nN = U32.to_nat(n)
                      +hPL = HX.PDL(U64.low(size))
                      +ea = EA(s0, n, P, htn, hN, hPL)
                      j1 = RL48.SJ_WJ(T, s0, n, base, eof, inp, Z, qb, eqb, RL45.MKWJ(T, s0, n, base, eof, inp, Z, hp, hJ, htn, hN, hB, he))
                      j3 = SJR(T, (s0 + P : U32), n, base, eof, inp, R, PN, DPZ(PN, R), RL48.SJ_PAD(T, s0, n, base, eof, inp, Z, P, ea, j1))
                      +hA = Nt.lt.add2(PN, 512n, S0N, nN, hPL, Nt.nlt.le(S0N, nN, htn))
                      +ec = Equal.trans(Nat, U32.to_nat((s0 + P : U32)), Nat.add(S0N, PN), Nat.add(PN, S0N), ea, Arr.C4.Nat.add_comm(S0N, PN))
                      +ht = Nt.lt.sub(U32.to_nat((s0 + P : U32)), Nat.add(PN, S0N), Nat.add(512n, nN), ec, hA)
                      +eo = OFFA(off, n, 512, ho, hN)
                      +es0 = Equal.trans(Nat, S0N, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), eo,
                        Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
                          Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                          Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                      +ez = SZ(size, hz)
                      +QP = Pk.q4(PN)
                      +eA = Equal.cong(Nat, Nat, z => RL41.dd(Pk.q4(Nat.add(z, PN))), SN, 0n, ez)
                      +eB = Equal.cong(Nat, Nat, z => Nat.add(z, PN), SN, 0n, ez)
                      +eP4 = Equal.trans(Nat, RL41.dd(QP), RL41.dd(Pk.q4(Nat.add(SN, PN))), PN, Equal.sym(Nat, RL41.dd(Pk.q4(Nat.add(SN, PN))), RL41.dd(QP), eA),
                        Equal.trans(Nat, RL41.dd(Pk.q4(Nat.add(SN, PN))), Nat.add(SN, PN), PN, UH.PADW(size), eB))
                      +eqt = Equal.trans(Nat, U32.to_nat((s0 + P : U32)), Nat.add(S0N, PN), RL41.dd(Nat.add(Nat.add(qo, 128n), QP)), ea,
                        Equal.trans(Nat, Nat.add(S0N, PN), Nat.add(RL41.dd(Nat.add(qo, 128n)), RL41.dd(QP)), RL41.dd(Nat.add(Nat.add(qo, 128n), QP)),
                          Equal.trans(Nat, Nat.add(S0N, PN), Nat.add(RL41.dd(Nat.add(qo, 128n)), PN), Nat.add(RL41.dd(Nat.add(qo, 128n)), RL41.dd(QP)),
                            Equal.cong(Nat, Nat, y => Nat.add(y, PN), S0N, RL41.dd(Nat.add(qo, 128n)), es0),
                            Equal.cong(Nat, Nat, y => Nat.add(RL41.dd(Nat.add(qo, 128n)), y), PN, RL41.dd(QP), Equal.sym(Nat, RL41.dd(QP), PN, eP4))),
                          Equal.sym(Nat, RL41.dd(Nat.add(Nat.add(qo, 128n), QP)), Nat.add(RL41.dd(Nat.add(qo, 128n)), RL41.dd(QP)), Nt.DDA(Nat.add(qo, 128n), QP))))
                      SKIP.r(f, o, T, n, base, eof, x2, off, size, n0, ps, inp, out, th, tr, ms, log, R, X,
                        f3 => o3 => (j3, (ht, ((Nat.add(Nat.add(qo, 128n), QP), eqt), (na, (rx, hx))))), hz,
                        RL48.READYq(f, o, Tar.WSkip{size, s0, P}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x2, False{}, Tar.OqM{}, ps, inp, out, th, tr, ms, log, RL29.KZF(f, o, 0n, h1)))
