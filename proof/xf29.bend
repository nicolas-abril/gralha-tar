# bridge-xfile, layer 29: the end of a size-0 member's step over the
# archive FILE (tar x, OqM, any v): rl56 SKIP's twin over CFile{n, base,
# fsize B, ip}, landing in xf24's lookF with INVF there.
#   SKWF: a size-0 skip is the look at the next head (sk_go's done case;
#     the file's eof flag is XF4.eof(sz, base, n) by src_win).
#   LZL: |zeros(p) ++ R| >= p (SJF_PAD's premise).
#   SKIPF(.., j: xf12 SJF at off + 512 for zeros(pad) ++ R, off a multiple
#     of 4, n >= off + 512, RX(x2, ps, X), xq(x2), xf8 FX(ps, utf8 ip, iF,
#     B), fsize B == |B|, size zero, 0 < lw(f, o)): from m_turn(x_out(
#     FxSkip{x2}, CxWalk{toArr T, CFile{n, base, fsize B, ip}, f, o, v,
#     off, size, n0}), Mw{OqM, ps, ..}) C steps (READYq, then SKWF) reach
#     lookF at Lx{f3, o3, T, (off + 512) + pad, n, base, XF4.eof(..), x2,
#     ps, tr, ms, log} with INVF for R at X; lw(f, o) < 3 + lw(f3, o3).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl4.bend as RL4
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl48.bend as RL48
import ./rl53.bend as RL53
import ./rl56.bend as RL56
import ./xf4.bend as XF4
import ./xf8.bend as XF8
import ./xf12.bend as XF12
import ./xf24.bend as XF24
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/head.bend as UH
import ../../bend2-libs/ustar/proof/hx.bend as HX
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def LT0(x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

def LZL(p: Nat, +R: List<&2, U32>) -> {Nat.is_lt(List.length(&2, U32, BL.app(BL.zeros(p), R)), p) == False{} : Bool}:
  match p:
    case 0n:
      LT0(List.length(&2, U32, R))
    case 1n+q:
      LZL(q, R)

def SKWF(+f2: Nat, +o2: U64.U64, +size: U64.U64, +s0: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw,
    +hz: {U64.is_zero(size) == True{} : Bool})
    -> {Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), mw)
        == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), mw) : Tar.Mt}:
  %Equal.sym(Bool, U64.is_zero(size), True{}, hz) : {Tar.m_turn(Tar.pl_go(f2, o2, Tar.sk_go(_, U32.is_eq(U64.clamp(size, Tar.room_at(s0, n)), 0), U64.le(U64.sub(sz, base), U64.from_u32(n)), size, U64.clamp(size, Tar.room_at(s0, n)), s0, Ustar.padding(size), Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}, f2, o2, x, v), x, v), mw) == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), mw) : Tar.Mt}
  {==}

# the look after the member (q's eof field: the file's flag)
def nxf(+f3: Nat, +o3: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +B: List<&2, U32>, +x: Tar.Xs, +ps: M.Ps, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> RL53.Lx:
  RL53.Lx{f3, o3, T, t, n, base, XF4.eof(Tar.fsize(B), base, n), x, ps, tr, ms, log}

def SKRF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +v: Bool, +ip: String, +B: List<&2, U32>, +iF: Nat, +x2: Tar.Xs, +off: U32, +size: U64.U64, +n0: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +R: List<&2, U32>, +X: M.Xs) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.x_out(Tar.FxSkip{x2}, Tar.CxWalk{Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}, f, o, v, off, size, n0}), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
    == XF24.lookF(nxf(f3, o3, T, (((off + 512 : U32)) + Ustar.padding(size) : U32), n, base, B, x2, ps, tr, ms, log), v, ip, B, iF, inp, out, th) : Tar.Mt}, e =>
  Sigma<&1, &1, XF24.INVF(nxf(f3, o3, T, (((off + 512 : U32)) + Ustar.padding(size) : U32), n, base, B, x2, ps, tr, ms, log), v, ip, B, iF, inp, R, X), i =>
  {Nat.is_lt(RL29.lw(f, o), 3n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>

def SKIPF.r(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +v: Bool, +ip: String, +B: List<&2, U32>, +iF: Nat, +x2: Tar.Xs, +off: U32, +size: U64.U64, +n0: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +R: List<&2, U32>, +X: M.Xs, i: @+f3: Nat -> @+o3: U64.U64 -> XF24.INVF(nxf(f3, o3, T, (((off + 512 : U32)) + Ustar.padding(size) : U32), n, base, B, x2, ps, tr, ms, log), v, ip, B, iF, inp, R, X),
    +hz: {U64.is_zero(size) == True{} : Bool},
    r: RL48.RDYq(f, o, Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}, x2, v, Tar.OqM{}, ps, inp, out, th, tr, ms, log))
    -> SKRF(f, o, T, n, base, v, ip, B, iF, x2, off, size, n0, ps, inp, out, th, tr, ms, log, R, X):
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
                  +e2 = Equal.trans(Tar.Mt, Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, x2, v), MW)),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, x2, v), MW),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, x2, v), MW),
                    e, SKWF(f2, o2, size, s0, T, n, base, Tar.fsize(B), ip, x2, v, MW, hz))
                  (c, (f2, (o2, (e2, (i(f2, o2), b)))))

def SKIPF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +v: Bool, +ip: String, +B: List<&2, U32>, +iF: Nat, +x2: Tar.Xs, +off: U32, +size: U64.U64, +n0: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +R: List<&2, U32>, +X: M.Xs,
    j: XF12.SJF(T, (off + 512 : U32), n, base, Tar.fsize(B), B, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R)),
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},
    +ho: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    rx: RL4.RX(x2, ps, X), +hx: {RL53.xq(x2) == True{} : Bool}, fx: XF8.FX(ps, Hs.utf8(ip), iF, B),
    +hz: {U64.is_zero(size) == True{} : Bool},
    +h1: {Nat.is_lt(1n, 1n+RL29.lw(f, o)) == True{} : Bool})
    -> SKRF(f, o, T, n, base, v, ip, B, iF, x2, off, size, n0, ps, inp, out, th, tr, ms, log, R, X):
  +s0 = (off + 512 : U32)
  +P = Ustar.padding(size)
  +PN = U32.to_nat(P)
  +S0N = U32.to_nat(s0)
  +Z = BL.app(BL.zeros(PN), R)
  +SN = U64.to_nat(size)
  +nN = U32.to_nat(n)
  +hPL = HX.PDL(U64.low(size))
  +eo = RL56.OFFA(off, n, 512, ho, hN)
  +htn = RL42.RWR(nN, Nat.add(U32.to_nat(off), 512n), S0N, False{}, Equal.sym(Nat, S0N, Nat.add(U32.to_nat(off), 512n), eo), ho)
  +ea = RL56.EA(s0, n, P, htn, hN, hPL)
  j3 = XF12.SJF_PAD(T, s0, n, base, Tar.fsize(B), B, Z, P, ea, hS, LZL(PN, R), j)
  +eR = RL56.DPZ(PN, R)
  j4 : XF12.SJF(T, (s0 + P : U32), n, base, Tar.fsize(B), B, R) =
    %eR : XF12.SJF(T, (s0 + P : U32), n, base, Tar.fsize(B), B, _)
    j3
  +hA = Nt.lt.add2(PN, 512n, S0N, nN, hPL, Nt.nlt.le(S0N, nN, htn))
  +ec = Equal.trans(Nat, U32.to_nat((s0 + P : U32)), Nat.add(S0N, PN), Nat.add(PN, S0N), ea, Arr.C4.Nat.add_comm(S0N, PN))
  +ht = Nt.lt.sub(U32.to_nat((s0 + P : U32)), Nat.add(PN, S0N), Nat.add(512n, nN), ec, hA)
  +es0 = Equal.trans(Nat, S0N, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), eo,
    Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
      Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
      Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
  +ez = RL56.SZ(size, hz)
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
  SKIPF.r(f, o, T, n, base, v, ip, B, iF, x2, off, size, n0, ps, inp, out, th, tr, ms, log, R, X,
    f3 => o3 => (j4, ({==}, (ht, ((Nat.add(Nat.add(qo, 128n), QP), eqt), (rx, (hx, fx)))))), hz,
    RL48.READYq(f, o, Tar.WSkip{size, s0, P}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}, x2, v, Tar.OqM{}, ps, inp, out, th, tr, ms, log, RL29.KZF(f, o, 0n, h1)))
