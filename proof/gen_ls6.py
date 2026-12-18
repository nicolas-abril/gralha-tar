#!/usr/bin/env python3
# python3 proof/gen_ls6.py > proof/ls6.bend
# tar t's data phase, one window at run level under OqY: the twin of
# gen_rl36.py (OqM). Same looks and refills; the machine's answers differ:
# a write answers AWr{a, 0} and appends to the latest log entry, QFMeta and
# QClose answer ANum{0} and change nothing. The data written so far D sits
# in the log head: mwl(k, ps, E, L, D, ..) = mwy(k, ps, .., Con{xe_data(E, D), L}).
# Oracle-free pieces (Nat facts, COMP*, MS*, RB) are rl36's, imported.
import re, sys

M = {}
def d(name, val):
    M[name] = val

d('MWP', '+k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>')
d('MW', 'k, ps, inp, out, th, tr, ms')
d('HDP', '+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32')
d('HDA', 'path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min')
d('MH', 'RL34.mh($HDA)')
d('WKP', '+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32')
d('WKP2', '+left: U64.U64, +t: U32, +pad: U32, src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool')
d('WKA2', 'left, t, pad, src, n, eof, x, v')
d('LDP', '+E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>')
d('LDA', 'E, L, D')
d('HW', '+hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool}')
d('HL', '+hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}')
d('FD', 'U32.to_nat(fd)')
d('A', 'Arr.AR.toArr(T)')
d('RM', 'Tar.room_at(t, n)')
d('K', 'U64.clamp(left, $RM)')
d('L2', 'U64.sub_u32(left, $K)')
d('T2', '(t + $K : U32)')
d('C', 'RL33.wb(T, t, $K)')
d('D2', 'List.append(&2, U32, D, $C)')
d('LG0', 'Con{Tar.xe_data(E, D), L}')
d('LGW', 'Tar.log_write($LG0, Ft.QWrite{$FD, $C})')
d('MY0', 'CE3.mwy($MW, $LG0)')
d('MYW', 'CE3.mwy($MW, $LGW)')
d('MY2', 'mwl(k, ps, E, L, $D2, inp, out, th, tr, ms)')
d('WD0', 'Tar.WData{fd, m, left, t, pad}')
d('WD2', 'Tar.WData{fd, m, $L2, $T2, pad}')
d('S0', 'Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, $A, src}, x, v), $MY0)')
d('S1', 'Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, $A, src}, x, v), $MY0)')
d('G2', 'Tar.pl_go(f2, o2, Tar.AcWin{$WD2, $A, src}, x, v)')
d('S2R', 'Tar.m_turn($G2, $MYW)')
d('S2', 'Tar.m_turn($G2, $MY2)')
d('G3', 'Tar.pl_go(1n+f3, o3, Tar.AcWin{$WD2, $A, src}, x, v)')
d('S3', 'Tar.m_turn($G3, $MY2)')
d('RFT', 'Tar.pl_go(f3, o3, Tar.refill(f3, o3, $WD2, $T2, $A, src, x, v), x, v)')
d('RFN', 'Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, $L2, n, pad}, n, $A, src, x, v), x, v)')
d('SFP', 'Tar.m_turn($RFN, $MY2)')
d('HDN', 'Tar.AcWin{Tar.WHead{($T2 + pad : U32)}, $A, src}')
d('SFA', 'Tar.m_turn(Tar.pl_go(f3, o3, $HDN, x, v), $MY2)')
d('TN', 'U32.to_nat(t)')
d('NN', 'U32.to_nat(n)')
d('KN', 'U32.to_nat($K)')
d('RN', 'U32.to_nat($RM)')
d('LN', 'U64.to_nat(left)')
d('UP', 'Arr.C4.Nat.up(32n, 1n)')
d('NT', 'Nat.sub($NN, $TN)')
d('HNT', 'Arr.BP.lt.succ.flip($TN, $NN, Nt.lt.succ($TN, $NN, Nt.u.lt(t, n, hlt)))')
d('E2', 'CE3.DT_WRITE_Y(T, f2, o2, fd, m, left, t, pad, src, n, eof, x, v, $MW, $LG0, hw, hz, hk, hb)')
d('E2W', 'Equal.trans(Tar.Mt, Tar.m_steps(1n, $S1), $S2R, $S2, $E2, Equal.cong(List<&2, Fs.Xe>, Tar.Mt, z => Tar.m_turn($G2, CE3.mwy($MW, z)), $LGW, Con{Tar.xe_data(E, $D2), L}, WSTEP_Y(E, L, D, $FD, $C)))')
d('HZ2', 'RL29.KZF(f2, o2, 0n, RL36.LWD(2n, RL29.lw(f, o), RL29.lw(f2, o2), hL, b1))')
d('B4', 'Nt.le.trans(RL29.lw(f, o), 2n+RL29.lw(f2, o2), 4n+RL29.lw(f3, o3), b1, b3)')
d('PW', '$WKP, +m: Hd.Mh, $WKP2, $LDP, $MWP, $HW, $HL')
d('AW', 'T, f, o, fd, m, $WKA2, $LDA, $MW, hw, hL')
d('PA', '$WKP, $HDP, $WKP2, $LDP, $MWP, $HW, $HL')
d('AA', 'T, f, o, fd, $HDA, $WKA2, $LDA, $MW, hw, hL')
d('R1P', '+c1: Nat, +f2: Nat, +o2: U64.U64, +e1: {Tar.m_steps(c1, $S0) == $S1 : Tar.Mt}, +b1: {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}')
d('R1A', 'c1, f2, o2, e1, b1')
d('D1P', '+c1: Nat, +f2: Nat, +o2: U64.U64, +e1: {Tar.m_steps(c1, $S0) == $S1 : Tar.Mt}, +e2w: {Tar.m_steps(1n, $S1) == $S2 : Tar.Mt}, +b1: {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}')
d('D1A', 'c1, f2, o2, e1, e2w, b1')
d('GMW', '+k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>')
d('GMA', 'k, ps, inp, out, th, tr, ms, log')
d('GY', 'CE3.mwy(k, ps, inp, out, th, tr, ms, log)')

def sub(s):
    for _ in range(20):
        s2 = re.sub(r'\$([A-Z][A-Z0-9]*)', lambda m: M[m.group(1)], s)
        if s2 == s:
            return s
        s = s2
    raise Exception('macro loop')

T = r'''# tar t (run_list), part 6: the data phase, one window of a member's data
# at run level under OqY (run_list's oracle): the twin of rl36 (OqM). The
# data written so far D is the log head's: mwl(k, ps, E, L, D, ..) =
# ce3's mwy(k, ps, .., Con{xe_data(E, D), L}); a write appends to it
# (WSTEP_Y: ce3 LW + XDA); QFMeta and QClose change nothing (ce3 DT_DONE_Y).
# take = clamp(left, room_at(t, n)), src_win(src) == (src, n, eof), fuel
# lw(f, o) >= 3 (hL); every window costs at most 4 of lw (5 in the bounds).
#   READY_Y:     rl35 READY (a park when f = 0: ce3 PARK_Y).
#   FIRST_S:     x_out's FxData under CxWalk: the first write, J steps
#                after (ce3 DW1_S; wk9's and the gzip walk's SE piece).
#   WIN_DONE_Y:  left 0: the look at WHead{t + pad}, the Mw unchanged.
#   WIN_ALL_Y:   0 < left <= room: all written, then as WIN_DONE_Y.
#   WIN_PART_Y:  t < n, room < left: the window filled, then the refill of
#                WData{fd, m, left - take, n, pad} from n.
#   WIN_EMPTY_Y: left != 0, t >= n, not eof: the refill, nothing written.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./tm2.bend as T2
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl34.bend as RL34
import ./rl35.bend as RL35
import ./rl36.bend as RL36
import ./ce3.bend as CE3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# The log head
# ------------

def mwl(+k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>) -> Tar.Mw:
  CE3.mwy(k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, D), L})

def WSTEP_Y(+E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +fd: Nat, +c: List<&2, U32>)
    -> {Tar.log_write(Con{Tar.xe_data(E, D), L}, Ft.QWrite{fd, c}) == Con{Tar.xe_data(E, List.append(&2, U32, D, c)), L} : List<&2, Fs.Xe>}:
  Equal.trans(List<&2, Fs.Xe>, Tar.log_write(Con{Tar.xe_data(E, D), L}, Ft.QWrite{fd, c}), Con{Tar.xe_data(Tar.xe_data(E, D), c), L}, Con{Tar.xe_data(E, List.append(&2, U32, D, c)), L},
    CE3.LW(Tar.xe_data(E, D), L, fd, c),
    Equal.cong(Fs.Xe, List<&2, Fs.Xe>, z => Con{z, L}, Tar.xe_data(Tar.xe_data(E, D), c), Tar.xe_data(E, List.append(&2, U32, D, c)), CE3.XDA(E, D, c)))

# Ready (rl35's, under OqY)
# -------------------------

def RDY_Y(+f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, $GMW) -> Type:
  Sigma<&1, &1, Nat, c => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
    Sigma<&1, &1, {Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, a, src}, x, v), $GY))
        == Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{W, a, src}, x, v), $GY) : Tar.Mt},
      e => {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}>>>>

def READY_Y(f: Nat, +o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, $GMW,
    +hz: {RL28.kz(f, o) == False{} : Bool}) -> RDY_Y(f, o, W, a, src, x, v, $GMA):
  match f:
    case 1n+(+q):
      (0n, (q, (o, ({==}, Nt.lt.succ(RL29.lw(1n+q, o), 1n+RL29.lw(1n+q, o), Nt.lt.self2(RL29.lw(1n+q, o)))))))
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      +X = Tar.xinner(o2)
      +O2 = U64.to_nat(o2)
      +eq = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{W, a, src}, x, v), $GY)),
        Tar.m_turn(Tar.pl_go(X, o2, Tar.AcWin{W, a, src}, x, v), $GY),
        Tar.m_turn(Tar.pl_go(1n+RL34.pf(X), o2, Tar.AcWin{W, a, src}, x, v), $GY),
        CE3.PARK_Y(o, W, a, src, x, v, $GMA, hz),
        Equal.cong(Nat, Tar.Mt, j => Tar.m_turn(Tar.pl_go(j, o2, Tar.AcWin{W, a, src}, x, v), $GY), X, 1n+RL34.pf(X), RL34.FS(X, RL34.XNZ(o2))))
      +bd = Equal.trans(Bool, Nat.is_lt(RL29.lw(0n, o), 2n+RL29.lw(1n+RL34.pf(X), o2)), Nat.is_lt(RL29.lw(0n, o), 2n+RL29.lw(X, o2)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(RL29.lw(0n, o), 2n+RL29.lw(z, o2)), 1n+RL34.pf(X), X, Equal.sym(Nat, X, 1n+RL34.pf(X), RL34.FS(X, RL34.XNZ(o2)))),
        RL29.LW1(0n, o, hz))
      (1n, (RL34.pf(X), (o2, (eq, bd))))

# The member's first write
# ------------------------

def FIRST_S(+T: Arr.D.BT, +fd: U32, +m: Hd.Mh, +x: Tar.Xs, -src: Tar.Src, +f: Nat, +o: U64.U64, +v: Bool, +off: U32, +size: U64.U64, +n: U32, $GMW, +J: Nat)
    -> {Tar.m_steps(1n+J, Tar.m_turn(Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxWalk{$A, src, f, o, v, off, size, n}), $GY))
        == Tar.m_steps(J, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(size, U64.clamp(size, Tar.room_at((off + 512 : U32), n))), ((off + 512 : U32) + U64.clamp(size, Tar.room_at((off + 512 : U32), n)) : U32), Ustar.padding(size)}, $A, src}, x, v),
             CE3.mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{$FD, RL33.wb(T, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n)))})))) : Tar.Mt}:
  +s0 = (off + 512 : U32)
  +mm = U64.clamp(size, Tar.room_at(s0, n))
  +R = U32.to_nat(Tar.room_at(s0, n))
  +hm = Nt.le.rw(U32.to_nat(mm), Nat.min(U64.to_nat(size), R), R, RL35.CLAMP(size, Tar.room_at(s0, n)), RL36.MINLE(U64.to_nat(size), R))
  +hb = Nt.le.lt(Nat.add(U32.to_nat(s0), U32.to_nat(mm)), Nat.add(U32.to_nat(s0), R), $UP, Nt.add.le.r(U32.to_nat(s0), U32.to_nat(mm), R, hm), RL36.RB(s0, n))
  CE3.DW1_S(T, fd, s0, mm, Tar.WData{fd, m, U64.sub_u32(size, mm), (s0 + mm : U32), Ustar.padding(size)}, src, f, o, x, v, $GMA, hb, J)

# Left 0: the member done
# -----------------------

def WDR_Y(+f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, $GMW) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), $GY))
      == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), $GY) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def WIN_DONE_Y.a(+f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, $GMW, $HW,
    +hz: {U64.is_zero(left) == True{} : Bool},
    r: RDY_Y(f, o, Tar.WData{fd, $MH, left, t, pad}, a, src, x, v, $GMA)) -> WDR_Y(f, o, fd, $HDA, left, t, pad, a, src, x, v, $GMA):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  +e2 = CE3.DT_DONE_Y(f2, o2, fd, $HDA, left, t, pad, a, src, n, eof, x, v, $GMA, hw, hz)
                  +E = RL36.COMP(c1, 2n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), $GY),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), $GY),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), $GY), RL29.MS_ADD(c1, 2n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), $GY)),
                    e1, e2)
                  +B = Nt.le.trans(RL29.lw(f, o), 2n+RL29.lw(f2, o2), 4n+RL29.lw(f2, o2), b1, Nt.le.addl(2n, RL29.lw(f2, o2)))
                  (Nat.add(c1, 2n), (f2, (o2, (E, B))))

def WIN_DONE_Y(+f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, $GMW, $HW, $HL,
    +hz: {U64.is_zero(left) == True{} : Bool}) -> WDR_Y(f, o, fd, $HDA, left, t, pad, a, src, x, v, $GMA):
  WIN_DONE_Y.a(f, o, fd, $HDA, left, t, pad, a, src, n, eof, x, v, $GMA, hw, hz, READY_Y(f, o, Tar.WData{fd, $MH, left, t, pad}, a, src, x, v, $GMA, RL29.KZF(f, o, 2n, hL)))

# No room: the refill, nothing written
# ------------------------------------

def WER_Y(+f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, $GMW) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, a, src}, x, v), $GY))
      == Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, $WD0, t, a, src, x, v), x, v), $GY) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def WIN_EMPTY_Y.a(+f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, $GMW, $HW,
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +he: {eof == False{} : Bool},
    r: RDY_Y(f, o, $WD0, a, src, x, v, $GMA)) -> WER_Y(f, o, fd, m, left, t, pad, a, src, x, v, $GMA):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  +hk = Equal.trans(Bool, U32.is_eq($K, 0), U32.is_eq(U64.clamp(left, 0), 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(U64.clamp(left, z), 0), $RM, 0, RL36.ROOM_F(t, n, hlt)), RL35.TK0(left))
                  +e2 = RL34.DT_REFILL(f2, o2, fd, m, left, t, pad, a, src, n, eof, x, v, hw, hz, hk, he)
                  +E = Equal.trans(Tar.Mt, Tar.m_steps(c1, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, a, src}, x, v), $GY)),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, a, src}, x, v), $GY),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, $WD0, t, a, src, x, v), x, v), $GY),
                    e1, Equal.cong(Tar.Go, Tar.Mt, z => Tar.m_turn(z, $GY), Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, a, src}, x, v), Tar.pl_go(f2, o2, Tar.refill(f2, o2, $WD0, t, a, src, x, v), x, v), e2))
                  +B = Nt.le.trans(RL29.lw(f, o), 2n+RL29.lw(f2, o2), 4n+RL29.lw(f2, o2), b1, Nt.le.addl(2n, RL29.lw(f2, o2)))
                  (c1, (f2, (o2, (E, B))))

def WIN_EMPTY_Y(+f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, $GMW, $HW, $HL,
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +he: {eof == False{} : Bool}) -> WER_Y(f, o, fd, m, left, t, pad, a, src, x, v, $GMA):
  WIN_EMPTY_Y.a(f, o, fd, m, left, t, pad, a, src, n, eof, x, v, $GMA, hw, hz, hlt, he, READY_Y(f, o, $WD0, a, src, x, v, $GMA, RL29.KZF(f, o, 2n, hL)))

# Room < left: the window filled, then the refill
# -----------------------------------------------

def WPR_Y(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +x: Tar.Xs, +v: Bool, $LDP, $MWP) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, $A, src}, x, v), $MY0))
      == Tar.m_turn($RFN, $MY2) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>

def WIN_PART_Y.d($PW, +hlt: {U32.is_lt(t, n) == True{} : Bool}, +he: {eof == False{} : Bool}, $D1P,
    +et: {$T2 == n : U32}, +ez: {U64.is_zero($L2) == False{} : Bool},
    r: RDY_Y(f2, o2, $WD2, $A, src, x, v, k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, $D2), L})) -> WPR_Y(T, f, o, fd, m, left, t, pad, src, n, x, v, $LDA, $MW):
  match r:
    case (+c2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e3, +b3):
                  +eR0 = Equal.trans(U32, Tar.room_at($T2, n), Tar.room_at(n, n), 0, Equal.cong(U32, U32, z => Tar.room_at(z, n), $T2, n, et), RL36.RNN(n))
                  +hk2 = Equal.trans(Bool, U32.is_eq(U64.clamp($L2, Tar.room_at($T2, n)), 0), U32.is_eq(U64.clamp($L2, 0), 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(U64.clamp($L2, z), 0), Tar.room_at($T2, n), 0, eR0), RL35.TK0($L2))
                  +e4 = RL34.DT_REFILL(f3, o3, fd, m, $L2, $T2, pad, $A, src, n, eof, x, v, hw, ez, hk2, he)
                  +e5 = Equal.cong(U32, Tar.Go, +z => Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, $L2, z, pad}, z, $A, src, x, v), x, v), $T2, n, et)
                  +eG = Equal.trans(Tar.Go, $G3, $RFT, $RFN, e4, e5)
                  +e3f = Equal.trans(Tar.Mt, Tar.m_steps(c2, $S2), $S3, $SFP, e3, Equal.cong(Tar.Go, Tar.Mt, z => Tar.m_turn(z, $MY2), $G3, $RFN, eG))
                  +E = RL36.COMP3(c1, 1n, c2, $S0, $S1, $S2, $SFP, RL36.MS3(c1, 1n, c2, $S0), e1, e2w, e3f)
                  (Nat.add(c1, Nat.add(1n, c2)), (f3, (o3, (E, $B4))))

def WIN_PART_Y.c($PW, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool}, +he: {eof == False{} : Bool}, $R1P,
    r: Sigma<&1, &1, {$KN == $RN : Nat}, e => {U64.is_zero($L2) == False{} : Bool}>) -> WPR_Y(T, f, o, fd, m, left, t, pad, src, n, x, v, $LDA, $MW):
  match r:
    case (+ek, +ez):
      +eR = Equal.trans(Nat, $RN, U32.to_nat((n - t : U32)), $NT, Equal.cong(U32, Nat, z => U32.to_nat(z), $RM, (n - t : U32), RL36.ROOM_T(t, n, hlt)), Arr.BP.U.sub(n, t, $HNT))
      +eK = Equal.trans(Nat, $KN, $RN, $NT, ek, eR)
      +hk = RL36.KNZ($K, Equal.trans(Bool, Nat.is_eq($KN, 0n), Nat.is_eq($NT, 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), $KN, $NT, eK), RL35.SNZ($TN, $NN, Nt.u.lt(t, n, hlt))))
      +eA = Equal.trans(Nat, Nat.add($TN, $KN), Nat.add($TN, $NT), $NN, Equal.cong(Nat, Nat, z => Nat.add($TN, z), $KN, $NT, eK), RL36.ADDSUB($TN, $NN, $HNT))
      +hb = Nt.lt.sub(Nat.add($TN, $KN), $NN, $UP, eA, Nt.u.val(n))
      +et = Nt.uinj($T2, n, Equal.trans(Nat, U32.to_nat($T2), Nat.add($TN, $KN), $NN, Arr.BP.U.add(t, $K, hb), eA))
      +e2w = $E2W
      WIN_PART_Y.d($AW, hlt, he, c1, f2, o2, e1, e2w, b1, et, ez, READY_Y(f2, o2, $WD2, $A, src, x, v, k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, $D2), L}, $HZ2))

def WIN_PART_Y.a($PW, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt($RN, $LN) == True{} : Bool}, +he: {eof == False{} : Bool},
    r: RDY_Y(f, o, $WD0, $A, src, x, v, $MW, $LG0)) -> WPR_Y(T, f, o, fd, m, left, t, pad, src, n, x, v, $LDA, $MW):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  WIN_PART_Y.c($AW, hz, hlt, he, $R1A, RL35.TK_PART(left, $RM, hRL, Arr.BP.lt.succ.flip($RN, $LN, Nt.lt.succ($RN, $LN, hRL))))

def WIN_PART_Y($PW, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt($RN, $LN) == True{} : Bool}, +he: {eof == False{} : Bool}) -> WPR_Y(T, f, o, fd, m, left, t, pad, src, n, x, v, $LDA, $MW):
  WIN_PART_Y.a($AW, hz, hlt, hRL, he, READY_Y(f, o, $WD0, $A, src, x, v, $MW, $LG0, RL29.KZF(f, o, 2n, hL)))

# 0 < left <= room: all written, then the member done
# ---------------------------------------------------

def WAR_Y(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +x: Tar.Xs, +v: Bool, $LDP, $MWP) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, $A, src}, x, v), $MY0))
      == Tar.m_turn(Tar.pl_go(f3, o3, $HDN, x, v), $MY2) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>

def WIN_ALL_Y.d($PA, $D1P, +ez: {U64.is_zero($L2) == True{} : Bool},
    r: RDY_Y(f2, o2, $WD2, $A, src, x, v, k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, $D2), L})) -> WAR_Y(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, $LDA, $MW):
  match r:
    case (+c2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e3, +b3):
                  +e4 = CE3.DT_DONE_Y(f3, o3, fd, $HDA, $L2, $T2, pad, $A, src, n, eof, x, v, k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, $D2), L}, hw, ez)
                  +E = RL36.COMP4(c1, 1n, c2, 2n, $S0, $S1, $S2, $S3, $SFA, RL36.MS4(c1, 1n, c2, 2n, $S0), e1, e2w, e3, e4)
                  (Nat.add(c1, Nat.add(1n, Nat.add(c2, 2n))), (f3, (o3, (E, $B4))))

def WIN_ALL_Y.c($PA, +hz: {U64.is_zero(left) == False{} : Bool}, +hle: {Nat.is_lt($LN, 1n+$RN) == True{} : Bool}, $R1P,
    r: Sigma<&1, &1, {$KN == $LN : Nat}, e => {U64.is_zero($L2) == True{} : Bool}>) -> WAR_Y(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, $LDA, $MW):
  match r:
    case (+ek, +ez):
      +hk = RL36.KNZ($K, Equal.trans(Bool, Nat.is_eq($KN, 0n), Nat.is_eq($LN, 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), $KN, $LN, ek), RL36.ZN(left, hz)))
      +hb = Nt.le.lt(Nat.add($TN, $KN), Nat.add($TN, $RN), $UP, Nt.add.le.r($TN, $KN, $RN, Nt.le.rw($KN, $LN, $RN, ek, hle)), RL36.RB(t, n))
      +e2w = $E2W
      WIN_ALL_Y.d($AA, c1, f2, o2, e1, e2w, b1, ez, READY_Y(f2, o2, $WD2, $A, src, x, v, k, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, $D2), L}, $HZ2))

def WIN_ALL_Y.a($PA, +hz: {U64.is_zero(left) == False{} : Bool}, +hle: {Nat.is_lt($LN, 1n+$RN) == True{} : Bool},
    r: RDY_Y(f, o, Tar.WData{fd, $MH, left, t, pad}, $A, src, x, v, $MW, $LG0)) -> WAR_Y(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, $LDA, $MW):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  WIN_ALL_Y.c($AA, hz, hle, $R1A, RL35.TK_ALL(left, $RM, hle))

def WIN_ALL_Y($PA, +hz: {U64.is_zero(left) == False{} : Bool}, +hle: {Nat.is_lt($LN, 1n+$RN) == True{} : Bool}) -> WAR_Y(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, $LDA, $MW):
  WIN_ALL_Y.a($AA, hz, hle, READY_Y(f, o, Tar.WData{fd, $MH, left, t, pad}, $A, src, x, v, $MW, $LG0, RL29.KZF(f, o, 2n, hL)))
'''

def expand_all(t):
    lines = []
    cur = None
    for l in t.split('\n'):
        if l.startswith('def '):
            cur = l[4:].split('(')[0]
        e = sub(l)
        if cur and cur.startswith('WIN_ALL'):
            e = e.replace('Tar.WData{fd, m, ', 'Tar.WData{fd, RL34.mh(%s), ' % M['HDA'])
            e = e.replace('CE3.DT_WRITE_Y(T, f2, o2, fd, m, ', 'CE3.DT_WRITE_Y(T, f2, o2, fd, RL34.mh(%s), ' % M['HDA'])
        lines.append(e)
    return '\n'.join(lines)

sys.stdout.write("# GENERATED by proof/gen_ls6.py (python3 proof/gen_ls6.py > proof/ls6.bend)\n" + expand_all(T))
