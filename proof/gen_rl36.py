#!/usr/bin/env python3
# python3 proof/gen_rl36.py > proof/rl36.bend
# Expands $NAME macros (global, defined in M below; repeated until fixed):
# Mt/Mw/Go terms are Types and cannot be locals.
import re, sys

M = {}
def d(name, val):
    M[name] = val

# parameters
d('MWP', '+inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>')
d('MW', 'inp, out, th, tr, ms, log')
d('HDP', '+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32')
d('HDA', 'path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min')
d('MH', 'RL34.mh($HDA)')
d('WKP', '+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32')
d('WKP2', '+left: U64.U64, +t: U32, +pad: U32, src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool')
d('WKA2', 'left, t, pad, src, n, eof, x, v')
d('MDP', '+w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u: U32, +g: U32, +data: List<&2, U32>, +D: List<&2, U32>')
d('MDA', 'w, fds, i, md, t0, x0, u, g, data, D')
d('HW', '+hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool}')
d('HF', '+hf: {M.fget(fds, $FD) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}')
d('HN', '+hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u, g}, data} : Fs.Node}')
d('HL', '+hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}')
# terms
d('FD', 'U32.to_nat(fd)')
d('A', 'Arr.AR.toArr(T)')
d('RM', 'Tar.room_at(t, n)')
d('K', 'U64.clamp(left, $RM)')
d('L2', 'U64.sub_u32(left, $K)')
d('T2', '(t + $K : U32)')
d('C', 'RL33.wb(T, t, $K)')
d('D2', 'List.append(&2, U32, D, $C)')
d('TR1', 'Ft.Ev{Ft.QWrite{$FD, $C}, Ft.ARs{M.ROk{List.length(&2, U32, $C)}}} <> tr')
d('LG1', 'Tar.log_write(log, Ft.QWrite{$FD, $C})')
d('MW1', 'inp, out, th, $TR1, ms, $LG1')
d('PS0', 'M.pr_ps(M.write(M.Ps{w, fds}, $FD, D))')
d('PS2', 'M.pr_ps(M.write(M.Ps{w, fds}, $FD, $D2))')
d('DD', 'List.append(&2, U32, data, D)')
d('WE', 'RL3.wend(w, fds, $FD, i, md, u, g, $DD)')
d('W1N', 'M.w_nodes(w, M.nset(Fs.nodes(w), i, Fs.NReg{Fs.Meta{md, Fs.now(w), 0, u, g}, $DD}))')
d('F1N', 'M.fset(fds, $FD, M.FdOpen{i, True{}, List.length(&2, U32, $DD)})')
d('CH', 'Tar.u_nz(Ustar.b2u(Tar.xs_root(x)))')
d('WD0', 'Tar.WData{fd, m, left, t, pad}')
d('WD2', 'Tar.WData{fd, m, $L2, $T2, pad}')
d('S0', 'Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, $A, src}, x, v), Tar.Mw{Tar.OqM{}, $PS0, $MW})')
d('S1', 'Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, $A, src}, x, v), Tar.Mw{Tar.OqM{}, $PS0, $MW})')
d('S1W', 'Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, $A, src}, x, v), Tar.Mw{Tar.OqM{}, $WE, $MW})')
d('G2', 'Tar.pl_go(f2, o2, Tar.AcWin{$WD2, $A, src}, x, v)')
d('S2R', 'Tar.m_turn($G2, RL33.mw2($W1N, $F1N, $FD, $C, $MW))')
d('S2', 'Tar.m_turn($G2, Tar.Mw{Tar.OqM{}, $PS2, $MW1})')
d('G3', 'Tar.pl_go(1n+f3, o3, Tar.AcWin{$WD2, $A, src}, x, v)')
d('S3', 'Tar.m_turn($G3, Tar.Mw{Tar.OqM{}, $PS2, $MW1})')
d('RFT', 'Tar.pl_go(f3, o3, Tar.refill(f3, o3, $WD2, $T2, $A, src, x, v), x, v)')
d('RFN', 'Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, $L2, n, pad}, n, $A, src, x, v), x, v)')
d('SFP', 'Tar.m_turn($RFN, Tar.Mw{Tar.OqM{}, $PS2, $MW1})')
d('HDN', 'Tar.AcWin{Tar.WHead{($T2 + pad : U32)}, $A, src}')
d('SFA', 'Tar.m_turn(Tar.pl_go(f3, o3, $HDN, x, v), Tar.Mw{Tar.OqM{}, RL6.fmc($PS2, $FD, $CH, uid, gid, mode, mtime, ns), inp, out, th, RL34.dtr($PS2, $FD, $CH, uid, gid, mode, mtime, ns, $TR1), RL34.dms($PS2, $FD, $CH, uid, gid, mode, mtime, ns, ms), RL34.dlog($FD, $CH, uid, gid, mode, mtime, ns, $LG1)})')
# the window's arithmetic (inside a continuation, after TK_*)
d('TN', 'U32.to_nat(t)')
d('NN', 'U32.to_nat(n)')
d('KN', 'U32.to_nat($K)')
d('RN', 'U32.to_nat($RM)')
d('LN', 'U64.to_nat(left)')
d('UP', 'Arr.C4.Nat.up(32n, 1n)')
d('NT', 'Nat.sub($NN, $TN)')
d('HNT', 'Arr.BP.lt.succ.flip($TN, $NN, Nt.lt.succ($TN, $NN, Nt.u.lt(t, n, hlt)))')
d('HF1', 'RL3.FGE(fds, $FD, M.FdOpen{i, True{}, List.length(&2, U32, $DD)}, RL3.FO(fds, $FD, i, True{}, List.length(&2, U32, data), hf))')
d('E2', 'RL34.DT_WRITE(T, f2, o2, fd, m, left, t, pad, src, n, eof, x, v, $W1N, $F1N, i, List.length(&2, U32, $DD), $MW, hw, hz, hk, $HF1, hb)')
d('ES', 'WSTEP(w, fds, $FD, i, md, t0, x0, u, g, data, D, $C, hf, hn)')
d('E2W', 'Equal.trans(Tar.Mt, Tar.m_steps(1n, $S1W), $S2R, $S2, $E2, Equal.cong(M.Ps, Tar.Mt, z => Tar.m_turn($G2, Tar.Mw{Tar.OqM{}, z, $MW1}), M.pr_ps(M.write(M.Ps{$W1N, $F1N}, $FD, $C)), $PS2, $ES))')
d('E1W', 'Equal.trans(Tar.Mt, Tar.m_steps(c1, $S0), $S1, $S1W, e1, Equal.cong(M.Ps, Tar.Mt, z => Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, $A, src}, x, v), Tar.Mw{Tar.OqM{}, z, $MW}), $PS0, $WE, RL3.W1(w, fds, $FD, i, md, t0, x0, u, g, data, D, hf, hn)))')
d('HZ2', 'RL29.KZF(f2, o2, 0n, LWD(2n, RL29.lw(f, o), RL29.lw(f2, o2), hL, b1))')
d('B4', 'Nt.le.trans(RL29.lw(f, o), 2n+RL29.lw(f2, o2), 4n+RL29.lw(f3, o3), b1, b3)')
# continuation parameters
d('PW', '$WKP, +m: Hd.Mh, $WKP2, $MDP, $MWP, $HW, $HF, $HN, $HL')
d('AW', 'T, f, o, fd, m, $WKA2, $MDA, $MW, hw, hf, hn, hL')
d('PA', '$WKP, $HDP, $WKP2, $MDP, $MWP, $HW, $HF, $HN, $HL')
d('AA', 'T, f, o, fd, $HDA, $WKA2, $MDA, $MW, hw, hf, hn, hL')
d('R1P', '+c1: Nat, +f2: Nat, +o2: U64.U64, +e1: {Tar.m_steps(c1, $S0) == $S1 : Tar.Mt}, +b1: {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}')
d('R1A', 'c1, f2, o2, e1, b1')
d('D1P', '+c1: Nat, +f2: Nat, +o2: U64.U64, +e1w: {Tar.m_steps(c1, $S0) == $S1W : Tar.Mt}, +e2w: {Tar.m_steps(1n, $S1W) == $S2 : Tar.Mt}, +b1: {Nat.is_lt(RL29.lw(f, o), 2n+RL29.lw(1n+f2, o2)) == True{} : Bool}')
d('D1A', 'c1, f2, o2, e1w, e2w, b1')

def sub(s):
    for _ in range(20):
        s2 = re.sub(r'\$([A-Z][A-Z0-9]*)', lambda m: M[m.group(1)], s)
        if s2 == s:
            return s
        s = s2
    raise Exception('macro loop')

T = r'''# bridge-real, layer 36: RD_X's data phase, one window of a member's data
# at run level (OqM), composed from rl34's looks, rl35's READY/TK_* and
# rl29's MS_ADD. The model state is pr_ps(write(Ps{w, fds}, fd, D)) for D
# the data written so far, on a descriptor open at the end of a regular
# file (rl3 WR2's hf/hn on w, fds, data): each write appends to D (WSTEP).
# take = clamp(left, room_at(t, n)), window bytes n, src_win(src) == (src,
# n, eof), fuel lw(f, o) >= 3 (hL); every window costs at most 4 of lw.
#   FIRST:     x_out's FxData under CxWalk (the member's data starts at
#              off + 512): its first write is rl33 DW1, one step to the
#              look at WData{fd, m, size - mm, off + 512 + mm, padding}
#              with D = the first chunk.
#   WIN_DONE:  left 0: QFMeta + QClose (rl6 fmc), the look at WHead{t + pad}.
#   WIN_ALL:   0 < left <= room: the write of all that is left, then as
#              WIN_DONE: the look at WHead{t + take + pad} on fmc of D ++
#              the chunk.
#   WIN_PART:  t < n, room < left: the write fills the window (t + take ==
#              n), then the refill at fuel f2 of WData{fd, m, left - take,
#              n, pad} from n, D ++ the chunk.
#   WIN_EMPTY: left != 0, t >= n (no room), not eof: the refill, no write.
# The trace, mutation log and entry log are existential.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl3.bend as RL3
import ./rl6.bend as RL6
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl34.bend as RL34
import ./rl35.bend as RL35
import ./rx15.bend as R15
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# Nat and U32 facts
# -----------------

def ADD0(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(p, 0n), p, ADD0(p))

def ADDSUB(a: Nat, b: Nat, h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      Arr.C1.Bool.clash.tf({Nat.add(1n+x, Nat.sub(0n, 1n+x)) == 0n : Nat}, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(x, Nat.sub(y, x)), y, ADDSUB(x, y, h))

def MINLE(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINLE(x, y)

def LWD0(y: Nat, +b: Nat, h: {Nat.is_lt(y, b) == True{} : Bool}) -> {Nat.is_lt(0n, b) == True{} : Bool}:
  match b:
    case 0n:
      Nt.lt0.no({Nat.is_lt(0n, 0n) == True{} : Bool}, y, h)
    case 1n+z:
      {==}

# c < a <= c + b: b is not 0
def LWD(c: Nat, a: Nat, +b: Nat, h1: {Nat.is_lt(c, a) == True{} : Bool}, h2: {Nat.is_lt(a, 1n+Nat.add(c, b)) == True{} : Bool}) -> {Nat.is_lt(0n, b) == True{} : Bool}:
  match c a:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, b) == True{} : Bool}, h1)
    case 0n 1n+y:
      LWD0(y, b, h2)
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, b) == True{} : Bool}, h1)
    case 1n+x 1n+y:
      LWD(x, y, b, h1, h2)

def ZN(x: U64.U64, +h: {U64.is_zero(x) == False{} : Bool}) -> {Nat.is_eq(U64.to_nat(x), 0n) == False{} : Bool}:
  match x:
    case U64.U64{+hi, +lo}:
      Equal.trans(Bool, Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), U64.is_zero(U64.U64{hi, lo}), False{}, Equal.sym(Bool, U64.is_zero(U64.U64{hi, lo}), Nat.is_eq(U64.to_nat(U64.U64{hi, lo}), 0n), R15.ISZ(hi, lo)), h)

# a word whose value is not 0 is not 0
def KNZ(+k: U32, +h: {Nat.is_eq(U32.to_nat(k), 0n) == False{} : Bool}) -> {U32.is_eq(k, 0) == False{} : Bool}:
  +e1 = Equal.sym(Cmp, Nat.cmp(U32.to_nat(k), U32.to_nat(0)), U32.cmp(k, 0), Arr.BP.U.cmp(k, 0))
  +e3 = Equal.cong(Nat, Cmp, z => Nat.cmp(U32.to_nat(k), z), U32.to_nat(0), 0n, Arr.BP.U.zero())
  +e = Equal.trans(Cmp, U32.cmp(k, 0), Nat.cmp(U32.to_nat(k), U32.to_nat(0)), Nat.cmp(U32.to_nat(k), 0n), e1, e3)
  Equal.trans(Bool, U32.is_eq(k, 0), Cmp.is_eq(Nat.cmp(U32.to_nat(k), 0n)), False{}, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(k, 0), Nat.cmp(U32.to_nat(k), 0n), e), h)

# The room
# --------

def ROOM_T(+t: U32, +n: U32, +h: {U32.is_lt(t, n) == True{} : Bool}) -> {$RM == (n - t : U32) : U32}:
  %Equal.sym(Bool, U32.is_lt(t, n), True{}, h) : {Tar.pick(_, (n - t : U32), 0) == (n - t : U32) : U32}
  {==}

def ROOM_F(+t: U32, +n: U32, +h: {U32.is_lt(t, n) == False{} : Bool}) -> {$RM == 0 : U32}:
  %Equal.sym(Bool, U32.is_lt(t, n), False{}, h) : {Tar.pick(_, (n - t : U32), 0) == 0 : U32}
  {==}

def LTN(+n: U32) -> {U32.is_lt(n, n) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(n, n), Nat.is_lt(U32.to_nat(n), U32.to_nat(n)), False{}, Arr.AR.u32.lt(n, n), Pk.lt.irrefl(U32.to_nat(n)))

# a full window has no room
def RNN(+n: U32) -> {Tar.room_at(n, n) == 0 : U32}:
  ROOM_F(n, n, LTN(n))

# t + room_at(t, n) fits a word
def RB.b(+t: U32, +n: U32, b: Bool, +h: {U32.is_lt(t, n) == b : Bool}) -> {Nat.is_lt(Nat.add($TN, $RN), $UP) == True{} : Bool}:
  match b:
    case True{}:
      +hlt = h
      +e = Equal.trans(Nat, Nat.add($TN, $RN), Nat.add($TN, $NT), $NN,
        Equal.trans(Nat, Nat.add($TN, $RN), Nat.add($TN, U32.to_nat((n - t : U32))), Nat.add($TN, $NT),
          Equal.cong(U32, Nat, z => Nat.add($TN, U32.to_nat(z)), $RM, (n - t : U32), ROOM_T(t, n, hlt)),
          Equal.cong(Nat, Nat, z => Nat.add($TN, z), U32.to_nat((n - t : U32)), $NT, Arr.BP.U.sub(n, t, $HNT))),
        ADDSUB($TN, $NN, $HNT))
      Nt.lt.sub(Nat.add($TN, $RN), $NN, $UP, e, Nt.u.val(n))
    case False{}:
      +e = Equal.trans(Nat, Nat.add($TN, $RN), Nat.add($TN, 0n), $TN,
        Equal.trans(Nat, Nat.add($TN, $RN), Nat.add($TN, U32.to_nat(0)), Nat.add($TN, 0n),
          Equal.cong(U32, Nat, z => Nat.add($TN, U32.to_nat(z)), $RM, 0, ROOM_F(t, n, h)),
          Equal.cong(Nat, Nat, z => Nat.add($TN, z), U32.to_nat(0), 0n, Arr.BP.U.zero())),
        ADD0($TN))
      Nt.lt.sub(Nat.add($TN, $RN), $TN, $UP, e, Nt.u.val(t))

def RB(+t: U32, +n: U32) -> {Nat.is_lt(Nat.add($TN, $RN), $UP) == True{} : Bool}:
  RB.b(t, n, U32.is_lt(t, n), {==})

# Runs and writes compose
# -----------------------

# a run's count as a numeral: m_steps(n) where the steps are counted
# Nat.add(a, b); keeps the caller's conversions rigid (an m_steps at two
# spellings of one count is a full run)
def STN(+n: Nat, +m: Nat, -t: Tar.Mt, -y: Tar.Mt, +en: {n == m : Nat}, +e: {Tar.m_steps(n, t) == y : Tar.Mt}) -> {Tar.m_steps(m, t) == y : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(m, t), Tar.m_steps(n, t), y, Equal.cong(Nat, Tar.Mt, k => Tar.m_steps(k, t), m, n, Equal.sym(Nat, n, m, en)), e)

def COMP(+a: Nat, +b: Nat, -t: Tar.Mt, -u: Tar.Mt, -y: Tar.Mt, +ea: {Tar.m_steps(Nat.add(a, b), t) == Tar.m_steps(b, Tar.m_steps(a, t)) : Tar.Mt}, +e1: {Tar.m_steps(a, t) == u : Tar.Mt}, +e2: {Tar.m_steps(b, u) == y : Tar.Mt})
    -> {Tar.m_steps(Nat.add(a, b), t) == y : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(a, b), t), Tar.m_steps(b, Tar.m_steps(a, t)), y, ea,
    Equal.trans(Tar.Mt, Tar.m_steps(b, Tar.m_steps(a, t)), Tar.m_steps(b, u), y, Equal.cong(Tar.Mt, Tar.Mt, z => Tar.m_steps(b, z), Tar.m_steps(a, t), u, e1), e2))

# three and four runs in a row (one use of the start state)
def MS3(a: Nat, +b: Nat, +c: Nat, t: Tar.Mt) -> {Tar.m_steps(Nat.add(a, Nat.add(b, c)), t) == Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t))) : Tar.Mt}:
  match a:
    case 0n:
      RL29.MS_ADD(b, c, t)
    case 1n+(+p):
      match t:
        case Tar.Mt{st, r}:
          match r:
            case Tar.Mr{ans, mw, stop}:
              match stop:
                case True{}:
                  Equal.sym(Tar.Mt, Tar.m_steps(c, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}})), Tar.Mt{st, Tar.Mr{ans, mw, True{}}},
                    Equal.trans(Tar.Mt, Tar.m_steps(c, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}})), Tar.m_steps(c, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}},
                      Equal.cong(Tar.Mt, Tar.Mt, z => Tar.m_steps(c, z), Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, RL29.MS_STOP(b, st, ans, mw)),
                      RL29.MS_STOP(c, st, ans, mw)))
                case False{}:
                  MS3(p, b, c, Tar.m_turn(Tar.step(st, ans), mw))

def MS4(a: Nat, +b: Nat, +c: Nat, +d: Nat, t: Tar.Mt) -> {Tar.m_steps(Nat.add(a, Nat.add(b, Nat.add(c, d))), t) == Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t)))) : Tar.Mt}:
  match a:
    case 0n:
      MS3(b, c, d, t)
    case 1n+(+p):
      match t:
        case Tar.Mt{st, r}:
          match r:
            case Tar.Mr{ans, mw, stop}:
              match stop:
                case True{}:
                  Equal.sym(Tar.Mt, Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}))), Tar.Mt{st, Tar.Mr{ans, mw, True{}}},
                    Equal.trans(Tar.Mt, Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}))), Tar.m_steps(d, Tar.m_steps(c, Tar.Mt{st, Tar.Mr{ans, mw, True{}}})), Tar.Mt{st, Tar.Mr{ans, mw, True{}}},
                      Equal.cong(Tar.Mt, Tar.Mt, z => Tar.m_steps(d, Tar.m_steps(c, z)), Tar.m_steps(b, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, RL29.MS_STOP(b, st, ans, mw)),
                      Equal.trans(Tar.Mt, Tar.m_steps(d, Tar.m_steps(c, Tar.Mt{st, Tar.Mr{ans, mw, True{}}})), Tar.m_steps(d, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}},
                        Equal.cong(Tar.Mt, Tar.Mt, z => Tar.m_steps(d, z), Tar.m_steps(c, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}), Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, RL29.MS_STOP(c, st, ans, mw)),
                        RL29.MS_STOP(d, st, ans, mw))))
                case False{}:
                  MS4(p, b, c, d, Tar.m_turn(Tar.step(st, ans), mw))

def COMP3(+a: Nat, +b: Nat, +c: Nat, -t: Tar.Mt, -u: Tar.Mt, -y: Tar.Mt, -z: Tar.Mt,
    +ea: {Tar.m_steps(Nat.add(a, Nat.add(b, c)), t) == Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t))) : Tar.Mt},
    +e1: {Tar.m_steps(a, t) == u : Tar.Mt}, +e2: {Tar.m_steps(b, u) == y : Tar.Mt}, +e3: {Tar.m_steps(c, y) == z : Tar.Mt})
    -> {Tar.m_steps(Nat.add(a, Nat.add(b, c)), t) == z : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(a, Nat.add(b, c)), t), Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t))), z, ea,
    Equal.trans(Tar.Mt, Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t))), Tar.m_steps(c, Tar.m_steps(b, u)), z, Equal.cong(Tar.Mt, Tar.Mt, q => Tar.m_steps(c, Tar.m_steps(b, q)), Tar.m_steps(a, t), u, e1),
      Equal.trans(Tar.Mt, Tar.m_steps(c, Tar.m_steps(b, u)), Tar.m_steps(c, y), z, Equal.cong(Tar.Mt, Tar.Mt, q => Tar.m_steps(c, q), Tar.m_steps(b, u), y, e2), e3)))

def COMP4(+a: Nat, +b: Nat, +c: Nat, +d: Nat, -t: Tar.Mt, -u: Tar.Mt, -y: Tar.Mt, -z: Tar.Mt, -k: Tar.Mt,
    +ea: {Tar.m_steps(Nat.add(a, Nat.add(b, Nat.add(c, d))), t) == Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t)))) : Tar.Mt},
    +e1: {Tar.m_steps(a, t) == u : Tar.Mt}, +e2: {Tar.m_steps(b, u) == y : Tar.Mt}, +e3: {Tar.m_steps(c, y) == z : Tar.Mt}, +e4: {Tar.m_steps(d, z) == k : Tar.Mt})
    -> {Tar.m_steps(Nat.add(a, Nat.add(b, Nat.add(c, d))), t) == k : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(a, Nat.add(b, Nat.add(c, d))), t), Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t)))), k, ea,
    Equal.trans(Tar.Mt, Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, Tar.m_steps(a, t)))), Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, u))), k, Equal.cong(Tar.Mt, Tar.Mt, q => Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, q))), Tar.m_steps(a, t), u, e1),
      Equal.trans(Tar.Mt, Tar.m_steps(d, Tar.m_steps(c, Tar.m_steps(b, u))), Tar.m_steps(d, Tar.m_steps(c, y)), k, Equal.cong(Tar.Mt, Tar.Mt, q => Tar.m_steps(d, Tar.m_steps(c, q)), Tar.m_steps(b, u), y, e2),
        Equal.trans(Tar.Mt, Tar.m_steps(d, Tar.m_steps(c, y)), Tar.m_steps(d, z), k, Equal.cong(Tar.Mt, Tar.Mt, q => Tar.m_steps(d, q), Tar.m_steps(c, y), z, e3), e4))))

# a write after the data D written so far appends to D
def WSTEP(+w: Fs.World, +fds: List<&2, M.Fd>, +FD: Nat, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u: U32, +g: U32, +data: List<&2, U32>, +D: List<&2, U32>, +c: List<&2, U32>,
    +hf: {M.fget(fds, FD) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    $HN)
    -> {M.pr_ps(M.write(RL3.wend(w, fds, FD, i, md, u, g, $DD), FD, c)) == M.pr_ps(M.write(M.Ps{w, fds}, FD, List.append(&2, U32, D, c))) : M.Ps}:
  Equal.trans(M.Ps, M.pr_ps(M.write(RL3.wend(w, fds, FD, i, md, u, g, $DD), FD, c)), M.pr_ps(M.write(M.pr_ps(M.write(M.Ps{w, fds}, FD, D)), FD, c)), M.pr_ps(M.write(M.Ps{w, fds}, FD, List.append(&2, U32, D, c))),
    Equal.cong(M.Ps, M.Ps, z => M.pr_ps(M.write(z, FD, c)), RL3.wend(w, fds, FD, i, md, u, g, $DD), M.pr_ps(M.write(M.Ps{w, fds}, FD, D)),
      Equal.sym(M.Ps, M.pr_ps(M.write(M.Ps{w, fds}, FD, D)), RL3.wend(w, fds, FD, i, md, u, g, $DD), RL3.W1(w, fds, FD, i, md, t0, x0, u, g, data, D, hf, hn))),
    RL3.WR2(w, fds, FD, i, md, t0, x0, u, g, data, D, c, hf, hn))

def mwd(+w: Fs.World, +fds: List<&2, M.Fd>, +FD: Nat, +D: List<&2, U32>, $MWP) -> Tar.Mw:
  Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, FD, D)), $MW}

# The member's first write
# ------------------------

def FIRST(+T: Arr.D.BT, +fd: U32, +m: Hd.Mh, +x: Tar.Xs, -src: Tar.Src, +f: Nat, +o: U64.U64, +v: Bool, +off: U32, +size: U64.U64, +n: U32,
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +off2: Nat, $MWP,
    +hf: {M.fget(fds, $FD) == M.FdOpen{i, True{}, off2} : M.Fd})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.x_out(Tar.FxData{x, fd, m}, Tar.CxWalk{$A, src, f, o, v, off, size, n}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, $MW}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(size, U64.clamp(size, Tar.room_at((off + 512 : U32), n))), ((off + 512 : U32) + U64.clamp(size, Tar.room_at((off + 512 : U32), n)) : U32), Ustar.padding(size)}, $A, src}, x, v),
             mwd(w, fds, $FD, RL33.wb(T, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n))), inp, out, th,
               Ft.Ev{Ft.QWrite{$FD, RL33.wb(T, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n)))}, Ft.ARs{M.ROk{List.length(&2, U32, RL33.wb(T, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n))))}}} <> tr, ms,
               Tar.log_write(log, Ft.QWrite{$FD, RL33.wb(T, (off + 512 : U32), U64.clamp(size, Tar.room_at((off + 512 : U32), n)))}))) : Tar.Mt}:
  +s0 = (off + 512 : U32)
  +mm = U64.clamp(size, Tar.room_at(s0, n))
  +R = U32.to_nat(Tar.room_at(s0, n))
  +hm = Nt.le.rw(U32.to_nat(mm), Nat.min(U64.to_nat(size), R), R, RL35.CLAMP(size, Tar.room_at(s0, n)), MINLE(U64.to_nat(size), R))
  +hb = Nt.le.lt(Nat.add(U32.to_nat(s0), U32.to_nat(mm)), Nat.add(U32.to_nat(s0), R), $UP, Nt.add.le.r(U32.to_nat(s0), U32.to_nat(mm), R, hm), RB(s0, n))
  RL33.DW1(T, fd, s0, mm, Tar.WData{fd, m, U64.sub_u32(size, mm), (s0 + mm : U32), Ustar.padding(size)}, src, f, o, x, v, w, fds, i, off2, $MW, hf, hb)

# Left 0: the member done
# -----------------------

def WDR(+f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, +ps: M.Ps, $MWP) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW}))
      == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), Tar.Mw{Tar.OqM{}, RL6.fmc(ps, $FD, $CH, uid, gid, mode, mtime, ns), inp, out, th, tr2, ms2, log2}) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>>>>

def WIN_DONE.a(+f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, +ps: M.Ps, $MWP, $HW,
    +hz: {U64.is_zero(left) == True{} : Bool},
    r: RL35.RDY(f, o, Tar.WData{fd, $MH, left, t, pad}, a, src, x, v, ps, $MW)) -> WDR(f, o, fd, $HDA, left, t, pad, a, src, x, v, ps, $MW):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  +e2 = RL34.DT_DONE(f2, o2, fd, $HDA, left, t, pad, a, src, n, eof, x, v, ps, $MW, hw, hz)
                  +E = COMP(c1, 2n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW}),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW}),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), Tar.Mw{Tar.OqM{}, RL6.fmc(ps, $FD, $CH, uid, gid, mode, mtime, ns), inp, out, th, RL34.dtr(ps, $FD, $CH, uid, gid, mode, mtime, ns, tr), RL34.dms(ps, $FD, $CH, uid, gid, mode, mtime, ns, ms), RL34.dlog($FD, $CH, uid, gid, mode, mtime, ns, log)}), RL29.MS_ADD(c1, 2n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW})),
                    e1, e2)
                  +B = Nt.le.trans(RL29.lw(f, o), 2n+RL29.lw(f2, o2), 4n+RL29.lw(f2, o2), b1, Nt.le.addl(2n, RL29.lw(f2, o2)))
                  (Nat.add(c1, 2n), (f2, (o2, (RL34.dtr(ps, $FD, $CH, uid, gid, mode, mtime, ns, tr), (RL34.dms(ps, $FD, $CH, uid, gid, mode, mtime, ns, ms), (RL34.dlog($FD, $CH, uid, gid, mode, mtime, ns, log), (E, B)))))))

def WIN_DONE(+f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, a: Array<U32>, src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, +ps: M.Ps, $MWP, $HW, $HL,
    +hz: {U64.is_zero(left) == True{} : Bool}) -> WDR(f, o, fd, $HDA, left, t, pad, a, src, x, v, ps, $MW):
  WIN_DONE.a(f, o, fd, $HDA, left, t, pad, a, src, n, eof, x, v, ps, $MW, hw, hz, RL35.READY(f, o, Tar.WData{fd, $MH, left, t, pad}, a, src, x, v, ps, $MW, RL29.KZF(f, o, 2n, hL)))

# No room: the refill, nothing written
# ------------------------------------

def WER(+f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool, +ps: M.Ps, $MWP) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW}))
      == Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, $WD0, t, a, src, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, $MW}) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def WIN_EMPTY.a(+f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, +ps: M.Ps, $MWP, $HW,
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +he: {eof == False{} : Bool},
    r: RL35.RDY(f, o, $WD0, a, src, x, v, ps, $MW)) -> WER(f, o, fd, m, left, t, pad, a, src, x, v, ps, $MW):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  +hk = Equal.trans(Bool, U32.is_eq($K, 0), U32.is_eq(U64.clamp(left, 0), 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(U64.clamp(left, z), 0), $RM, 0, ROOM_F(t, n, hlt)), RL35.TK0(left))
                  +e2 = RL34.DT_REFILL(f2, o2, fd, m, left, t, pad, a, src, n, eof, x, v, hw, hz, hk, he)
                  +E = Equal.trans(Tar.Mt, Tar.m_steps(c1, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW})),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, a, src}, x, v), Tar.Mw{Tar.OqM{}, ps, $MW}),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, $WD0, t, a, src, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, $MW}),
                    e1, Equal.cong(Tar.Go, Tar.Mt, z => Tar.m_turn(z, Tar.Mw{Tar.OqM{}, ps, $MW}), Tar.pl_go(1n+f2, o2, Tar.AcWin{$WD0, a, src}, x, v), Tar.pl_go(f2, o2, Tar.refill(f2, o2, $WD0, t, a, src, x, v), x, v), e2))
                  +B = Nt.le.trans(RL29.lw(f, o), 2n+RL29.lw(f2, o2), 4n+RL29.lw(f2, o2), b1, Nt.le.addl(2n, RL29.lw(f2, o2)))
                  (c1, (f2, (o2, (E, B))))

def WIN_EMPTY(+f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool, +ps: M.Ps, $MWP, $HW, $HL,
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +he: {eof == False{} : Bool}) -> WER(f, o, fd, m, left, t, pad, a, src, x, v, ps, $MW):
  WIN_EMPTY.a(f, o, fd, m, left, t, pad, a, src, n, eof, x, v, ps, $MW, hw, hz, hlt, he, RL35.READY(f, o, $WD0, a, src, x, v, ps, $MW, RL29.KZF(f, o, 2n, hL)))

# Room < left: the window filled, then the refill
# -----------------------------------------------

def WPR(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +D: List<&2, U32>, $MWP) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{$WD0, $A, src}, x, v), mwd(w, fds, $FD, D, $MW)))
      == Tar.m_turn($RFN, mwd(w, fds, $FD, $D2, inp, out, th, tr2, ms2, log2)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>>>

def WIN_PART.d($PW, +hlt: {U32.is_lt(t, n) == True{} : Bool}, +he: {eof == False{} : Bool}, $D1P,
    +et: {$T2 == n : U32}, +ez: {U64.is_zero($L2) == False{} : Bool},
    r: RL35.RDY(f2, o2, $WD2, $A, src, x, v, $PS2, $MW1)) -> WPR(T, f, o, fd, m, left, t, pad, src, n, x, v, w, fds, D, $MW):
  match r:
    case (+c2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e3, +b3):
                  +eR0 = Equal.trans(U32, Tar.room_at($T2, n), Tar.room_at(n, n), 0, Equal.cong(U32, U32, z => Tar.room_at(z, n), $T2, n, et), RNN(n))
                  +hk2 = Equal.trans(Bool, U32.is_eq(U64.clamp($L2, Tar.room_at($T2, n)), 0), U32.is_eq(U64.clamp($L2, 0), 0), True{}, Equal.cong(U32, Bool, z => U32.is_eq(U64.clamp($L2, z), 0), Tar.room_at($T2, n), 0, eR0), RL35.TK0($L2))
                  +e4 = RL34.DT_REFILL(f3, o3, fd, m, $L2, $T2, pad, $A, src, n, eof, x, v, hw, ez, hk2, he)
                  +e5 = Equal.cong(U32, Tar.Go, +z => Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, $L2, z, pad}, z, $A, src, x, v), x, v), $T2, n, et)
                  +eG = Equal.trans(Tar.Go, $G3, $RFT, $RFN, e4, e5)
                  +e3f = Equal.trans(Tar.Mt, Tar.m_steps(c2, $S2), $S3, $SFP, e3, Equal.cong(Tar.Go, Tar.Mt, z => Tar.m_turn(z, Tar.Mw{Tar.OqM{}, $PS2, $MW1}), $G3, $RFN, eG))
                  +E = COMP3(c1, 1n, c2, $S0, $S1W, $S2, $SFP, MS3(c1, 1n, c2, $S0), e1w, e2w, e3f)
                  (Nat.add(c1, Nat.add(1n, c2)), (f3, (o3, ($TR1, (ms, ($LG1, (E, $B4)))))))

def WIN_PART.c($PW, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool}, +he: {eof == False{} : Bool}, $R1P,
    r: Sigma<&1, &1, {$KN == $RN : Nat}, e => {U64.is_zero($L2) == False{} : Bool}>) -> WPR(T, f, o, fd, m, left, t, pad, src, n, x, v, w, fds, D, $MW):
  match r:
    case (+ek, +ez):
      +eR = Equal.trans(Nat, $RN, U32.to_nat((n - t : U32)), $NT, Equal.cong(U32, Nat, z => U32.to_nat(z), $RM, (n - t : U32), ROOM_T(t, n, hlt)), Arr.BP.U.sub(n, t, $HNT))
      +eK = Equal.trans(Nat, $KN, $RN, $NT, ek, eR)
      +hk = KNZ($K, Equal.trans(Bool, Nat.is_eq($KN, 0n), Nat.is_eq($NT, 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), $KN, $NT, eK), RL35.SNZ($TN, $NN, Nt.u.lt(t, n, hlt))))
      +eA = Equal.trans(Nat, Nat.add($TN, $KN), Nat.add($TN, $NT), $NN, Equal.cong(Nat, Nat, z => Nat.add($TN, z), $KN, $NT, eK), ADDSUB($TN, $NN, $HNT))
      +hb = Nt.lt.sub(Nat.add($TN, $KN), $NN, $UP, eA, Nt.u.val(n))
      +et = Nt.uinj($T2, n, Equal.trans(Nat, U32.to_nat($T2), Nat.add($TN, $KN), $NN, Arr.BP.U.add(t, $K, hb), eA))
      +e1w = $E1W
      +e2w = $E2W
      WIN_PART.d($AW, hlt, he, c1, f2, o2, e1w, e2w, b1, et, ez, RL35.READY(f2, o2, $WD2, $A, src, x, v, $PS2, $MW1, $HZ2))

def WIN_PART.a($PW, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt($RN, $LN) == True{} : Bool}, +he: {eof == False{} : Bool},
    r: RL35.RDY(f, o, $WD0, $A, src, x, v, $PS0, $MW)) -> WPR(T, f, o, fd, m, left, t, pad, src, n, x, v, w, fds, D, $MW):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  WIN_PART.c($AW, hz, hlt, he, $R1A, RL35.TK_PART(left, $RM, hRL, Arr.BP.lt.succ.flip($RN, $LN, Nt.lt.succ($RN, $LN, hRL))))

def WIN_PART($PW, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt($RN, $LN) == True{} : Bool}, +he: {eof == False{} : Bool}) -> WPR(T, f, o, fd, m, left, t, pad, src, n, x, v, w, fds, D, $MW):
  WIN_PART.a($AW, hz, hlt, hRL, he, RL35.READY(f, o, $WD0, $A, src, x, v, $PS0, $MW, RL29.KZF(f, o, 2n, hL)))

# 0 < left <= room: all written, then the member done
# ---------------------------------------------------

def WAR(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, $HDP, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +D: List<&2, U32>, $MWP) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, $MH, left, t, pad}, $A, src}, x, v), mwd(w, fds, $FD, D, $MW)))
      == Tar.m_turn(Tar.pl_go(f3, o3, $HDN, x, v), Tar.Mw{Tar.OqM{}, RL6.fmc($PS2, $FD, $CH, uid, gid, mode, mtime, ns), inp, out, th, tr2, ms2, log2}) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>>>

def WIN_ALL.d($PA, $D1P, +ez: {U64.is_zero($L2) == True{} : Bool},
    r: RL35.RDY(f2, o2, $WD2, $A, src, x, v, $PS2, $MW1)) -> WAR(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, w, fds, D, $MW):
  match r:
    case (+c2, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e3, +b3):
                  +e4 = RL34.DT_DONE(f3, o3, fd, $HDA, $L2, $T2, pad, $A, src, n, eof, x, v, $PS2, $MW1, hw, ez)
                  +E = COMP4(c1, 1n, c2, 2n, $S0, $S1W, $S2, $S3, $SFA, MS4(c1, 1n, c2, 2n, $S0), e1w, e2w, e3, e4)
                  (Nat.add(c1, Nat.add(1n, Nat.add(c2, 2n))), (f3, (o3, (RL34.dtr($PS2, $FD, $CH, uid, gid, mode, mtime, ns, $TR1), (RL34.dms($PS2, $FD, $CH, uid, gid, mode, mtime, ns, ms), (RL34.dlog($FD, $CH, uid, gid, mode, mtime, ns, $LG1), (E, $B4)))))))

def WIN_ALL.c($PA, +hz: {U64.is_zero(left) == False{} : Bool}, +hle: {Nat.is_lt($LN, 1n+$RN) == True{} : Bool}, $R1P,
    r: Sigma<&1, &1, {$KN == $LN : Nat}, e => {U64.is_zero($L2) == True{} : Bool}>) -> WAR(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, w, fds, D, $MW):
  match r:
    case (+ek, +ez):
      +hk = KNZ($K, Equal.trans(Bool, Nat.is_eq($KN, 0n), Nat.is_eq($LN, 0n), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), $KN, $LN, ek), ZN(left, hz)))
      +hb = Nt.le.lt(Nat.add($TN, $KN), Nat.add($TN, $RN), $UP, Nt.add.le.r($TN, $KN, $RN, Nt.le.rw($KN, $LN, $RN, ek, hle)), RB(t, n))
      +e1w = $E1W
      +e2w = $E2W
      WIN_ALL.d($AA, c1, f2, o2, e1w, e2w, b1, ez, RL35.READY(f2, o2, $WD2, $A, src, x, v, $PS2, $MW1, $HZ2))

def WIN_ALL.a($PA, +hz: {U64.is_zero(left) == False{} : Bool}, +hle: {Nat.is_lt($LN, 1n+$RN) == True{} : Bool},
    r: RL35.RDY(f, o, Tar.WData{fd, $MH, left, t, pad}, $A, src, x, v, $PS0, $MW)) -> WAR(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, w, fds, D, $MW):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +b1):
                  WIN_ALL.c($AA, hz, hle, $R1A, RL35.TK_ALL(left, $RM, hle))

def WIN_ALL($PA, +hz: {U64.is_zero(left) == False{} : Bool}, +hle: {Nat.is_lt($LN, 1n+$RN) == True{} : Bool}) -> WAR(T, f, o, fd, $HDA, left, t, pad, src, n, x, v, w, fds, D, $MW):
  WIN_ALL.a($AA, hz, hle, RL35.READY(f, o, Tar.WData{fd, $MH, left, t, pad}, $A, src, x, v, $PS0, $MW, RL29.KZF(f, o, 2n, hL)))
'''

def expand_all(t):
    # expand macros, but WIN_ALL bodies/heads see WData with $MH
    lines = []
    cur = None
    for l in t.split('\n'):
        if l.startswith('def '):
            cur = l[4:].split('(')[0]
        e = sub(l)
        if cur and cur.startswith('WIN_ALL'):
            e = e.replace('Tar.WData{fd, m, ', 'Tar.WData{fd, RL34.mh(%s), ' % M['HDA'])
            e = e.replace('RL34.DT_WRITE(T, f2, o2, fd, m, ', 'RL34.DT_WRITE(T, f2, o2, fd, RL34.mh(%s), ' % M['HDA'])
        lines.append(e)
    return '\n'.join(lines)

sys.stdout.write("# GENERATED by proof/gen_rl36.py (python3 proof/gen_rl36.py > proof/rl36.bend)\n" + expand_all(T))
