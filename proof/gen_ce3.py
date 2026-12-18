#!/usr/bin/env python3
# python3 proof/gen_ce3.py > proof/ce3.bend
# Expands $NAME macros ("$def NAME = text" lines, scoped to the def they
# are in), as gen_rl34.py: Type-valued terms (Mt, Mw, Go) cannot be locals.
import re, sys
T = r'''# tar_entries, list half: the data phase of tar t's run (OqY: every fs
# call accepted, run_list's log), the twins of rl33/rl34's OqM steps. Same
# walk, same looks; only the machine's answers and state differ: an OqY
# write answers AWr{a, 0} and appends the bytes to the latest log entry
# (log_write), QFMeta/QClose answer ANum{0}, nothing else changes (the
# descriptor counter n moves on opens only).
#   MQW_Y / DW1_Y:   one write step (rl33 MQW / DW1); DW1_S: J steps after.
#   DT_WRITE_Y:      left != 0, take != 0: 1 step to WData{left - take,
#                    t + take}, the log's head entry grows by wb(T, t, take).
#   DT_DONE_Y:       left == 0: QFMeta, QClose, 2 steps to WHead{t + pad};
#                    the Mw is unchanged.
#   PARK_Y:          fuel 0: the yield, 1 step to fuel xinner(o - 1).
#   (DT_REFILL, XNZ, FS, PLG of rl34 and rl35's arithmetic are Go-level or
#   Mw-generic: reused as they are.)
#   LW / XDA / LWW:  the log: a write appends to the head entry's data;
#                    two appends are one (xe_data of a ++ b).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl33.bend as RL33
import ./rl34.bend as RL34
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

# The log
# -------

def AA(a: List<&2, U32>, +b: List<&2, U32>, +c: List<&2, U32>) -> {List.append(&2, U32, List.append(&2, U32, a, b), c) == List.append(&2, U32, a, List.append(&2, U32, b, c)) : List<&2, U32>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, List.append(&2, U32, List.append(&2, U32, t, b), c), List.append(&2, U32, t, List.append(&2, U32, b, c)), AA(t, b, c))

# a write appends to the latest entry
def LW(+x: Fs.Xe, +t: List<&2, Fs.Xe>, +fd: Nat, +L: List<&2, U32>) -> {Tar.log_write(Con{x, t}, Ft.QWrite{fd, L}) == Con{Tar.xe_data(x, L), t} : List<&2, Fs.Xe>}:
  {==}

# two appends are one
def XDA(x: Fs.Xe, +A: List<&2, U32>, +B: List<&2, U32>) -> {Tar.xe_data(Tar.xe_data(x, A), B) == Tar.xe_data(x, List.append(&2, U32, A, B)) : Fs.Xe}:
  match x:
    case Fs.Xe{e, +u, +g}:
      match e:
        case Fs.Ent{+p, k}:
          match k:
            case Fs.EReg{+m, d}:
              Equal.cong(List<&2, U32>, Fs.Xe, z => Fs.Xe{Fs.Ent{p, Fs.EReg{m, z}}, u, g}, List.append(&2, U32, List.append(&2, U32, d, A), B), List.append(&2, U32, d, List.append(&2, U32, A, B)), AA(d, A, B))
            case Fs.EDir{+m}:
              {==}
            case Fs.ESym{+m, +tg}:
              {==}
            case Fs.EFifo{+m}:
              {==}
            case Fs.EDev{+m, +bk, +xx, +yy}:
              {==}
            case Fs.ELink{+q}:
              {==}

# an entry with no data yet, given its data: d appended to []
def XD0(+p: String, +m: Fs.Meta, +u: String, +g: String, +d: List<&2, U32>) -> {Tar.xe_data(Fs.Xe{Fs.Ent{p, Fs.EReg{m, []}}, u, g}, d) == Fs.Xe{Fs.Ent{p, Fs.EReg{m, d}}, u, g} : Fs.Xe}:
  {==}

# One write (rl33's, answered by OqY)
# -----------------------------------

def mwy(+k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqY{k}, ps, inp, out, th, tr, ms, log}

def MQW_Y(-a: Array<U32>, +k: U32, +fdn: Nat, +L: List<&2, U32>, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_q(Tar.FqWrite{Ft.QWrite{fdn, L}, a}, Tar.OqY{k}, ps, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AWr{a, 0}, mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{fdn, L})), False{}} : Tar.Mr}:
  {==}

# DW1_S: J more steps after (an xg4 SE piece: the gzip walk's and wk9's)
def DW1_S(+T: Arr.D.BT, +fd: U32, +t: U32, +take: U32, -W: Tar.Want, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +J: Nat)
    -> {Tar.m_steps(1n+J, Tar.m_turn(Tar.Go{Tar.QWrite{fd, Arr.AR.toArr(T), t, take}, Tar.SOArr{W, src, f, o, x, v}}, mwy(k, ps, inp, out, th, tr, ms, log)))
        == Tar.m_steps(J, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, Arr.AR.toArr(T), src}, x, v), mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{U32.to_nat(fd), RL33.wb(T, t, take)})))) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +fdn = U32.to_nat(fd)
  +L = RL33.wb(T, t, take)
$def RHS = Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{fdn, L})))
  %Equal.sym(Tar.Fq, Tar.fs_rq(Tar.QWrite{fd, A, t, take}), Tar.FqWrite{Ft.QWrite{fdn, L}, A}, RL33.FQW(T, fd, t, take, hb)) : {Tar.m_steps(1n+J, Tar.Mt{Tar.SOArr{W, src, f, o, x, v}, Tar.m_q(_, Tar.OqY{k}, ps, inp, out, th, tr, ms, log)}) == Tar.m_steps(J, $RHS) : Tar.Mt}
  {==}

def DW1_Y(+T: Arr.D.BT, +fd: U32, +t: U32, +take: U32, -W: Tar.Want, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, Arr.AR.toArr(T), t, take}, Tar.SOArr{W, src, f, o, x, v}}, mwy(k, ps, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, Arr.AR.toArr(T), src}, x, v), mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{U32.to_nat(fd), RL33.wb(T, t, take)}))) : Tar.Mt}:
  DW1_S(T, fd, t, take, W, src, f, o, x, v, k, ps, inp, out, th, tr, ms, log, hb, 0n)

# The data phase's looks (rl34's, answered by OqY)
# ------------------------------------------------

def DT_WRITE_Y(+T: Arr.D.BT, +p: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == False{} : Bool},
    +hk: {U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0) == False{} : Bool},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(U64.clamp(left, Tar.room_at(t, n)))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), src}, x, v), mwy(k, ps, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), (t + U64.clamp(left, Tar.room_at(t, n)) : U32), pad}, Arr.AR.toArr(T), src}, x, v),
             mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{U32.to_nat(fd), RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))}))) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +K = U64.clamp(left, Tar.room_at(t, n))
$def RHS = Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, A, src}, x, v), mwy(k, ps, inp, out, th, tr, ms, Tar.log_write(log, Ft.QWrite{U32.to_nat(fd), RL33.wb(T, t, K)})))
$def MW = mwy(k, ps, inp, out, th, tr, ms, log)
$def WD = Tar.WData{fd, m, left, t, pad}
$def G = Tar.Go{Tar.QWrite{fd, A, t, K}, Tar.SOArr{Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v}}
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.win_go(_, $WD, A, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Bool, U64.is_zero(left), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(_, U32.is_eq(K, 0), eof, fd, m, left, K, t, pad, A, src, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Bool, U32.is_eq(K, 0), False{}, hk) : {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(False{}, _, eof, fd, m, left, K, t, pad, A, src, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Tar.Go, Tar.pl_go(p, o, Tar.AcGo{$G}, x, v), $G, RL34.PLG(p, o, $G, x, v)) : {Tar.m_steps(1n, Tar.m_turn(_, $MW)) == $RHS : Tar.Mt}
  DW1_Y(T, fd, t, K, Tar.WData{fd, m, U64.sub_u32(left, K), (t + K : U32), pad}, src, p, o, x, v, k, ps, inp, out, th, tr, ms, log, hb)

def DT_DONE_Y(+p: Nat, +o: U64.U64, +fd: U32,
    +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +left: U64.U64, +t: U32, +pad: U32, -a: Array<U32>, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, +v: Bool,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(left) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcWin{Tar.WData{fd, RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), left, t, pad}, a, src}, x, v), mwy(k, ps, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), mwy(k, ps, inp, out, th, tr, ms, log)) : Tar.Mt}:
  +M0 = RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)
$def MW = mwy(k, ps, inp, out, th, tr, ms, log)
$def RHS = Tar.m_turn(Tar.pl_go(p, o, Tar.AcWin{Tar.WHead{(t + pad : U32)}, a, src}, x, v), $MW)
$def WD = Tar.WData{fd, M0, left, t, pad}
$def G = Tar.x_fmeta(fd, M0, Tar.WHead{(t + pad : U32)}, a, src, p, o, x, v)
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(p, o, Tar.win_go(_, $WD, a, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Bool, U64.is_zero(left), True{}, hz) : {Tar.m_steps(2n, Tar.m_turn(Tar.pl_go(p, o, Tar.dt_go(_, U32.is_eq(U64.clamp(left, Tar.room_at(t, n)), 0), eof, fd, M0, left, U64.clamp(left, Tar.room_at(t, n)), t, pad, a, src, p, o, x, v), x, v), $MW)) == $RHS : Tar.Mt}
  %Equal.sym(Tar.Go, Tar.pl_go(p, o, Tar.AcGo{$G}, x, v), $G, RL34.PLG(p, o, $G, x, v)) : {Tar.m_steps(2n, Tar.m_turn(_, $MW)) == $RHS : Tar.Mt}
  {==}

def PARK_Y(+o: U64.U64, -W: Tar.Want, -a: Array<U32>, -src: Tar.Src, +x: Tar.Xs, +v: Bool,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {U64.is_zero(o) == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcWin{W, a, src}, x, v), mwy(k, ps, inp, out, th, tr, ms, log)))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{W, a, src}, x, v), mwy(k, ps, inp, out, th, tr, ms, log)) : Tar.Mt}:
$def MW = mwy(k, ps, inp, out, th, tr, ms, log)
$def RHS = Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcWin{W, a, src}, x, v), $MW)
  %Equal.sym(Bool, U64.is_zero(o), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.park_win(_, o, W, a, src, x, v), $MW)) == $RHS : Tar.Mt}
  {==}
'''
def expand(t):
    out = []
    env = {}
    for l in t.split('\n'):
        if l.startswith('def '):
            env = {}
        s = l.strip()
        if s.startswith('$def '):
            name, val = s[5:].split(' = ', 1)
            env[name] = sub(val, env)
            continue
        out.append(sub(l, env))
    return '\n'.join(out)
def sub(s, env):
    for _ in range(10):
        s2 = re.sub(r'\$([A-Za-z0-9_]+)', lambda m: env[m.group(1)], s)
        if s2 == s:
            break
        s = s2
    return s
sys.stdout.write("# GENERATED by proof/gen_ce3.py (python3 proof/gen_ce3.py > proof/ce3.bend)\n" + expand(T))
