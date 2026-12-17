# tar t (run_list) of an archive FILE, part 7: the member data loop over
# the file (CFile) under OqY, one window and its refill at run level: ls7's
# twin (xf4's refill: the file window re-read from base + s, xf2 STEP18F at
# OqY{k}; the archive's bytes inp == B (hI), the read whole (hR)).
#   PART_FILE_Y:  room < left, the file not at its end (xf4 eof False):
#                 the room written (ls6 WIN_PART_Y: the log head's data grows
#                 by wb(T, t, K)), then the refill: xf4's look.
#   EMPTY_FILE_Y: no room (t >= n), not at the end: the refill alone (ls6
#                 WIN_EMPTY_Y, then STEP18F); the Mw unchanged.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl36.bend as RL36
import ./xf2.bend as XF2
import ./xf4.bend as XF4
import ./ce3.bend as CE3
import ./ls6.bend as L6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# Room < left: write the room, refill
# -----------------------------------

def PRT_FY(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +B: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), L6.mwl(k, ps, E, L, D, inp, out, th, tr, ms))) == Tar.m_turn(XF4.look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, base, sz, path, x, v, B), L6.mwl(k, ps, E, L, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr, ms)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>

def PART_FILE_Y.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, n), 0), XF2.kf(Tar.wcap(), sz, base, n)) == True{} : Bool},
    r: L6.WPR_Y(T, f, o, fd, m, left, t, pad, Tar.CFile{n, base, sz, path}, n, x, v, E, L, D, k, ps, inp, out, th, tr, ms))
    -> PRT_FY(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, k, ps, E, L, D, inp, out, th, tr, ms, B):
  match r:
    case (+C, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e, +hl):
                  +e2 = XF2.STEP18F(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, h, n, base, sz, path, x, v, Tar.OqY{k}, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))))), L}, B, hI, hR)
                  (Nat.add(C, 1n), (f3, (o3, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), L6.mwl(k, ps, E, L, D, inp, out, th, tr, ms)), Tar.m_turn(Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v), x, v), L6.mwl(k, ps, E, L, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr, ms)), Tar.m_turn(XF4.look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, base, sz, path, x, v, B), L6.mwl(k, ps, E, L, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr, ms)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), L6.mwl(k, ps, E, L, D, inp, out, th, tr, ms))), e, e2), hl))))

def PART_FILE_Y(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), U64.to_nat(left)) == True{} : Bool}, +hE: {XF4.eof(sz, base, n) == False{} : Bool}, +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, n), 0), XF2.kf(Tar.wcap(), sz, base, n)) == True{} : Bool})
    -> PRT_FY(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, k, ps, E, L, D, inp, out, th, tr, ms, B):
  PART_FILE_Y.a(T, h, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, k, ps, E, L, D, inp, out, th, tr, ms, B, hI, hR,
    L6.WIN_PART_Y(T, f, o, fd, m, left, t, pad, Tar.CFile{n, base, sz, path}, n, XF4.eof(sz, base, n), x, v, E, L, D, k, ps, inp, out, th, tr, ms, {==}, hL, hz, hlt, hRL, hE))

# No room: the refill alone
# -------------------------

def ERT_FY(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log))) == Tar.m_turn(XF4.look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, base, sz, path, x, v, B), CE3.mwy(k, ps, inp, out, th, tr, ms, log)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def EMPTY_FILE_Y.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, t), 0), XF2.kf(Tar.wcap(), sz, base, t)) == True{} : Bool},
    r: L6.WER_Y(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v, k, ps, inp, out, th, tr, ms, log))
    -> ERT_FY(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, k, ps, inp, out, th, tr, ms, log, B):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +hl):
                  +e2 = XF2.STEP18F(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, h, n, base, sz, path, x, v, Tar.OqY{k}, ps, inp, out, th, tr, ms, log, B, hI, hR)
                  (Nat.add(C, 1n), (f2, (o2, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, Tar.WData{fd, m, left, t, pad}, t, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v), x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(XF4.look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, base, sz, path, x, v, B), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log))), e, e2), hl))))

def EMPTY_FILE_Y(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == False{} : Bool}, +hE: {XF4.eof(sz, base, n) == False{} : Bool}, +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, t), 0), XF2.kf(Tar.wcap(), sz, base, t)) == True{} : Bool})
    -> ERT_FY(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, k, ps, inp, out, th, tr, ms, log, B):
  EMPTY_FILE_Y.a(T, h, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, k, ps, inp, out, th, tr, ms, log, B, hI, hR,
    L6.WIN_EMPTY_Y(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, n, XF4.eof(sz, base, n), x, v, k, ps, inp, out, th, tr, ms, log, {==}, hL, hz, hlt, hE))
