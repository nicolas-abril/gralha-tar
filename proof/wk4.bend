# walk kit, part 4: the member data loop over a file (tar's CFile source),
# one window and its refill at run level, at ANY sink s (wk0): xf4's
# PART_FILE / EMPTY_FILE proved once (wk2's twin for the file). The file's
# bytes B are a parameter, the archive's bytes the model reads (hI: inp ==
# B), and the refill's read is whole (hR, xf3 FULLR); xf2 STEP18F answers
# the refill at any oracle; xf4's look / eof name the result.
#   PART_FILE:  a look at WData{fd, m, left, t, pad} with room < left and the
#               file not at its end: wk1 WIN_PART, then STEP18F.
#   EMPTY_FILE: no room (t >= n), the file not at its end: wk1 WIN_EMPTY,
#               then STEP18F.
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
import ./wk0.bend as WK0
import ./wk1.bend as WK1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# Room < left: write the room, refill
# -----------------------------------

def PRT(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool,
    +s: WK0.Sk, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)))
      == Tar.m_turn(XF4.look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, base, sz, path, x, v, B),
           WK0.smw(s, fd, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr2, ms2, log2)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>>>

def PART_FILE.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool,
    +s: WK0.Sk, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, n), 0), XF2.kf(Tar.wcap(), sz, base, n)) == True{} : Bool},
    r: WK1.WPR(T, f, o, fd, m, left, t, pad, Tar.CFile{n, base, sz, path}, n, x, v, s, D, inp, out, th, tr, ms, log))
    -> PRT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, s, D, inp, out, th, tr, ms, log, B):
  match r:
    case (+C, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+tr2, r4):
                  match r4:
                    case (+ms2, r5):
                      match r5:
                        case (+log2, r6):
                          match r6:
                            case (+e, +hl):
                              +K = U64.clamp(left, Tar.room_at(t, n))
                              +D2 = List.append(&2, U32, D, RL33.wb(T, t, K))
                                                            +e2 = XF2.STEP18F(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, T, h, n, base, sz, path, x, v, WK0.sos(s), WK0.sps(s, fd, D2), inp, out, th, WK0.str(s, tr2), WK0.sms(s, ms2), WK0.slog(s, D2, log2), B, hI, hR)
                              (Nat.add(C, 1n), (f3, (o3, (tr2, (ms2, (log2, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v), x, v), WK0.smw(s, fd, D2, inp, out, th, tr2, ms2, log2)), Tar.m_turn(XF4.look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, T, base, sz, path, x, v, B), WK0.smw(s, fd, D2, inp, out, th, tr2, ms2, log2)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log))), e, e2), hl)))))))

def PART_FILE(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool,
    +s: WK0.Sk, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hd: {WK0.sfd(s, fd) == fd : U32},
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), U64.to_nat(left)) == True{} : Bool},
    +hE: {XF4.eof(sz, base, n) == False{} : Bool},
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, n), 0), XF2.kf(Tar.wcap(), sz, base, n)) == True{} : Bool})
    -> PRT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, s, D, inp, out, th, tr, ms, log, B):
  PART_FILE.a(T, h, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, s, D, inp, out, th, tr, ms, log, B, hI, hR,
    WK1.WIN_PART(T, f, o, fd, m, left, t, pad, Tar.CFile{n, base, sz, path}, n, XF4.eof(sz, base, n), x, v, s, D, inp, out, th, tr, ms, log, {==}, hd, hL, hz, hlt, hRL, hE))

# No room: the refill alone
# -------------------------

def ERT(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool,
    +s: WK0.Sk, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)))
      == Tar.m_turn(XF4.look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, base, sz, path, x, v, B), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def EMPTY_FILE.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool,
    +s: WK0.Sk, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, t), 0), XF2.kf(Tar.wcap(), sz, base, t)) == True{} : Bool},
    r: WK1.WER(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v, s, D, inp, out, th, tr, ms, log))
    -> ERT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, s, D, inp, out, th, tr, ms, log, B):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +hl):
                  +e2 = XF2.STEP18F(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, h, n, base, sz, path, x, v, WK0.sos(s), WK0.sps(s, fd, D), inp, out, th, WK0.str(s, tr), WK0.sms(s, ms), WK0.slog(s, D, log), B, hI, hR)
                  (Nat.add(C, 1n), (f2, (o2, (RL36.COMP(C, 1n,
                    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, Tar.WData{fd, m, left, t, pad}, t, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v), x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)),
                    Tar.m_turn(XF4.look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, base, sz, path, x, v, B), WK0.smw(s, fd, D, inp, out, th, tr, ms, log)),
                    RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), WK0.smw(s, fd, D, inp, out, th, tr, ms, log))),
                    e, e2), hl))))

def EMPTY_FILE(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: U32, +x: Tar.Xs, +v: Bool,
    +s: WK0.Sk, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +hE: {XF4.eof(sz, base, n) == False{} : Bool},
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, t), 0), XF2.kf(Tar.wcap(), sz, base, t)) == True{} : Bool})
    -> ERT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, s, D, inp, out, th, tr, ms, log, B):
  EMPTY_FILE.a(T, h, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, s, D, inp, out, th, tr, ms, log, B, hI, hR,
    WK1.WIN_EMPTY(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, n, XF4.eof(sz, base, n), x, v, s, D, inp, out, th, tr, ms, log, {==}, hL, hz, hlt, hE))
