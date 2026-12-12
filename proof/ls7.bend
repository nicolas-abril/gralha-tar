# tar t (run_list), part 7: the member data loop over the standard input
# under OqY, one window and its refill at run level: rl44's twin.
#   PART_IN_Y:  room < left, the input not at its end: the room written
#               (ls6 WIN_PART_Y: the log head's data grows by wb(T, t, K)),
#               then the refill answered (rl47 STEP18q at OqY{k}): the
#               walk looks at rl44's look (the model window ntv).
#   EMPTY_IN_Y: no room (t >= n), not at the end: the refill alone (ls6
#               WIN_EMPTY_Y, then STEP18q); the Mw unchanged.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl36.bend as RL36
import ./rl44.bend as RL44
import ./rl47.bend as RL47
import ./ce3.bend as CE3
import ./ls6.bend as L6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# Room < left: write the room, refill
# -----------------------------------

def PRT_Y(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), L6.mwl(k, ps, E, L, D, inp, out, th, tr, ms))) == Tar.m_turn(RL44.look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, n, base, path, x, v, inp), L6.mwl(k, ps, E, L, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr, ms)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>

def PART_IN_Y.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    r: L6.WPR_Y(T, f, o, fd, m, left, t, pad, Tar.CIn{n, base, False{}, path}, n, x, v, E, L, D, k, ps, inp, out, th, tr, ms))
    -> PRT_Y(T, f, o, fd, m, left, t, pad, n, base, path, x, v, k, ps, E, L, D, inp, out, th, tr, ms):
  match r:
    case (+C, r1):
      match r1:
        case (+f3, r2):
          match r2:
            case (+o3, r3):
              match r3:
                case (+e, +hl):
                  +e2 = RL47.STEP18q(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, h, n, base, False{}, path, x, v, Tar.OqY{k}, ps, inp, out, th, tr, ms, Con{Tar.xe_data(E, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))))), L}, hN)
                  (Nat.add(C, 1n), (f3, (o3, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), L6.mwl(k, ps, E, L, D, inp, out, th, tr, ms)), Tar.m_turn(Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, x, v), x, v), L6.mwl(k, ps, E, L, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr, ms)), Tar.m_turn(RL44.look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, n, base, path, x, v, inp), L6.mwl(k, ps, E, L, List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr, ms)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), L6.mwl(k, ps, E, L, D, inp, out, th, tr, ms))), e, e2), hl))))

def PART_IN_Y(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +E: Fs.Xe, +L: List<&2, Fs.Xe>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), U64.to_nat(left)) == True{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> PRT_Y(T, f, o, fd, m, left, t, pad, n, base, path, x, v, k, ps, E, L, D, inp, out, th, tr, ms):
  PART_IN_Y.a(T, h, f, o, fd, m, left, t, pad, n, base, path, x, v, k, ps, E, L, D, inp, out, th, tr, ms, hN,
    L6.WIN_PART_Y(T, f, o, fd, m, left, t, pad, Tar.CIn{n, base, False{}, path}, n, False{}, x, v, E, L, D, k, ps, inp, out, th, tr, ms, {==}, hL, hz, hlt, hRL, {==}))

# No room: the refill alone
# -------------------------

def ERT_Y(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log))) == Tar.m_turn(RL44.look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, n, base, path, x, v, inp), CE3.mwy(k, ps, inp, out, th, tr, ms, log)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def EMPTY_IN_Y.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    r: L6.WER_Y(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, x, v, k, ps, inp, out, th, tr, ms, log))
    -> ERT_Y(T, f, o, fd, m, left, t, pad, n, base, path, x, v, k, ps, inp, out, th, tr, ms, log):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +hl):
                  +e2 = RL47.STEP18q(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, h, n, base, False{}, path, x, v, Tar.OqY{k}, ps, inp, out, th, tr, ms, log, hN)
                  (Nat.add(C, 1n), (f2, (o2, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, Tar.WData{fd, m, left, t, pad}, t, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, x, v), x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(RL44.look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, n, base, path, x, v, inp), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), CE3.mwy(k, ps, inp, out, th, tr, ms, log))), e, e2), hl))))

def EMPTY_IN_Y(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> ERT_Y(T, f, o, fd, m, left, t, pad, n, base, path, x, v, k, ps, inp, out, th, tr, ms, log):
  EMPTY_IN_Y.a(T, h, f, o, fd, m, left, t, pad, n, base, path, x, v, k, ps, inp, out, th, tr, ms, log, hN,
    L6.WIN_EMPTY_Y(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, n, False{}, x, v, k, ps, inp, out, th, tr, ms, log, {==}, hL, hz, hlt, {==}))
