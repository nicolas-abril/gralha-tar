# bridge-real, layer 44: the member data loop over the standard input, one
# window and its refill at run level. Oracle-free.
#   PART_IN: a look at WData{fd, m, left, t, pad} over toArr(T) with room <
#            left and the input not at its end: the window's room is written
#            (rl36 WIN_PART), then the refill is answered (rl43 STEP18): the
#            walk looks at the shifted want over the model window ntv, D grown
#            by wb(T, t, K), K = clamp(left, room_at(t, n)).
#   EMPTY_IN: no room (t >= n), the input not at its end: the refill alone
#            (rl36 WIN_EMPTY, then STEP18).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl36.bend as RL36
import ./rl43.bend as RL43
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# the look after the refill (CIn, the cap wcap())
def look(f: Nat, +o: U64.U64, W: Tar.Want, +s: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +inp: List<&2, U32>) -> Tar.Go:
  Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(W, RL43.ssv(s, n)), Arr.AR.toArr(RL43.ntv(18n, Tar.wcap(), T, inp, base, s, n)),
    Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v)

# Room < left: write the room, refill
# -----------------------------------

def PRT(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), RL36.mwd(w, fds, U32.to_nat(fd), D, inp, out, th, tr, ms, log)))
      == Tar.m_turn(look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, n, base, path, x, v, inp),
           RL36.mwd(w, fds, U32.to_nat(fd), List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr2, ms2, log2)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>>>

def PART_IN.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    r: RL36.WPR(T, f, o, fd, m, left, t, pad, Tar.CIn{n, base, False{}, path}, n, x, v, w, fds, D, inp, out, th, tr, ms, log))
    -> PRT(T, f, o, fd, m, left, t, pad, n, base, path, x, v, w, fds, D, inp, out, th, tr, ms, log):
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
                              +ps2 = M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), D2))
                              +e2 = RL43.STEP18(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, T, h, n, base, False{}, path, x, v, ps2, inp, out, th, tr2, ms2, log2, hN)
                              (Nat.add(C, 1n), (f3, (o3, (tr2, (ms2, (log2, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), RL36.mwd(w, fds, U32.to_nat(fd), D, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, x, v), x, v), RL36.mwd(w, fds, U32.to_nat(fd), D2, inp, out, th, tr2, ms2, log2)), Tar.m_turn(look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, T, n, base, path, x, v, inp), RL36.mwd(w, fds, U32.to_nat(fd), D2, inp, out, th, tr2, ms2, log2)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), RL36.mwd(w, fds, U32.to_nat(fd), D, inp, out, th, tr, ms, log))), e, e2), hl)))))))

def PART_IN(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u: U32, +g: U32, +data: List<&2, U32>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u, g}, data} : Fs.Node},
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), U64.to_nat(left)) == True{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> PRT(T, f, o, fd, m, left, t, pad, n, base, path, x, v, w, fds, D, inp, out, th, tr, ms, log):
  PART_IN.a(T, h, f, o, fd, m, left, t, pad, n, base, path, x, v, w, fds, D, inp, out, th, tr, ms, log, hN,
    RL36.WIN_PART(T, f, o, fd, m, left, t, pad, Tar.CIn{n, base, False{}, path}, n, False{}, x, v, w, fds, i, md, t0, x0, u, g, data, D, inp, out, th, tr, ms, log, {==}, hf, hn, hL, hz, hlt, hRL, {==}))

# No room: the refill alone
# -------------------------

def ERT(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
      == Tar.m_turn(look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, n, base, path, x, v, inp), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def EMPTY_IN.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool},
    r: RL36.WER(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, x, v, ps, inp, out, th, tr, ms, log))
    -> ERT(T, f, o, fd, m, left, t, pad, n, base, path, x, v, ps, inp, out, th, tr, ms, log):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +hl):
                  +e2 = RL43.STEP18(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, h, n, base, False{}, path, x, v, ps, inp, out, th, tr, ms, log, hN)
                  (Nat.add(C, 1n), (f2, (o2, (RL36.COMP(C, 1n,
                    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, Tar.WData{fd, m, left, t, pad}, t, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    Tar.m_turn(look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, n, base, path, x, v, inp), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})),
                    e, e2), hl))))

def EMPTY_IN(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> ERT(T, f, o, fd, m, left, t, pad, n, base, path, x, v, ps, inp, out, th, tr, ms, log):
  EMPTY_IN.a(T, h, f, o, fd, m, left, t, pad, n, base, path, x, v, ps, inp, out, th, tr, ms, log, hN,
    RL36.WIN_EMPTY(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CIn{n, base, False{}, path}, n, False{}, x, v, ps, inp, out, th, tr, ms, log, {==}, hL, hz, hlt, {==}))
