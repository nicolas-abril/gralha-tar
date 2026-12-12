# bridge-xfile, layer 4: the member data loop over a file (tar x's CFile
# source), one window and its refill at run level: rl44's twin. Oracle-free;
# the file's bytes B are a parameter, tied to the world the refill is
# answered in by hF (the world after the member's writes so far: the
# extraction writes other nodes, so the file F stays B -- EXT's frame).
#   PART_FILE:  a look at WData{fd, m, left, t, pad} over toArr(T) with room <
#               left and the file not at its end (src_win's flag size - base
#               <= n False): the window's room is written (rl36 WIN_PART), then
#               the refill is answered (xf2 STEP18F): the walk looks at the
#               shifted want over the model window ntf, D grown by wb(T, t, K),
#               K = clamp(left, room_at(t, n)).
#   EMPTY_FILE: no room (t >= n), the file not at its end: the refill alone
#               (rl36 WIN_EMPTY, then STEP18F).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl36.bend as RL36
import ./xf2.bend as XF2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# the look after the refill (CFile, the cap wcap())
def look(f: Nat, +o: U64.U64, W: Tar.Want, +s: U32, +T: Arr.D.BT, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool, +B: List<&2, U32>) -> Tar.Go:
  Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(W, XF2.ssf(sz, base, s)), Arr.AR.toArr(XF2.ntf(18n, Tar.wcap(), T, B, sz, base, s)),
    Tar.CFile{XF2.kf(Tar.wcap(), sz, base, s), XF2.b2f(sz, base, s), sz, path}}, x, v)

# the file's eof flag at a window
def eof(+sz: U64.U64, +base: U64.U64, +n: U32) -> Bool:
  U64.le(U64.sub(sz, base), U64.from_u32(n))

# Room < left: write the room, refill
# -----------------------------------

def PRT(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), RL36.mwd(w, fds, U32.to_nat(fd), D, inp, out, th, tr, ms, log)))
      == Tar.m_turn(look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, U64.clamp(left, Tar.room_at(t, n))), n, pad}, n, T, base, sz, path, x, v, B),
           RL36.mwd(w, fds, U32.to_nat(fd), List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n)))), inp, out, th, tr2, ms2, log2)) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f3, o3)) == True{} : Bool}>>>>>>>

def PART_FILE.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))))))), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    r: RL36.WPR(T, f, o, fd, m, left, t, pad, Tar.CFile{n, base, sz, path}, n, x, v, w, fds, D, inp, out, th, tr, ms, log))
    -> PRT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, w, fds, D, inp, out, th, tr, ms, log, B):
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
                              +e2 = XF2.STEP18F(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, T, h, n, base, sz, path, x, v, Tar.OqM{}, ps2, inp, out, th, tr2, ms2, log2, B, hF)
                              (Nat.add(C, 1n), (f3, (o3, (tr2, (ms2, (log2, (RL36.COMP(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), RL36.mwd(w, fds, U32.to_nat(fd), D, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.pl_go(f3, o3, Tar.refill(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v), x, v), RL36.mwd(w, fds, U32.to_nat(fd), D2, inp, out, th, tr2, ms2, log2)), Tar.m_turn(look(f3, o3, Tar.WData{fd, m, U64.sub_u32(left, K), n, pad}, n, T, base, sz, path, x, v, B), RL36.mwd(w, fds, U32.to_nat(fd), D2, inp, out, th, tr2, ms2, log2)), RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), RL36.mwd(w, fds, U32.to_nat(fd), D, inp, out, th, tr, ms, log))), e, e2), hl)))))))

def PART_FILE(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u: U32, +g: U32, +data: List<&2, U32>, +D: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u, g}, data} : Fs.Node},
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == True{} : Bool},
    +hRL: {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), U64.to_nat(left)) == True{} : Bool},
    +hE: {eof(sz, base, n) == False{} : Bool},
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), List.append(&2, U32, D, RL33.wb(T, t, U64.clamp(left, Tar.room_at(t, n))))))), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>})
    -> PRT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, w, fds, D, inp, out, th, tr, ms, log, B):
  PART_FILE.a(T, h, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, w, fds, D, inp, out, th, tr, ms, log, B, hF,
    RL36.WIN_PART(T, f, o, fd, m, left, t, pad, Tar.CFile{n, base, sz, path}, n, eof(sz, base, n), x, v, w, fds, i, md, t0, x0, u, g, data, D, inp, out, th, tr, ms, log, {==}, hf, hn, hL, hz, hlt, hRL, hE))

# No room: the refill alone
# -------------------------

def ERT(+T: Arr.D.BT, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
      == Tar.m_turn(look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, base, sz, path, x, v, B), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    e => {Nat.is_lt(RL29.lw(f, o), 5n+RL29.lw(f2, o2)) == True{} : Bool}>>>>

def EMPTY_FILE.a(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>},
    r: RL36.WER(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v, ps, inp, out, th, tr, ms, log))
    -> ERT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, ps, inp, out, th, tr, ms, log, B):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +hl):
                  +e2 = XF2.STEP18F(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, h, n, base, sz, path, x, v, Tar.OqM{}, ps, inp, out, th, tr, ms, log, B, hF)
                  (Nat.add(C, 1n), (f2, (o2, (RL36.COMP(C, 1n,
                    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    Tar.m_turn(Tar.pl_go(f2, o2, Tar.refill(f2, o2, Tar.WData{fd, m, left, t, pad}, t, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, x, v), x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    Tar.m_turn(look(f2, o2, Tar.WData{fd, m, left, t, pad}, t, T, base, sz, path, x, v, B), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    RL29.MS_ADD(C, 1n, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, m, left, t, pad}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})),
                    e, e2), hl))))

def EMPTY_FILE(+T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +f: Nat, +o: U64.U64, +fd: U32, +m: Hd.Mh, +left: U64.U64, +t: U32, +pad: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +path: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hL: {Nat.is_lt(2n, RL29.lw(f, o)) == True{} : Bool}, +hz: {U64.is_zero(left) == False{} : Bool}, +hlt: {U32.is_lt(t, n) == False{} : Bool},
    +hE: {eof(sz, base, n) == False{} : Bool},
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>})
    -> ERT(T, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, ps, inp, out, th, tr, ms, log, B):
  EMPTY_FILE.a(T, h, f, o, fd, m, left, t, pad, n, base, sz, path, x, v, ps, inp, out, th, tr, ms, log, B, hF,
    RL36.WIN_EMPTY(f, o, fd, m, left, t, pad, Arr.AR.toArr(T), Tar.CFile{n, base, sz, path}, n, eof(sz, base, n), x, v, ps, inp, out, th, tr, ms, log, {==}, hL, hz, hlt, hE))
