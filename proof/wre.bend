# walk end: the archive's end at run level under OqY, for either plain
# source (wr Rs: the standard input or the archive file F holding AB).
#   END0 / END / ENDT / ENDR.a / ENDR: ls11's, over a wks Sr (the look at
#     WEnd at fuel 1 + f is x_fin: ls11 END0 on the standard input, xf26
#     END0F on the file; nothing deferred, the run stops, the Mw kept).
#   lend / ES5: the end chain's last part over rs (three moves of the run
#     from the first look to the look at WEnd, then ENDR).
#   ES4I .. ESPI: ls14's end step on the standard input (READY_Y -> ls14
#     HEADA -> READY_Y -> rl49 HENDM -> ES5): ESPI(e2z, inp, .., hI, h8, B)
#     : WR.ES(RsI{}, 512 + e2z, 8, B, ..).
#   ES4F .. ESPF: the same over the file (xf12 HEADF, xf12 TALF via TALG,
#     xf13 HENDMF; lookF's q keeps its eof field, lookF does not read it):
#     ESPF(e2z, F, AB, ip, inp, .., hS, h8, B) : WR.ES(RsF{F, AB, ip}, ..).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl48.bend as RL48
import ./rl49.bend as RL49
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ls1.bend as L1
import ./ls6.bend as L6
import ./ls11.bend as L11
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./wr.bend as WR
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ./lf12.bend as LF12
import ./lf13.bend as LF13
import ./xf4.bend as XF4
import ./xf12.bend as XF12
import ./xf13.bend as XF13
import ./xf26.bend as XF26
import ./ls14.bend as L14
import ./wks.bend as WKS
import ./wkr.bend as WKR

# The end at any plain source
# ----------------------------

# the look at WEnd at fuel 1 + f is x_fin (ls11 END0 / xf26 END0F)
def END0(f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +sr: WKS.Sr, +x: Tar.Xs, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), mw) == Tar.m_turn(Tar.x_fin(x, "", f, o), mw) : Tar.Mt}:
  match sr:
    case WKS.SrI{base, eof, ip}:
      L11.END0(f, o, T, n, base, eof, ip, x, mw)
    case WKS.SrF{base, sz, ip}:
      XF26.END0F(f, o, T, n, base, sz, ip, x, False{}, mw)

# the look at WEnd at fuel 1 + f: the run stops, the Mw kept
def END(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +sr: WKS.Sr, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>})
    -> L11.STT(k, ps, inp, out, th, tr, ms, log, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))):
  L11.END.a(Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
    Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), k, ps, inp, out, th, tr, ms, log,
    Equal.trans(Tar.Mt, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.x_fin(x, "", f, o), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
      END0(f, o, T, n, sr, x, CE3.mwy(k, ps, inp, out, th, tr, ms, log)), L11.FIN0(x, f, o, CE3.mwy(k, ps, inp, out, th, tr, ms, log), hx)),
    L11.STOPE(Tar.xs_is_bad(Tar.xs_no_defer(x)), k, ps, inp, out, th, tr, ms, log))

# from any fuel: ready first (ls6 READY_Y), then END
def ENDT(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +sr: WKS.Sr, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, c => L11.STT(k, ps, inp, out, th, tr, ms, log, Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))))>

def ENDR.a(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +sr: WKS.Sr, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>},
    r: L6.RDY_Y(f, o, Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n), x, False{}, k, ps, inp, out, th, tr, ms, log))
    -> ENDT(f, o, T, n, sr, x, k, ps, inp, out, th, tr, ms, log):
  match r:
    case (+c, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +b):
                  (c, L11.END.a(Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n)}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
                    k, ps, inp, out, th, tr, ms, log, e, END(f2, o2, T, n, sr, x, k, ps, inp, out, th, tr, ms, log, hx)))

def ENDR(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +sr: WKS.Sr, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>}, +hz: {RL28.kz(f, o) == False{} : Bool})
    -> ENDT(f, o, T, n, sr, x, k, ps, inp, out, th, tr, ms, log):
  ENDR.a(f, o, T, n, sr, x, k, ps, inp, out, th, tr, ms, log, hx, L6.READY_Y(f, o, Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(sr, n), x, False{}, k, ps, inp, out, th, tr, ms, log, hz))

# the look at WEnd
def lend(+rs: WR.Rs, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), WKS.ssrc(WKR.src(rs, base, eof), n)}, x, False{}), CE3.mwy(k, WR.ps(rs), inp, out, th, tr, mss, log))

def ES5(+rs: WR.Rs, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool, +c3: Nat, +f4: Nat, +o4: U64.U64,
    +e1: {Tar.m_steps(c1, WR.look(rs, L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == WR.look(rs, L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, WR.look(rs, L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == WR.look(rs, L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e3: {Tar.m_steps(c3, WR.look(rs, L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)) == WR.look(rs, L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +eH: {WR.look(rs, L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) == lend(rs, f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log) : Tar.Mt},
    en: ENDT(f4, o4, T2, n2, WKR.src(rs, base2, eof2), x, k, WR.ps(rs), inp, out, th, tr, mss, log))
    -> WR.RT(rs, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match en:
    case (+c5, s5):
      (Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), (k, L11.END.a(
        Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), WR.look(rs, L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
        Tar.m_steps(c5, lend(rs, f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
        k, WR.ps(rs), inp, out, th, tr, mss, log,
        Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), WR.look(rs, L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
          Tar.m_steps(Nat.add(C2, Nat.add(c3, c5)), WR.look(rs, L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
          Tar.m_steps(c5, lend(rs, f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
          L14.CH(c1, Nat.add(C2, Nat.add(c3, c5)), WR.look(rs, L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), WR.look(rs, L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), e1),
          Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C2, Nat.add(c3, c5)), WR.look(rs, L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
            Tar.m_steps(Nat.add(c3, c5), WR.look(rs, L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
            Tar.m_steps(c5, lend(rs, f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
            L14.CH(C2, Nat.add(c3, c5), WR.look(rs, L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), WR.look(rs, L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), e2),
            Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c3, c5), WR.look(rs, L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
              Tar.m_steps(c5, WR.look(rs, L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
              Tar.m_steps(c5, lend(rs, f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
              L14.CH(c3, c5, WR.look(rs, L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), WR.look(rs, L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), e3),
              Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(c5, y), WR.look(rs, L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), lend(rs, f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log), eH)))),
        s5)))

# The standard input
# ------------------

def ES4I(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    j2: RL48.SJ(T2, t2, n2, base2, eof2, inp, BL.zeros(Nat.add(512n, e2z))), r2: RL48.RDYH(eof2, t2, n2), +qt2: Nat, +eq2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f3, o2)) == True{} : Bool},
    r3: L6.RDY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match r3:
    case (+c3, r31):
      match r31:
        case (+f4, r32):
          match r32:
            case (+o4, r33):
              match r33:
                case (+e3, +d3):
                  +h2 = Nt.lt.le(RL29.lw(f3, o2), 5n, 2n+RL29.lw(1n+f4, o4), h5, Nt.lt.succ(RL29.lw(f3, o2), 2n+RL29.lw(1n+f4, o4), d3))
                  +hz = RL29.KZF(f4, o4, 0n, Nt.lt.succ(1n, RL29.lw(f4, o4), Nt.lt.k(1n, 1n, RL29.lw(f4, o4), h2)))
                  +eH = Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log)),
                    Tar.pl_go(1n+f4, o4, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}}, x, False{}),
                    Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}}, x, False{}),
                    RL49.HENDM(f4, o4, T2, t2, n2, base2, eof2, "/dev/stdin", x, False{}, inp, BL.zeros(Nat.add(512n, e2z)), BL.zeros(e2z), j2, r2, L14.ZA(512n, e2z), qt2, eq2))
                  ES5(WR.RsI{}, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, eof2, c3, f4, o4, e1, e2, e3, eH,
                    ENDR(f4, o4, T2, n2, WKR.src(WR.RsI{}, base2, eof2), x, k, WR.ps(WR.RsI{}), inp, out, th, tr, mss, log, L14.HX(x, hx), hz))

def ES3I(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    hd: L14.HDTA(f2, o2, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match hd:
    case (+C2, h1):
      match h1:
        case (+f3, h2):
          match h2:
            case (+T2, h3):
              match h3:
                case (+t2, h4):
                  match h4:
                    case (+n2, h5b):
                      match h5b:
                        case (+base2, h6):
                          match h6:
                            case (+eof2, h7):
                              match h7:
                                case (+e2, h8):
                                  match h8:
                                    case (j2, h9):
                                      match h9:
                                        case (r2, h10):
                                          match h10:
                                            case (a2, +d2):
                                              match a2:
                                                case (+qt2, +eq2):
                                                  +hle = Nt.add.le.l(f2, f3, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), d2)
                                                  +h5c = Nt.lt.le2(5n, RL29.lw(f2, o2), RL29.lw(f3, o2), h5, hle)
                                                  ES4I(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, eof2, e1, e2, j2, r2, qt2, eq2, hx, h5c,
                                                    L6.READY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log,
                                                      RL29.KZF(f3, o2, 0n, Nt.lt.succ(1n, RL29.lw(f3, o2), Nt.lt.k(4n, 1n, RL29.lw(f3, o2), h5c)))))

def ES2bI(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    j: RL48.SJ(T, t, n, base, eof, inp, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  ES3I(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, e1, hx, h5,
    L14.HEADA(f2, o2, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, BL.zeros(Nat.add(512n, e2z)), hI, h8, qt, eqt, ht, j))

def ES2I(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    j: RL48.SJ(T, t, n, base, eof, inp, BL.zeros(Nat.add(512n, e2z))), +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +hx: {L13.xq(x) == True{} : Bool}, +hf: {Nat.is_lt(8n, RL29.lw(f, o)) == True{} : Bool},
    r: L6.RDY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +d1):
                  ES2bI(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, e1, hx, L14.AR8(RL29.lw(f, o), f2, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), hf, d1), hI, h8, qt, eqt, ht, j)

# INV's window for plain([], z) is the one for zeros(z) (an explicit rewrite:
# the checker overflows converting the two)
def PZ(+z: Nat) -> {CE2.plain([], z) == BL.zeros(z) : List<&2, U32>}:
  {==}

def TRJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +z: Nat, j: RL48.SJ(T, t, n, base, eof, inp, CE2.plain([], z)))
    -> RL48.SJ(T, t, n, base, eof, inp, BL.zeros(z)):
  %PZ(z) : RL48.SJ(T, t, n, base, eof, inp, _)
  j

def ESQI(+e2z: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +B: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, i: L13.INV(q, inp, CE2.plain([], Nat.add(512n, e2z)), B), +hf: {Nat.is_lt(8n, L13.qlw(q)) == True{} : Bool})
    -> WR.RT(WR.RsI{}, [], q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      match i:
        case (j, i1):
          match i1:
            case (+ht, i2):
              match i2:
                case (hq, i3):
                  match hq:
                    case (+qt, +eqt):
                      match i3:
                        case (+na, i4):
                          match i4:
                            case (+hx, iv):
                            ES2I(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, hI, h8, TRJ(T, t, n, base, eof, inp, Nat.add(512n, e2z), j), ht, qt, eqt, hx, hf,
                              L6.READY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log,
                                RL29.KZF(f, o, 0n, Nt.lt.succ(1n, RL29.lw(f, o), Nt.lt.k(7n, 1n, RL29.lw(f, o), hf)))))

# ls13's ES at z = 512 + e2z, E = 8
def ESPI(+e2z: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +B: Nat) -> WR.ES(WR.RsI{}, Nat.add(512n, e2z), 8n, B, inp, out, th, tr, mss):
  q => log => i => hf => ESQI(e2z, inp, out, th, tr, mss, hI, h8, B, q, log, i, hf)

# The archive file
# ----------------

def ES4F(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64,
    +e1: {Tar.m_steps(c1, LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat},
    j2: XF12.SJF(T2, t2, n2, base2, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))), e2b: Bool, +he2: {XF4.eof(Tar.len64(AB, U64.U64{0, 0}), base2, n2) == e2b : Bool}, r2: RL48.RDYH(e2b, t2, n2), +qt2: Nat, +eq2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f3, o2)) == True{} : Bool},
    r3: L6.RDY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip}, x, False{}, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match r3:
    case (+c3, r31):
      match r31:
        case (+f4, r32):
          match r32:
            case (+o4, r33):
              match r33:
                case (+e3, +d3):
                  +h2 = Nt.lt.le(RL29.lw(f3, o2), 5n, 2n+RL29.lw(1n+f4, o4), h5, Nt.lt.succ(RL29.lw(f3, o2), 2n+RL29.lw(1n+f4, o4), d3))
                  +hz = RL29.KZF(f4, o4, 0n, Nt.lt.succ(1n, RL29.lw(f4, o4), Nt.lt.k(1n, 1n, RL29.lw(f4, o4), h2)))
                  +eH = Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, CE3.mwy(k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log)),
                    Tar.pl_go(1n+f4, o4, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip}}, x, False{}),
                    Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip}}, x, False{}),
                    XF13.HENDMF(f4, o4, T2, t2, n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip, x, False{}, AB, BL.zeros(Nat.add(512n, e2z)), BL.zeros(e2z), hS, e2b, he2, j2, r2, L14.ZA(512n, e2z), qt2, eq2))
                  ES5(WR.RsF{F, AB, ip}, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, eof, c3, f4, o4, e1, e2, e3, eH,
                    ENDR(f4, o4, T2, n2, WKR.src(WR.RsF{F, AB, ip}, base2, eof), x, k, WR.ps(WR.RsF{F, AB, ip}), inp, out, th, tr, mss, log, L14.HX(x, hx), hz))
# TALF at the file's size as a variable: a match on HDTF hands j over at
# len64(AB, 0), and SJF at len64 against SJF at fsize overflows the checker
def TALG(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +AB: List<&2, U32>, +sz: U64.U64, +esz: {Tar.len64(AB, U64.U64{0, 0}) == sz : U64.U64}, +S: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, AB) : Nat}, +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, S)) == List.length(&2, U32, AB) : Nat},
    j: XF12.SJF(T, t, n, base, sz, AB, S)) -> XF12.TALT(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, S):
  %Equal.sym(U64.U64, Tar.len64(AB, U64.U64{0, 0}), sz, esz) : XF12.TALT(T, t, n, base, _, AB, S)
  XF12.TALF(T, t, n, base, sz, AB, S, hS, qo, eo, j)


def ES3bF(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64,
    +e1: {Tar.m_steps(c1, LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat},
    e2b: Bool, +he2: {XF4.eof(Tar.len64(AB, U64.U64{0, 0}), base2, n2) == e2b : Bool}, r2: RL48.RDYH(e2b, t2, n2),
    +hx: {L13.xq(x) == True{} : Bool}, +h5c: {Nat.is_lt(5n, RL29.lw(f3, o2)) == True{} : Bool},
    ta: XF12.TALT(T2, t2, n2, base2, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match ta:
    case (+qt2, ta1):
      match ta1:
        case (+eq2, j3):
          ES4F(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, e1, e2, hS, j3, e2b, he2, r2, qt2, eq2, hx, h5c,
            L6.READY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip}, x, False{}, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log,
              RL29.KZF(f3, o2, 0n, Nt.lt.succ(1n, RL29.lw(f3, o2), Nt.lt.k(4n, 1n, RL29.lw(f3, o2), h5c)))))

def ES3F(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, AB) : Nat},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    hd: XF12.HDTF(f2, o2, T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), ip, x, False{}, Tar.OqY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match hd:
    case (+C2, h1):
      match h1:
        case (+f3, h2):
          match h2:
            case (+T2, h3):
              match h3:
                case (+t2, h4):
                  match h4:
                    case (+n2, h5b):
                      match h5b:
                        case (+base2, h6):
                          match h6:
                            case (+e2, h7):
                              match h7:
                                case (j2, h8):
                                  match h8:
                                    case (e2b, h9):
                                      match h9:
                                        case (+he2, h10):
                                          match h10:
                                            case (r2, +d2):
                                              +hle = Nt.add.le.l(f2, f3, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), d2)
                                              +h5c = Nt.lt.le2(5n, RL29.lw(f2, o2), RL29.lw(f3, o2), h5, hle)
                                              ES3bF(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, e1, e2, hS, e2b, he2, r2, hx, h5c,
                                                TALG(T2, t2, n2, base2, AB, Tar.len64(AB, U64.U64{0, 0}), {==}, BL.zeros(Nat.add(512n, e2z)), hS, qo, eo, j2))


def ES2bF(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, +hI: {inp == AB : List<&2, U32>}, +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, AB) : Nat},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    j: XF12.SJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  ES3F(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, e1, hS, qo, eo, hx, h5,
    XF12.HEADF(f2, o2, T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), ip, x, False{}, Tar.OqY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, BL.zeros(Nat.add(512n, e2z)), hS, h8, hI, qt, eqt, j))

def ES2F(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, +hI: {inp == AB : List<&2, U32>}, +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, AB) : Nat},
    j: XF12.SJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))),
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +hx: {L13.xq(x) == True{} : Bool}, +hf: {Nat.is_lt(8n, RL29.lw(f, o)) == True{} : Bool},
    r: L6.RDY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.len64(AB, U64.U64{0, 0}), ip}, x, False{}, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +d1):
                  ES2bF(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, e1, hx, L14.AR8(RL29.lw(f, o), f2, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), hf, d1), hS, h8, hI, qo, eo, qt, eqt, j)

def ESQbF(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, +hI: {inp == AB : List<&2, U32>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +hx: {L13.xq(x) == True{} : Bool}, +hf: {Nat.is_lt(8n, RL29.lw(f, o)) == True{} : Bool},
    p: Sigma<&1, &1, XF12.SJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))), _ => Sigma<&1, &1, Nat, qo => {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, AB) : Nat}>>)
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match p:
    case (j, p1):
      match p1:
        case (+qo, +eo):
          ES2F(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, hS, h8, hI, qo, eo, j, qt, eqt, hx, hf,
            L6.READY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.len64(AB, U64.U64{0, 0}), ip}, x, False{}, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log,
              RL29.KZF(f, o, 0n, Nt.lt.succ(1n, RL29.lw(f, o), Nt.lt.k(7n, 1n, RL29.lw(f, o), hf)))))

def ESQF(+e2z: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>},
    +B: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, i: LF13.INVF(q, F, AB, ip, inp, CE2.plain([], Nat.add(512n, e2z)), B), +hf: {Nat.is_lt(8n, L13.qlw(q)) == True{} : Bool})
    -> WR.RT(WR.RsF{F, AB, ip}, [], q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      match i:
        case (j0, i1):
          match i1:
            case (+he, i2):
              match i2:
                case (+ht, i3):
                  match i3:
                    case (hq, i4):
                      match hq:
                        case (+qt, +eqt):
                          match i4:
                            case (+hx, i5):
                              match i5:
                                case (hv, +hI):
                                  ESQbF(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, hS, h8, hI, qt, eqt, hx, hf,
                                    XF26.QOJ(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z)), qt, eqt, {==}, XF26.TRJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, Nat.add(512n, e2z), j0)))


# lf13's ES at z = 512 + e2z, E = 8
def ESPF(+e2z: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>},
    +B: Nat) -> WR.ES(WR.RsF{F, AB, ip}, Nat.add(512n, e2z), 8n, B, inp, out, th, tr, mss):
  q => log => i => hf => ESQF(e2z, F, AB, ip, inp, out, th, tr, mss, hS, h8, B, q, log, i, hf)
