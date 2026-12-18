# tar t of an archive FILE, part 14: ls14's end step over the file (lf13
# ES proved). From a look at WHead{t} whose stream is zeros(512 + e2z)
# (lf13 INVF), with lw > 8: READY_Y (ls6) -> xf12 HEADF (refills from the
# file; inp == AB) -> xf12 TALF (4 | t2, the stream ends AB: xf26 QOJ) ->
# READY_Y -> xf13 HENDMF (the zero block: the look at WEnd) -> lf11 ENDR
# (nothing deferred: INVF's xq) -> stopped, the log kept.
#   lend: the look at WEnd. ES5..ES2 / ESQ: ls14's chain (lookF's q keeps
#   its eof field: lookF does not read it).
#   ESP(e2z, F, AB, ip, inp, .., hS, h8, B) : LF13.ES(512 + e2z, 8, B, ..).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ls6.bend as L6
import ./ls13.bend as L13
import ./wr.bend as WR
import ./ls11.bend as L11
import ./ls14.bend as L14
import ./lf11.bend as LF11
import ./lf12.bend as LF12
import ./lf13.bend as LF13
import ./xf4.bend as XF4
import ./xf12.bend as XF12
import ./xf13.bend as XF13
import ./xf26.bend as XF26
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

def CH(+a: Nat, +b: Nat, X: Tar.Mt, -Y: Tar.Mt, e: {Tar.m_steps(a, X) == Y : Tar.Mt}) -> {Tar.m_steps(Nat.add(a, b), X) == Tar.m_steps(b, Y) : Tar.Mt}:
  L14.CH(a, b, X, Y, e)

# the look at WEnd
def lend(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.len64(AB, U64.U64{0, 0}), ip}}, x, False{}), CE3.mwy(k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log))

def ES5(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +c3: Nat, +f4: Nat, +o4: U64.U64,
    +e1: {Tar.m_steps(c1, LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +e3: {Tar.m_steps(c3, LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +eH: {LF13.lookF(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) == lend(f4, o4, T2, n2, base2, x, k, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    en: LF11.ENDT(f4, o4, T2, n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip, x, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match en:
    case (+c5, s5):
      (Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), (k, L11.END.a(
        Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
        Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, x, k, F, AB, ip, inp, out, th, tr, mss, log)),
        k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log,
        Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
          Tar.m_steps(Nat.add(C2, Nat.add(c3, c5)), LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
          Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, x, k, F, AB, ip, inp, out, th, tr, mss, log)),
          CH(c1, Nat.add(C2, Nat.add(c3, c5)), LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), e1),
          Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C2, Nat.add(c3, c5)), LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
            Tar.m_steps(Nat.add(c3, c5), LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
            Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, x, k, F, AB, ip, inp, out, th, tr, mss, log)),
            CH(C2, Nat.add(c3, c5), LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), e2),
            Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c3, c5), LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
              Tar.m_steps(c5, LF13.lookF(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)),
              Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, x, k, F, AB, ip, inp, out, th, tr, mss, log)),
              CH(c3, c5, LF13.lookF(L13.Lq{f3, o2, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), LF13.lookF(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), e3),
              Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(c5, y), LF13.lookF(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log), lend(f4, o4, T2, n2, base2, x, k, F, AB, ip, inp, out, th, tr, mss, log), eH)))),
        s5)))

def ES4(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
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
                  ES5(f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, c3, f4, o4, e1, e2, e3, eH,
                    LF11.ENDR(f4, o4, T2, n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip, x, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, L14.HX(x, hx), hz))
# TALF at the file's size as a variable: a match on HDTF hands j over at
# len64(AB, 0), and SJF at len64 against SJF at fsize overflows the checker
def TALG(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +AB: List<&2, U32>, +sz: U64.U64, +esz: {Tar.len64(AB, U64.U64{0, 0}) == sz : U64.U64}, +S: List<&2, U32>,
    +hS: {U64.to_nat(sz) == List.length(&2, U32, AB) : Nat}, +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, S)) == List.length(&2, U32, AB) : Nat},
    j: XF12.SJF(T, t, n, base, sz, AB, S)) -> XF12.TALT(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, S):
  %Equal.sym(U64.U64, Tar.len64(AB, U64.U64{0, 0}), sz, esz) : XF12.TALT(T, t, n, base, _, AB, S)
  XF12.TALF(T, t, n, base, sz, AB, S, hS, qo, eo, j)


def ES3b(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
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
          ES4(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, e1, e2, hS, j3, e2b, he2, r2, qt2, eq2, hx, h5c,
            L6.READY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.len64(AB, U64.U64{0, 0}), ip}, x, False{}, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log,
              RL29.KZF(f3, o2, 0n, Nt.lt.succ(1n, RL29.lw(f3, o2), Nt.lt.k(4n, 1n, RL29.lw(f3, o2), h5c)))))

def ES3(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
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
                                              ES3b(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, e1, e2, hS, e2b, he2, r2, hx, h5c,
                                                TALG(T2, t2, n2, base2, AB, Tar.len64(AB, U64.U64{0, 0}), {==}, BL.zeros(Nat.add(512n, e2z)), hS, qo, eo, j2))


def ES2b(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, LF13.lookF(L13.Lq{f, o, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log)) == LF13.lookF(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, F, AB, ip, inp, out, th, tr, mss, log) : Tar.Mt},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, +hI: {inp == AB : List<&2, U32>}, +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, AB) : Nat},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    j: XF12.SJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  ES3(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, e1, hS, qo, eo, hx, h5,
    XF12.HEADF(f2, o2, T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), ip, x, False{}, Tar.OqY{k}, LF12.ps0F(F, AB), inp, out, th, tr, mss, log, AB, BL.zeros(Nat.add(512n, e2z)), hS, h8, hI, qt, eqt, j))

def ES2(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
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
                  ES2b(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, c1, f2, o2, e1, hx, L14.AR8(RL29.lw(f, o), f2, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), hf, d1), hS, h8, hI, qo, eo, qt, eqt, j)

def ESQb(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, +hI: {inp == AB : List<&2, U32>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +hx: {L13.xq(x) == True{} : Bool}, +hf: {Nat.is_lt(8n, RL29.lw(f, o)) == True{} : Bool},
    p: Sigma<&1, &1, XF12.SJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z))), _ => Sigma<&1, &1, Nat, qo => {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, AB) : Nat}>>)
    -> WR.RT(WR.RsF{F, AB, ip}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match p:
    case (j, p1):
      match p1:
        case (+qo, +eo):
          ES2(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, hS, h8, hI, qo, eo, j, qt, eqt, hx, hf,
            L6.READY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.len64(AB, U64.U64{0, 0}), ip}, x, False{}, k, LF12.ps0F(F, AB), inp, out, th, tr, mss, log,
              RL29.KZF(f, o, 0n, Nt.lt.succ(1n, RL29.lw(f, o), Nt.lt.k(7n, 1n, RL29.lw(f, o), hf)))))

def ESQ(+e2z: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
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
                                  ESQb(e2z, f, o, T, t, n, base, eof, x, k, F, AB, ip, inp, out, th, tr, mss, log, hS, h8, hI, qt, eqt, hx, hf,
                                    XF26.QOJ(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, BL.zeros(Nat.add(512n, e2z)), qt, eqt, {==}, XF26.TRJF(T, t, n, base, Tar.len64(AB, U64.U64{0, 0}), AB, Nat.add(512n, e2z), j0)))


# lf13's ES at z = 512 + e2z, E = 8
def ESP(+e2z: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>},
    +B: Nat) -> WR.ES(WR.RsF{F, AB, ip}, Nat.add(512n, e2z), 8n, B, inp, out, th, tr, mss):
  q => log => i => hf => ESQ(e2z, F, AB, ip, inp, out, th, tr, mss, hS, h8, B, q, log, i, hf)
