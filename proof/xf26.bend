# bridge-xfile, layer 26: the end of tar x's run over the archive FILE
# (rl60 ESP / rl61 ESFP's twin for CFile): xf24 ESF(512 + e2z, ..) proved.
# From a look at WHead{t} whose stream is zeros(512 + e2z) (xf24 INVF):
#   READY (rl35, any source) -> xf12 HEADF (refills from the file, hF from
#   xf8 WFX of INVF's frame) -> xf12 TALF (4 | t2: the stream ends B, QOJ)
#   -> READY -> xf13 HENDMF (the zero block: the look at WEnd) -> READY ->
#   END0F (x_fin; at WEnd a file source has nothing more to read) -> rl60
#   FINX (the deferred directories, rl32 FIN_L) -> stopped, the world
#   xw([], X).
#   DLEN / QOJ: a stream left S that is not empty is the file from base + t
#     (xf12 SJE), so dd(qb + qt) + |S| == |B| (TALF's premise).
#   ESFP_F(e2z, U, eU, v, ip, B, iF, inp, out, th, hc, hS, h8) : ESF(512 +
#     e2z, ..), binders exactly xf25 ESFS()'s.
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl13.bend as RL13
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl35.bend as RL35
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl48.bend as RL48
import ./rl53.bend as RL53
import ./rl60.bend as RL60
import ./rl61.bend as RL61
import ./ce2.bend as CE2
import ./sk1.bend as SK1
import ./xf4.bend as XF4
import ./xf8.bend as XF8
import ./xf12.bend as XF12
import ./xf13.bend as XF13
import ./xf24.bend as XF24
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# a drop that leaves something took a words: a + |drop(xs, a)| == |xs|
def DLEN(xs: List<&2, U32>, a: Nat, h: {Nat.is_lt(0n, List.length(&2, U32, List.drop(&2, U32, xs, a))) == True{} : Bool})
    -> {Nat.add(a, List.length(&2, U32, List.drop(&2, U32, xs, a))) == List.length(&2, U32, xs) : Nat}:
  match xs a:
    case Nil{} a:
      Arr.C1.Bool.clash.ft({Nat.add(a, 0n) == 0n : Nat}, h)
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+p:
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(p, List.length(&2, U32, List.drop(&2, U32, t, p))), List.length(&2, U32, t), DLEN(t, p, h))

# the stream left starts at a multiple of 4 in B
def QOJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>,
    +qt: Nat, +et: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +hne: {Nat.is_lt(0n, List.length(&2, U32, S)) == True{} : Bool},
    j: XF12.SJF(T, t, n, base, sz, B, S))
    -> Sigma<&1, &1, XF12.SJF(T, t, n, base, sz, B, S), _ => Sigma<&1, &1, Nat, qo => {Nat.add(RL41.dd(qo), List.length(&2, U32, S)) == List.length(&2, U32, B) : Nat}>>:
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+hN, j3):
              match j3:
                case (+hfw, j4):
                  match j4:
                    case (+hl, j5):
                      match j5:
                        case (+hbs, j6):
                          match j6:
                            case (+htz, j7):
                              match j7:
                                case (+hna, j8):
                                  match j8:
                                    case (+qb, +eb):
                                      +k = Nat.add(U64.to_nat(base), U32.to_nat(t))
                                      +LA = List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(B, base, n))
                                      +eS = Equal.trans(List<&2, U32>, S, List.drop(&2, U32, LA, U32.to_nat(t)), List.drop(&2, U32, B, k),
                                        Equal.sym(List<&2, U32>, List.drop(&2, U32, LA, U32.to_nat(t)), S, hJ), XF12.SJE(T, n, base, B, U32.to_nat(t), hfw))
                                      +hne2 = Equal.trans(Bool, Nat.is_lt(0n, List.length(&2, U32, List.drop(&2, U32, B, k))), Nat.is_lt(0n, List.length(&2, U32, S)), True{},
                                        Equal.cong(List<&2, U32>, Bool, l => Nat.is_lt(0n, List.length(&2, U32, l)), List.drop(&2, U32, B, k), S, Equal.sym(List<&2, U32>, S, List.drop(&2, U32, B, k), eS)), hne)
                                      +eL = DLEN(B, k, hne2)
                                      +eK = Equal.trans(Nat, RL41.dd(Nat.add(qb, qt)), Nat.add(RL41.dd(qb), RL41.dd(qt)), k, Nt.DDA(qb, qt),
                                        Equal.trans(Nat, Nat.add(RL41.dd(qb), RL41.dd(qt)), Nat.add(U64.to_nat(base), RL41.dd(qt)), k,
                                          Equal.cong(Nat, Nat, y => Nat.add(y, RL41.dd(qt)), RL41.dd(qb), U64.to_nat(base), Equal.sym(Nat, U64.to_nat(base), RL41.dd(qb), eb)),
                                          Equal.cong(Nat, Nat, y => Nat.add(U64.to_nat(base), y), RL41.dd(qt), U32.to_nat(t), Equal.sym(Nat, U32.to_nat(t), RL41.dd(qt), et))))
                                      +eo = Equal.trans(Nat, Nat.add(RL41.dd(Nat.add(qb, qt)), List.length(&2, U32, S)), Nat.add(k, List.length(&2, U32, List.drop(&2, U32, B, k))), List.length(&2, U32, B),
                                        Equal.trans(Nat, Nat.add(RL41.dd(Nat.add(qb, qt)), List.length(&2, U32, S)), Nat.add(k, List.length(&2, U32, S)), Nat.add(k, List.length(&2, U32, List.drop(&2, U32, B, k))),
                                          Equal.cong(Nat, Nat, y => Nat.add(y, List.length(&2, U32, S)), RL41.dd(Nat.add(qb, qt)), k, eK),
                                          Equal.cong(List<&2, U32>, Nat, l => Nat.add(k, List.length(&2, U32, l)), S, List.drop(&2, U32, B, k), eS)),
                                        eL)
                                      ((hp, (hJ, (hN, (hfw, (hl, (hbs, (htz, (hna, (qb, eb))))))))), (Nat.add(qb, qt), eo))

# at WEnd over a file the walk ends: x_fin
def END0F.e(+f: Nat, +o: U64.U64, e: Bool, -a: Array<U32>, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(f, o, Tar.end_go(e, a, Tar.CFile{n, base, sz, ip}, f, o, x, v), x, v), mw) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcGo{Tar.x_fin(x, "", f, o)}, x, v), mw) : Tar.Mt}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def END0F(f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), mw) == Tar.m_turn(Tar.x_fin(x, "", f, o), mw) : Tar.Mt}:
  match f:
    case 0n:
      END0F.e(0n, o, XF4.eof(sz, base, n), Arr.AR.toArr(T), n, base, sz, ip, x, v, mw)
    case 1n+q:
      END0F.e(1n+q, o, XF4.eof(sz, base, n), Arr.AR.toArr(T), n, base, sz, ip, x, v, mw)

# the end look at WEnd: READY, END0F, the end pass
def E4F.r(+f4: Nat, +o4: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +hf: {Nat.is_lt(Nat.add(4n, fc), RL29.lw(f4, o4)) == True{} : Bool},
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W),
    r: RL35.RDY(f4, o4, Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, x, v, ps, inp, out, th, tr, ms, log))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  match r:
    case (+c5, y1):
      match y1:
        case (+f6, y2):
          match y2:
            case (+o6, y3):
              match y3:
                case (+e5, +d5):
                  +h6 = Nt.LTLE(Nat.add(4n, fc), RL29.lw(f4, o4), 1n+RL29.lw(1n+f6, o6), hf, d5)
                  +hL = Nt.lt.succ(fc, RL29.lw(f6, o6), Nt.lt.k(2n, fc, RL29.lw(f6, o6), h6))
                  RL60.GL(c5, Tar.m_turn(Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    Tar.m_turn(Tar.pl_go(1n+f6, o6, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W, e5,
                    RL60.GE(Tar.m_turn(Tar.pl_go(1n+f6, o6, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                      Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W,
                      END0F(f6, o6, T2, n2, base2, sz, ip, x, v, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                      fin(f6, o6, hL)))

def E4F(+f4: Nat, +o4: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +hf: {Nat.is_lt(Nat.add(4n, fc), RL29.lw(f4, o4)) == True{} : Bool},
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  E4F.r(f4, o4, T2, n2, base2, sz, ip, x, v, ps, inp, out, th, tr, ms, log, W, fc, hf, fin, RL35.READY(f4, o4, Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, x, v, ps, inp, out, th, tr, ms, log, RL60.KZ(f4, o4, Nat.add(3n, fc), hf)))

# the zero block's ready look: READY, HENDMF (to WEnd), E4F
def E3F.r(+f3: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +B: List<&2, U32>, +e2z: Nat, +hSz: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat},
    e2: Bool, +he2: {XF4.eof(sz, base2, n2) == e2 : Bool}, ta: XF12.TALT(T2, t2, n2, base2, sz, B, BL.zeros(Nat.add(512n, e2z))), r2: RL48.RDYH(e2, t2, n2),
    +hf: {Nat.is_lt(Nat.add(6n, fc), RL29.lw(f3, o2)) == True{} : Bool},
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W),
    r: RL35.RDY(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, x, v, ps, inp, out, th, tr, ms, log))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f3, o2, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  match ta:
    case (+qt2, ta1):
      match ta1:
        case (+eq2, j2):
          match r:
            case (+c3, y1):
              match y1:
                case (+f4, y2):
                  match y2:
                    case (+o4, y3):
                      match y3:
                        case (+e3, +d3):
                          +h4 = Nt.LTLE(Nat.add(6n, fc), RL29.lw(f3, o2), 1n+RL29.lw(1n+f4, o4), hf, d3)
                          +eH = Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                            Tar.pl_go(1n+f4, o4, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v),
                            Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v),
                            XF13.HENDMF(f4, o4, T2, t2, n2, base2, sz, ip, x, v, B, BL.zeros(Nat.add(512n, e2z)), BL.zeros(e2z), hSz, e2, he2, j2, r2, RL60.ZA(512n, e2z), qt2, eq2))
                          RL60.GL(c3, Tar.m_turn(Tar.pl_go(f3, o2, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                            Tar.m_turn(Tar.pl_go(1n+f4, o4, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W, e3,
                            RL60.GE(Tar.m_turn(Tar.pl_go(1n+f4, o4, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                              Tar.m_turn(Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W, eH,
                              E4F(f4, o4, T2, n2, base2, sz, ip, x, v, ps, inp, out, th, tr, ms, log, W, fc, h4, fin)))

def E3F(+f3: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +B: List<&2, U32>, +e2z: Nat, +hSz: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat},
    e2: Bool, +he2: {XF4.eof(sz, base2, n2) == e2 : Bool}, ta: XF12.TALT(T2, t2, n2, base2, sz, B, BL.zeros(Nat.add(512n, e2z))), r2: RL48.RDYH(e2, t2, n2),
    +hf: {Nat.is_lt(Nat.add(6n, fc), RL29.lw(f3, o2)) == True{} : Bool},
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f3, o2, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  E3F.r(f3, o2, T2, t2, n2, base2, sz, ip, x, v, ps, inp, out, th, tr, ms, log, W, fc, B, e2z, hSz, e2, he2, ta, r2, hf, fin, RL35.READY(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, x, v, ps, inp, out, th, tr, ms, log, RL60.KZ(f3, o2, Nat.add(5n, fc), hf)))

# the header look after READY: HEADF (refills from the file), TALF, E3F
def E2F.h(+f2: Nat, +o2: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +B: List<&2, U32>, +e2z: Nat, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat},
    +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, B) : Nat},
    +hf: {Nat.is_lt(Nat.add(6n, fc), RL29.lw(f2, o2)) == True{} : Bool},
    hd: XF12.HDTF(f2, o2, T, t, n, base, sz, ip, x, v, Tar.OqM{}, ps, inp, out, th, tr, ms, log, B, BL.zeros(Nat.add(512n, e2z))),
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  match hd:
    case (+C2, h1):
      match h1:
        case (+f3, h2):
          match h2:
            case (+T2, h3):
              match h3:
                case (+t2, h4):
                  match h4:
                    case (+n2, h5):
                      match h5:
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
                                              +h3b = Nt.LTLE(Nat.add(6n, fc), RL29.lw(f2, o2), RL29.lw(f3, o2), hf, Nt.add.le.l(f2, f3, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), d2))
                                              RL60.GL(C2, Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                                                Tar.m_turn(Tar.pl_go(f3, o2, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W, e2,
                                                E3F(f3, o2, T2, t2, n2, base2, sz, ip, x, v, ps, inp, out, th, tr, ms, log, W, fc, B, e2z, hS, e2b, he2, XF12.TALF(T2, t2, n2, base2, sz, B, BL.zeros(Nat.add(512n, e2z)), hS, qo, eo, j2), r2, h3b, fin))

# from a look at a header whose stream is the zero blocks: READY, HEADF, E3F
def ESLF.r(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +B: List<&2, U32>, +e2z: Nat, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(ip)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, B) : Nat},
    j: XF12.SJF(T, t, n, base, sz, B, BL.zeros(Nat.add(512n, e2z))),
    +hf: {Nat.is_lt(Nat.add(8n, fc), RL29.lw(f, o)) == True{} : Bool},
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W),
    r: RL35.RDY(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}, x, v, ps, inp, out, th, tr, ms, log))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  match r:
    case (+c1, y1):
      match y1:
        case (+f2, y2):
          match y2:
            case (+o2, y3):
              match y3:
                case (+e1, +d1):
                  +h2 = Nt.LTLE(Nat.add(8n, fc), RL29.lw(f, o), 1n+RL29.lw(1n+f2, o2), hf, d1)
                  RL60.GL(c1, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W, e1,
                    E2F.h(f2, o2, T, t, n, base, sz, ip, x, v, ps, inp, out, th, tr, ms, log, W, fc, B, e2z, hS, qo, eo, h2,
                      XF12.HEADF(f2, o2, T, t, n, base, sz, ip, x, v, Tar.OqM{}, ps, inp, out, th, tr, ms, log, B, BL.zeros(Nat.add(512n, e2z)), hS, h8, hF, qt, eqt, j), fin))

def ESLF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +W: Fs.World, +fc: Nat,
    +B: List<&2, U32>, +e2z: Nat, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(ip)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +qo: Nat, +eo: {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, B) : Nat},
    j: XF12.SJF(T, t, n, base, sz, B, BL.zeros(Nat.add(512n, e2z))),
    +hf: {Nat.is_lt(Nat.add(8n, fc), RL29.lw(f, o)) == True{} : Bool},
    fin: @+f6: Nat -> @+o6: U64.U64 -> @+hL: {Nat.is_lt(fc, 1n+RL29.lw(f6, o6)) == True{} : Bool} -> RL60.RTM(Tar.m_turn(Tar.x_fin(x, "", f6, o6), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), W):
  ESLF.r(f, o, T, t, n, base, sz, ip, x, v, ps, inp, out, th, tr, ms, log, W, fc, B, e2z, hS, h8, hF, qt, eqt, qo, eo, j, hf, fin, RL35.READY(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}, x, v, ps, inp, out, th, tr, ms, log, RL60.KZ(f, o, Nat.add(7n, fc), hf)))

# INVF's stream plain([], z) is zeros(z)
def TRJF(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +z: Nat, j: XF12.SJF(T, t, n, base, sz, B, CE2.plain([], z)))
    -> XF12.SJF(T, t, n, base, sz, B, BL.zeros(z)):
  %RL60.PZ(z) : XF12.SJF(T, t, n, base, sz, B, _)
  j

# the end step with x, ps and X taken apart: rl4 RX's facts, then ESLF with FINX as the finish
def ESRF.s(+on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +fdsX: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +v: Bool, +ip: String, +B: List<&2, U32>,
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hF: {Tar.wfile(w, Hs.utf8(ip)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    p: Sigma<&1, &1, XF12.SJF(T, t, n, base, Tar.fsize(B), B, BL.zeros(Nat.add(512n, e2z))), _ => Sigma<&1, &1, Nat, qo => {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, B) : Nat}>>,
    +hrx: {Bool.and(Bool.and(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)))), Bool.and(RL4.ic_ok(cu, Fs.users(w)), RL4.ic_ok(cg, Fs.groups(w)))) == True{} : Bool},
    +hf: {Nat.is_lt(Nat.add(8n, RL31.fc(defer, RL13.slen(stk))), RL29.lw(f, o)) == True{} : Bool}, +hb: {Nat.is_lt(RL31.bnd(defer, M.flen(fds)), U) == True{} : Bool},
    +hd: {RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool}, +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool}, r: RL60.SOMET(RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))))
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), v), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), RL53.xw([], M.Xs{M.Ps{w, fdsX}, dfs})):
  match p:
    case (j, pp):
      match pp:
        case (+qo, +eo):
          match r:
            case (+d0, +hS0):
              ESLF(f, o, T, t, n, base, Tar.fsize(B), ip, RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), v, M.Ps{w, fds}, inp, out, th, tr, ms, log,
          RL53.xw([], M.Xs{M.Ps{w, fdsX}, dfs}), RL31.fc(defer, RL13.slen(stk)), B, e2z, hS, h8, hF, qt, eqt, qo, eo, j, hf,
          f6 => o6 => hL => RL60.FINX(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, fdsX, dfs, f6, o6, inp, out, th, tr, ms, log, U, eU, d0, hd, hS0, hQ, hr, hb, hL))

def ESRF(+on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +fdsX: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +v: Bool, +ip: String, +B: List<&2, U32>,
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hF: {Tar.wfile(w, Hs.utf8(ip)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    p: Sigma<&1, &1, XF12.SJF(T, t, n, base, Tar.fsize(B), B, BL.zeros(Nat.add(512n, e2z))), _ => Sigma<&1, &1, Nat, qo => {Nat.add(RL41.dd(qo), List.length(&2, U32, BL.zeros(Nat.add(512n, e2z)))) == List.length(&2, U32, B) : Nat}>>,
    +hrx: {Bool.and(Bool.and(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)))), Bool.and(RL4.ic_ok(cu, Fs.users(w)), RL4.ic_ok(cg, Fs.groups(w)))) == True{} : Bool},
    +hf: {Nat.is_lt(Nat.add(8n, RL31.fc(defer, RL13.slen(stk))), RL29.lw(f, o)) == True{} : Bool}, +hb: {Nat.is_lt(RL31.bnd(defer, M.flen(fds)), U) == True{} : Bool})
    -> RL60.RTM(Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), v), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), RL53.xw([], M.Xs{M.Ps{w, fdsX}, dfs})):
  +hab = Arr.BP.and.l(Bool.and(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)))), Bool.and(RL4.ic_ok(cu, Fs.users(w)), RL4.ic_ok(cg, Fs.groups(w))), hrx)
  +ha = Arr.BP.and.l(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w))), hab)
  +hbb = Arr.BP.and.r(Bool.and(on, RL4.b_eq(R, M.is_root(w))), Bool.and(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w))), hab)
  +hr = Arr.BP.and.r(on, RL4.b_eq(R, M.is_root(w)), ha)
  +hb1 = Arr.BP.and.l(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)), hbb)
  +hd = Arr.BP.and.r(Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds))), RL4.dfr(defer, dfs, Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w)), hbb)
  +hs1 = Arr.BP.and.l(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds)), hb1)
  +hQ = Arr.BP.and.r(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds)), hb1)
  ESRF.s(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, fdsX, dfs, inp, out, th, tr, ms, log, U, eU, e2z, f, o, T, t, n, base, v, ip, B, hS, h8, hF, qt, eqt, p, hrx, hf, hb, hd, hQ, hr, RL60.SOME(RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w)), hs1))

# the end step from xf24's INVF
def ESQF(+e2z: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +v: Bool, +ip: String, +B: List<&2, U32>, +iF: Nat,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hc: {M.cname_ok(Hs.utf8(ip)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +q: RL53.Lx, +X: M.Xs, i: XF24.INVF(q, v, ip, B, iF, inp, CE2.plain([], Nat.add(512n, e2z)), X),
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), RL53.dresX(X)), U) == True{} : Bool}, +hf: {Nat.is_lt(Nat.add(8n, RL53.qfc(q)), RL53.qlw(q)) == True{} : Bool})
    -> XF24.RTF([], q, X, v, ip, B, iF, inp, out, th):
  match q:
    case RL53.Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      match x:
        case Tar.Xs{+on, +stk, +defer, +R, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
          match ps:
            case M.Ps{+w, +fds}:
              match X:
                case M.Xs{+pX, +dfs}:
                  match pX:
                    case M.Ps{+wX, +fdsX}:
                      match i:
                        case (j, i1):
                          match i1:
                            case (+he, i2):
                              match i2:
                                case (+ht, i3):
                                  match i3:
                                    case (hq, i4):
                                      match hq:
                                        case (+qt, +eqt):
                                          match i4:
                                            case (rx, i5):
                                              match rx:
                                                case (+ea, +hrx):
                                                  match i5:
                                                    case (+hx, fx):
                                                      +hb = RL61.QB.x(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, M.Xs{M.Ps{wX, fdsX}, dfs}, U, hrx, fb)
                                                      +hF = XF8.WFX(M.Ps{w, fds}, Hs.utf8(ip), iF, B, hc, fx)
                                                      %ea : RL60.RTM(Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, RL7.xs_of(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), v), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), RL53.xw(CE2.rdall([]), M.Xs{M.Ps{_, fdsX}, dfs}))
                                                      ESRF(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, fdsX, dfs, inp, out, th, tr, ms, log, U, eU, e2z, f, o, T, t, n, base, v, ip, B,
                                                        hS, h8, hF, qt, eqt, QOJ(T, t, n, base, Tar.fsize(B), B, BL.zeros(Nat.add(512n, e2z)), qt, eqt, {==}, TRJF(T, t, n, base, Tar.fsize(B), B, Nat.add(512n, e2z), j)), hrx, hf, hb)

# xf25 ESFS's end, proved (binders exactly ESFS()'s)
def ESFP_F(+e2z: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +v: Bool, +ip: String, +B: List<&2, U32>, +iF: Nat,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hc: {M.cname_ok(Hs.utf8(ip)) == True{} : Bool}, +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>})
    -> XF24.ESF(Nat.add(512n, e2z), U, v, ip, B, iF, inp, out, th):
  q => X => i => fb => hf => ESQF(e2z, U, eU, v, ip, B, iF, inp, out, th, hc, hS, h8, q, X, i, fb, hf)
