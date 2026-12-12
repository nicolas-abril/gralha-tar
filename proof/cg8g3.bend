# tar_entries, create half, gzip (bridge-gzo 22), step 8g3: TBE_MK, the
# batch end at a full batch out (TB, cg8c LXEF False): G0.TBET.
# The gz flag (hz) rules out a plain Bx (its state's flag is cfg_gz =
# False), hnz a final batch (zka(KaTrailer) = True: ZT2) and a zero source
# (ZT3, ZXU). The frame (cg8g BXF) gives the Bx up to its bad flag: dict,
# crc, total and Cfg{True, ..} = Cz (BXE). The sink a extends the batch's
# dictionary rc: seeded (cg3g F2 at w0 = 8192, |a| >= 32768 from q4(pp) >=
# 8192: cg8g Q4L) or the first batch (rc = [], xs = rev a: cg7 RR0; |a| >=
# 32768 from BND: a non-final first batch ends past L0 - 266241 >= 32768,
# H32C). The image's OM after its plain append (ce6 BOUT) is GK False's OS
# (OSX). Then cg8g3a TBCF lands in PI with GF.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/deflate.bend as Df
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ./cg1.bend as CG1
import ./cg3.bend as CG3
import ./cg3g.bend as CG3G
import ./cg3f.bend as CG3F
import ./cg3s.bend as CG3S
import ./ce6.bend as CE6
import ./ce9.bend as CE9
import ./ce19.bend as CE19
import ./cg5c.bend as CG5C
import ./cg7.bend as CG7
import ./cg8a.bend as CG8A
import ./cg8c.bend as CG8C
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8g1.bend as G1
import ./cg8g.bend as CG8G
import ./cg8g3a.bend as CG3A

# The flags after a batch out
# ---------------------------

def ZT1(parts: List<&1, Words.Sink>, +sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw) -> {G0.zsrc(Tar.m_turn(Tar.cb_first(parts, Tar.KaTrailer{}, sc, bx), mw)) == True{} : Bool}:
  match parts:
    case Nil{}:
      {==}
    case Con{p, t}:
      match p:
        case Words.Sink{a, cap, pos}:
          {==}

def ZT2(r: Array<U32> & U32, -src: Tar.Cs, +dd: U32, +nn: U32, +pp: U32, +sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw) -> {G0.zsrc(Tar.m_turn(Tar.cb_gz(r, src, True{}, dd, nn, pp, sc, bx), mw)) == True{} : Bool}:
  match r:
    case (a, +c):
      ZT1(Df.parts_list(Df.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(Tar.bx_after(bx, c, nn))), True{}), []), sc, Tar.bx_after(bx, c, nn), mw)

def ZT5(parts: List<&1, Words.Sink>, -src: Tar.Cs, -dw: Array<U32>, +sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw) -> {G0.zsrc(Tar.m_turn(Tar.cb_first(parts, Tar.KaNext{src, dw}, sc, bx), mw)) == G0.zcs(src) : Bool}:
  match parts:
    case Nil{}:
      {==}
    case Con{p, t}:
      match p:
        case Words.Sink{a, cap, pos}:
          {==}

def ZT4(g: Tar.Gc, -src: Tar.Cs, +dd: U32, +nn: U32, +sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw) -> {G0.zsrc(Tar.m_turn(Tar.cb_carry(g, src, dd, nn, sc, bx), mw)) == G0.zcs(src) : Bool}:
  match g:
    case Tar.Gc{a, dw}:
      ZT5(Df.parts_list(Df.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), False{}), []), src, dw, sc, bx, mw)

def ZT3(r: Array<U32> & U32, -src: Tar.Cs, +dd: U32, +nn: U32, +pp: U32, +sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw) -> {G0.zsrc(Tar.m_turn(Tar.cb_gz(r, src, False{}, dd, nn, pp, sc, bx), mw)) == G0.zcs(src) : Bool}:
  match r:
    case (a, +c):
      ZT4(Tar.carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, dd, nn, sc, Tar.bx_after(bx, c, nn), mw)

# no zero source: ZX is Unit
def ZXU(src: Tar.Cs, +acc: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +sc: Tar.Sc, +hz: {G0.zcs(src) == False{} : Bool}) -> G0.ZX(src, acc, vo, w, roots0, sc):
  match src:
    case Tar.CsNext{}:
      Unit{}
    case Tar.CsHead{h, len, fd, size, path}:
      Unit{}
    case Tar.CsData{fd, size, at, path}:
      Unit{}
    case Tar.CsPad{left}:
      Unit{}
    case Tar.CsZero{left}:
      Arr.C1.Bool.clash.tf(G0.ZX(Tar.CsZero{left}, acc, vo, w, roots0, sc), hz)
    case Tar.CsDone{}:
      Arr.C1.Bool.clash.tf(G0.ZX(Tar.CsDone{}, acc, vo, w, roots0, sc), hz)

# The Bx at the batch out
# -----------------------

def BXV(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool) -> Tar.Bx:
  Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}}

def BXS(+d0: U32, +bs: List<&2, List<&2, U32>>, +base: U64.U64, +level: U32, +threads: U32) -> Tar.Bx:
  CG3F.K(CG3.nb(Tar.Bx{d0, G0.crcs(0, bs), G0.tots(0, bs), base, False{}, CG5C.Cz(level, threads)}))

def EDD(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +d0: U32, +bs: List<&2, List<&2, U32>>, +base: U64.U64, +level: U32, +threads: U32, +B: Tar.Bx,
    +eKB: {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx}, +eB: {B == BXS(d0, bs, base, level, threads) : Tar.Bx}) -> {dd == d0 : U32}:
  Equal.cong(Tar.Bx, U32, z => Tar.bx_dict(z), CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), BXS(d0, bs, base, level, threads), Equal.trans(Tar.Bx, CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), B, BXS(d0, bs, base, level, threads), eKB, eB))

def ECC(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +d0: U32, +bs: List<&2, List<&2, U32>>, +base: U64.U64, +level: U32, +threads: U32, +B: Tar.Bx,
    +eKB: {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx}, +eB: {B == BXS(d0, bs, base, level, threads) : Tar.Bx}) -> {cc == G0.crcs(0, bs) : U32}:
  Equal.cong(Tar.Bx, U32, z => Tar.bx_crc(z), CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), BXS(d0, bs, base, level, threads), Equal.trans(Tar.Bx, CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), B, BXS(d0, bs, base, level, threads), eKB, eB))

def ETT(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +d0: U32, +bs: List<&2, List<&2, U32>>, +base: U64.U64, +level: U32, +threads: U32, +B: Tar.Bx,
    +eKB: {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx}, +eB: {B == BXS(d0, bs, base, level, threads) : Tar.Bx}) -> {tt == G0.tots(0, bs) : U32}:
  Equal.cong(Tar.Bx, U32, z => Tar.bx_total(z), CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), BXS(d0, bs, base, level, threads), Equal.trans(Tar.Bx, CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), B, BXS(d0, bs, base, level, threads), eKB, eB))

def ECF(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, +d0: U32, +bs: List<&2, List<&2, U32>>, +base: U64.U64, +level: U32, +threads: U32, +B: Tar.Bx,
    +eKB: {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx}, +eB: {B == BXS(d0, bs, base, level, threads) : Tar.Bx}) -> {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg}:
  Equal.cong(Tar.Bx, Tar.Cfg, z => CG8G.kcfg(z), CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), BXS(d0, bs, base, level, threads), Equal.trans(Tar.Bx, CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), B, BXS(d0, bs, base, level, threads), eKB, eB))

# The image's facts after its plain append (GK False's OS)
# --------------------------------------------------------

def OSY(+level: U32, +threads: U32, +L: U32, +w: Fs.World, +roots0: List<&2, String>, -src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +bxi: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.Mt{Tar.SCPlain{src, False{}, sc, bxi}, Tar.Mr{Tar.AArr{Arr.AR.toArr(Pk.packr(G0.DD(level, threads), acc))}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, acc, vo), th, tr, ms, log}, False{}}}))
    -> CG3A.OSI(w, roots0, level, threads, L, src, sc, bxi, acc, vo, ps):
  match om:
    case (+fds, (+eps, os)):
      (fds, (eps, os))

def OSX(+level: U32, +threads: U32, +L: U32, +w: Fs.World, +roots0: List<&2, String>, -src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc,
    +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +ps: M.Ps, +inp: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eo: {o == "/dev/stdout" : String}, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(Pk.lenn(acc), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})))
    -> CG3A.OSI(w, roots0, level, threads, L, src, sc, Tar.bx_after(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), cc, pp), acc, vo, ps):
  +D = G0.DD(level, threads)
  -A0 = Arr.AR.toArr(Pk.packr(D, acc))
  +nm = Hs.utf8(o)
  +bxi = Tar.bx_after(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), cc, pp)
  +eso = Equal.trans(Bool, String.eq(o, "/dev/stdout"), String.eq("/dev/stdout", "/dev/stdout"), True{}, Equal.cong(String, Bool, z => String.eq(z, "/dev/stdout"), o, "/dev/stdout", eo), {==})
  -MR0 = Tar.m_wr(String.eq(o, "/dev/stdout"), True{}, nm, Tar.rb_go(U32.to_nat(pp), Tar.Rb{A0, []}, 0), Tar.OqM{}, ps, inp, vo, th, tr, ms, log)
  -MR1 = {Tar.Mr{Tar.AArr{A0}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, acc, vo), th, tr, ms, log}, False{}} : Tar.Mr}
  +e1 = Equal.cong(Bool, Tar.Mr, b => Tar.m_wr(b, True{}, nm, Tar.rb_go(U32.to_nat(pp), Tar.Rb{A0, []}, 0), Tar.OqM{}, ps, inp, vo, th, tr, ms, log), String.eq(o, "/dev/stdout"), True{}, eso)
  +e2 = CE6.BOUT(D, Arr.BP.lt.trans(D, 23n, 32n, CG3A.H23(level, threads), {==}), acc, pp, hP, hl, hby, nm, Tar.OqM{}, ps, inp, vo, th, tr, ms, log)
  OSY(level, threads, L, w, roots0, src, acc, pp, sc, bxi, ps, inp, vo, th, tr, ms, log, CG8F.TRG(Tar.Mr, MR0, MR1, Equal.trans(Tar.Mr, MR0, Tar.m_wr(True{}, True{}, nm, Tar.rb_go(U32.to_nat(pp), Tar.Rb{A0, []}, 0), Tar.OqM{}, ps, inp, vo, th, tr, ms, log), MR1, e1, e2),
    r => CE9.OM(w, roots0, CE19.C0(level, threads), D, L, Tar.Mt{Tar.SCPlain{src, False{}, sc, bxi}, r}), om))

# Sizes
# -----

# the sink plus 16 below the room, from pp <= L and 16 + L < Bd(D)
def HLA(+level: U32, +threads: U32, +acc: List<&2, U32>, +pp: U32, +L: U32, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.lenn(acc), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}:
  +A = Pk.lenn(acc)
  +TL = U32.to_nat(L)
  +h1 = Nt.le.rw(A, U32.to_nat(pp), TL, Equal.sym(Nat, U32.to_nat(pp), A, hP), hpl)
  +h2 = Nt.add.le.l(A, TL, 16n, h1)
  +h3 = Nt.le.rwb(Nat.add(A, 16n), Nat.add(TL, 16n), Nat.add(16n, TL), Nt.add.comm(TL, 16n), h2)
  Nt.lelt(Nat.add(A, 16n), Nat.add(16n, TL), Lk.Bd(G0.DD(level, threads)), h3, hBL)

# a non-final first batch holds 32 KiB: it ends past L0 - 266241 >= 32768
def H32C(b: Bool, +level: U32, +threads: U32, +acc: List<&2, U32>, +pp: U32, +L: U32, +eb: {Nat.is_lt(Pk.lenn(acc), 32768n) == b : Bool}, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat},
    +eL: {L == CE19.L0(level, threads) : U32}, +hbnd: {U32.is_lt(L, (pp + 266241 : U32)) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(acc), 32768n) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +D = G0.DD(level, threads)
      +L0 = CE19.L0(level, threads)
      +X = U32.to_nat(pp)
      +TL = U32.to_nat(L)
      +hx = Equal.trans(Bool, Nat.is_lt(X, 32768n), Nat.is_lt(Pk.lenn(acc), 32768n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32768n), X, Pk.lenn(acc), hP), eb)
      +e299 = Pk.eq.true(Nat.add(266241n, 32768n), 299009n, {==})
      +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(266241n, X), 299009n), Nat.is_lt(Nat.add(266241n, X), Nat.add(266241n, 32768n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(266241n, X), z), 299009n, Nat.add(266241n, 32768n), Equal.sym(Nat, Nat.add(266241n, 32768n), 299009n, e299)),
        Equal.trans(Bool, Nat.is_lt(Nat.add(266241n, X), Nat.add(266241n, 32768n)), Nat.is_lt(X, 32768n), True{}, Arr.V.Lt.sh(266241n, X, 32768n), hx))
      +h1b = Equal.trans(Bool, Nat.is_lt(Nat.add(X, 266241n), 299009n), Nat.is_lt(Nat.add(266241n, X), 299009n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 299009n), Nat.add(X, 266241n), Nat.add(266241n, X), Nt.add.comm(X, 266241n)), h1)
      +hck = CE19.NOTT(U32.is_lt(L0, 299009), Arr.BP.and.r(U32.is_lt(Tar.cfg_depth(CE19.C0(level, threads)), 23), Bool.not(U32.is_lt(L0, 299009)), G1.CKN(level, threads)))
      +hckL = CG8F.TRG(U32, L0, L, Equal.sym(U32, L, L0, eL), z => {U32.is_lt(z, 299009) == False{} : Bool}, hck)
      +hL0 = Equal.trans(Bool, Nat.is_lt(TL, 299009n), Nat.is_lt(TL, U32.to_nat(299009)), False{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(TL, z), 299009n, U32.to_nat(299009), Equal.sym(Nat, U32.to_nat(299009), 299009n, Pk.eq.true(U32.to_nat(299009), 299009n, {==}))),
        Nt.u.nlt(L, 299009, hckL))
      +hle = Nt.ge.lt(TL, 299009n, hL0)
      +hXL = Nt.lt.le(299009n, Nat.add(X, 266241n), TL, h1b, hle)
      +hXB = Arr.BP.lt.trans(Nat.add(X, 266241n), TL, Lk.Bd(D), hXL, Nt.lt.k(16n, TL, Lk.Bd(D), hBL))
      +eU = Lk.uadd(D, Arr.BP.lt.trans(D, 23n, 30n, CG3A.H23(level, threads), {==}), pp, 266241, X, 266241n, {==}, Pk.eq.true(U32.to_nat(266241), 266241n, {==}), hXB)
      +hb3 = Equal.trans(Bool, Nat.is_lt(TL, Nat.add(X, 266241n)), Nat.is_lt(TL, U32.to_nat((pp + 266241 : U32))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(TL, z), Nat.add(X, 266241n), U32.to_nat((pp + 266241 : U32)), Equal.sym(Nat, U32.to_nat((pp + 266241 : U32)), Nat.add(X, 266241n), eU)),
        Nt.u.lt(L, (pp + 266241 : U32), hbnd))
      Arr.C1.Bool.clash.tf({Nat.is_lt(Pk.lenn(acc), 32768n) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(TL, Nat.add(X, 266241n)), False{}, Equal.sym(Bool, Nat.is_lt(TL, Nat.add(X, 266241n)), True{}, hb3), Arr.V.Lt.asym(Nat.add(X, 266241n), TL, hXL)))

# The batch out, fin False, with xs found
# ---------------------------------------

# two copies of a source (a Cs is not Data: each use is its own copy)
def SD(-src: Tar.Cs) -> Type:
  Sigma<&1, &1, Tar.Cs, s1 => Sigma<&1, &1, Tar.Cs, s2 => Sigma<&1, &1, {s1 == src : Tar.Cs}, _ => {s2 == src : Tar.Cs}>>>

def DUP(src: Tar.Cs) -> SD(src):
  match src:
    case Tar.CsNext{}:
      (Tar.CsNext{}, (Tar.CsNext{}, ({==}, {==})))
    case Tar.CsHead{+h, +len, +fd, +size, +path}:
      (Tar.CsHead{h, len, fd, size, path}, (Tar.CsHead{h, len, fd, size, path}, ({==}, {==})))
    case Tar.CsData{+fd, +size, +at, +path}:
      (Tar.CsData{fd, size, at, path}, (Tar.CsData{fd, size, at, path}, ({==}, {==})))
    case Tar.CsPad{+left}:
      (Tar.CsPad{left}, (Tar.CsPad{left}, ({==}, {==})))
    case Tar.CsZero{+left}:
      (Tar.CsZero{left}, (Tar.CsZero{left}, ({==}, {==})))
    case Tar.CsDone{}:
      (Tar.CsDone{}, (Tar.CsDone{}, ({==}, {==})))

def MW0(+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}

def TBEZ(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    -src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +xs: List<&2, U32>, +eacc: {acc == Lk.rev_onto(xs, rc) : List<&2, U32>},
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool}, +hxb: {Nat.is_lt(182n, Pk.lenn(xs)) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hla: {Nat.is_lt(Nat.add(Pk.lenn(acc), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +h32: {Nat.is_lt(Pk.lenn(acc), 32768n) == False{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})),
    +hnz: {G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log))) == False{} : Bool},
    dpp: SD(src))
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match dpp:
    case (s1, (s2, (+e1, +e2))):
      -LU = List<&2, U32>
      +D = G0.DD(level, threads)
      +Rr = Lk.rev_onto(xs, rc)
      +BX = BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
      +bxi = Tar.bx_after(CG3.nb(BX), cc, pp)
      +hPR = CG8F.TRG(LU, acc, Rr, eacc, a => {U32.to_nat(pp) == Pk.lenn(a) : Nat}, hP)
      +hpay = CG3A.HPAY(threads, rc, xs, pp, L, hLim, hPR, hpl)
      +eo = Equal.cong(Tar.Cfg, String, z => Tar.cfg_out(z), Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, CG5C.Cz(level, threads), ecf)
      +hl = Arr.V.Lt.mono(Pk.lenn(acc), 16n, Lk.Bd(D), hla)
      +hz0 = Equal.trans(Bool, G0.zcs(src), G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, False{}, sc, BX), (MW0(ps, inp, out, th, tr, ms, log)))), False{},
        Equal.sym(Bool, G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, False{}, sc, BX), (MW0(ps, inp, out, th, tr, ms, log)))), G0.zcs(src),
          ZT3(Crc32.fast(Arr.AR.toArr(Pk.packr(D, acc)), dd, (pp - dd : U32), cc), src, dd, (pp - dd : U32), pp, sc, BX, (MW0(ps, inp, out, th, tr, ms, log)))), hnz)
      %Equal.sym(Tar.Cfg, Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch}, CG5C.Cz(level, threads), ecf) : G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, False{}, sc, Tar.Bx{dd, cc, tt, bb, bad, _}), (MW0(ps, inp, out, th, tr, ms, log))), w, roots0, L)
      (xs, (False{}, CG8F.TRG(LU, Rr, acc, Equal.sym(LU, acc, Rr, eacc), a => CG3A.TBPF(level, threads, bs, xs, out, vo, w, roots0, L, src, a, pp, sc, CG3A.CZB(dd, cc, tt, bb, bad, level, threads), ps, inp, th, tr, ms, log, bxi), CG8F.TRG(Tar.Cs, s2, src, e2, s => CG3A.TBPF(level, threads, bs, xs, out, vo, w, roots0, L, s, Rr, pp, sc, CG3A.CZB(dd, cc, tt, bb, bad, level, threads), ps, inp, th, tr, ms, log, bxi), CG3A.TBCF(level, threads, bs, rc, out, vo, w, roots0, L, xs, s2, pp, sc, dd, cc, tt, bb, bad, ps, inp, th, tr, ms, log, bxi, hO, hH, hC, hfit, ecc, ett, hdd, hpay, hbm, hxb)))(hP, hla, h32, hby, OSX(level, threads, L, w, roots0, src, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, ps, inp, vo, th, tr, ms, log, eo, hP, hl, hby, om), CG8F.TRG(Tar.Cs, s1, src, e1, s => G0.ZX(s, acc, vo, w, roots0, sc), ZXU(s1, acc, vo, w, roots0, sc, CG8F.TRG(Tar.Cs, src, s1, Equal.sym(Tar.Cs, s1, src, e1), s => {G0.zcs(s) == False{} : Bool}, hz0))))))

# xs found: the sink is the dictionary then xs, reversed
def TBEX(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    ex: CG3G.EXR(acc, rc),
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool},
    +ecc: {cc == G0.crcs(0, bs) : U32}, +ett: {tt == G0.tots(0, bs) : U32},
    +ecf: {Tar.Cfg{True{}, v, o, l, dp, cp, pl, ch} == CG5C.Cz(level, threads) : Tar.Cfg},
    +hdd: {U32.to_nat(dd) == Pk.lenn(rc) : Nat},
    +hLim: {U32.to_nat(L) == Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))) : Nat},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hla: {Nat.is_lt(Nat.add(Pk.lenn(acc), 16n), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    +h32: {Nat.is_lt(Pk.lenn(acc), 32768n) == False{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +hbnd: {U32.is_lt(L, (pp + 266241 : U32)) == True{} : Bool},
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(G0.DD(level, threads))) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})),
    +hnz: {G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log))) == False{} : Bool})
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match ex:
    case (+xs, +eacc):
      +hPR = CG8F.TRG(List<&2, U32>, acc, Lk.rev_onto(xs, rc), eacc, a => {U32.to_nat(pp) == Pk.lenn(a) : Nat}, hP)
      +hxb = CG3A.XBIG(Nat.is_lt(182n, Pk.lenn(xs)), level, threads, rc, xs, pp, L, {==}, hLim, hPR, hbnd, hBL)
      TBEZ(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, src, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, xs, eacc,
        hO, hH, hC, hfit, hbm, hxb, ecc, ett, ecf, hdd, hLim, hP, hpl, hla, h32, hby, om, hnz, DUP(src))

# The two GSD cases
# -----------------

# the common arguments of TBS0 / TBS1 (fin False, gz on, the frame's facts)
def TBSD(sd: Bool, +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    +hO: {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>},
    +hH: {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>},
    +hC: {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>},
    +hfit: {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, +hbm: {G0.bmin(bs) == True{} : Bool}, +hbr: {BL.bytes_ok(rc) == True{} : Bool}, +base: U64.U64,
    gsd: G0.GSD(sd, level, threads, bs, rc, L, T0, w0, B, base),
    +hw: {CG3G.WL(G0.DD(level, threads), Pk.packr(G0.DD(level, threads), acc), w0) == CG3G.WL(G0.DD(level, threads), T0, w0) : List<&2, U32>},
    +eKB: {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx},
    +hq: {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +hbnd: {U32.is_lt(L, (pp + 266241 : U32)) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})),
    +hnz: {G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log))) == False{} : Bool})
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match sd:
    case False{}:
      match gsd:
        case (+erc, (+eT0, (+ew0, (+eL, +eB)))):
          +D = G0.DD(level, threads)
          -LU = List<&2, U32>
          +A = Pk.lenn(acc)
          +TL = U32.to_nat(L)
          +edd = EDD(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +ecc = ECC(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +ett = ETT(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +ecf = ECF(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 0, bs, base, level, threads, B, eKB, eB)
          +hd0 = Equal.sym(Nat, Pk.lenn(rc), U32.to_nat(0), Equal.cong(LU, Nat, z => Pk.lenn(z), rc, [], erc))
          +hdd = Equal.trans(Nat, U32.to_nat(dd), U32.to_nat(0), Pk.lenn(rc), Equal.cong(U32, Nat, z => U32.to_nat(z), dd, 0, edd), hd0)
          +hr = CG8F.TRG(LU, [], rc, Equal.sym(LU, rc, [], erc), z => {Nat.is_lt(Pk.lenn(z), 1n+32768n) == True{} : Bool}, {==})
          +hLim = Equal.trans(Nat, TL, U32.to_nat(CE19.L0(level, threads)), Nat.add(Pk.lenn(rc), U32.to_nat(CG3A.PY(threads))),
            Equal.cong(U32, Nat, z => U32.to_nat(z), L, CE19.L0(level, threads), eL), CG3A.HLIM(threads, 0, rc, hd0, hr))
          +cbl = CE19.CBL(Tar.cfg_depth(CE19.C0(level, threads)), CE19.L0(level, threads), CE19.CK(level, threads))
          +hBL = CG8F.TRG(U32, CE19.L0(level, threads), L, Equal.sym(U32, L, CE19.L0(level, threads), eL), z => {Nat.is_lt(Nat.add(16n, U32.to_nat(z)), Lk.Bd(D)) == True{} : Bool}, cbl)
          +hla = HLA(level, threads, acc, pp, L, hP, hpl, hBL)
          +h32 = H32C(Nat.is_lt(A, 32768n), level, threads, acc, pp, L, {==}, hP, eL, hbnd, hBL)
          +xs = Lk.rev_onto(acc, [])
          +eacc = Equal.trans(LU, acc, Lk.rev_onto(xs, []), Lk.rev_onto(xs, rc), Equal.sym(LU, Lk.rev_onto(xs, []), acc, CG7.RR0(acc)),
            Equal.cong(LU, LU, z => Lk.rev_onto(xs, z), [], rc, Equal.sym(LU, rc, [], erc)))
          TBEX(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, src, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, (xs, eacc),
            hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hP, hpl, hla, h32, hby, hbnd, hBL, om, hnz)
    case True{}:
      match gsd:
        case (+elr, (+eT0, (+ew0, (+eL, +eB)))):
          +D = G0.DD(level, threads)
          -LU = List<&2, U32>
          +A = Pk.lenn(acc)
          +TL = U32.to_nat(L)
          +edd = EDD(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +ecc = ECC(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +ett = ETT(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +ecf = ECF(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, 32768, bs, base, level, threads, B, eKB, eB)
          +R = Pk.lenn(rc)
          +hd0 = Equal.trans(Nat, U32.to_nat(32768), 32768n, R, Pk.eq.true(U32.to_nat(32768), 32768n, {==}), Equal.sym(Nat, R, 32768n, elr))
          +hdd = Equal.trans(Nat, U32.to_nat(dd), U32.to_nat(32768), R, Equal.cong(U32, Nat, z => U32.to_nat(z), dd, 32768, edd), hd0)
          +hr = CG8F.TRG(Nat, 32768n, R, Equal.sym(Nat, R, 32768n, elr), z => {Nat.is_lt(z, 1n+32768n) == True{} : Bool}, Nt.le.refl(32768n))
          +hLim = Equal.trans(Nat, TL, U32.to_nat(CG5C.L1(level, threads)), Nat.add(R, U32.to_nat(CG3A.PY(threads))),
            Equal.cong(U32, Nat, z => U32.to_nat(z), L, CG5C.L1(level, threads), eL), CG3A.HLIM(threads, 32768, rc, hd0, hr))
          +dep = Tar.cfg_depth(CE19.C0(level, threads))
          +L1 = CG5C.L1(level, threads)
          +hok = Arr.BP.and.l(CE19.cfgok(dep, L1), Bool.and(Bool.not(U32.is_lt(L1, 32768)), U32.is_lt(12, dep)), CG5C.CK1(level, threads))
          +cbl = CE19.CBL(dep, L1, hok)
          +hBL = CG8F.TRG(U32, L1, L, Equal.sym(U32, L, L1, eL), z => {Nat.is_lt(Nat.add(16n, U32.to_nat(z)), Lk.Bd(D)) == True{} : Bool}, cbl)
          +hla = HLA(level, threads, acc, pp, L, hP, hpl, hBL)
          +hq8 = CG8F.TRG(Nat, w0, 8192n, ew0, n => {Nat.is_lt(n, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}, hq)
          +h32 = CG8F.TRG(Nat, U32.to_nat(pp), A, hP, z => {Nat.is_lt(z, 32768n) == False{} : Bool}, CG8G.Q4L(U32.to_nat(pp), hq8))
          +hk = CG8F.TRG(Nat, 32768n, R, Equal.sym(Nat, R, 32768n, elr), z => {Nat.is_lt(A, z) == False{} : Bool}, h32)
          +hw1 = CG8F.TRG(Arr.D.BT, T0, Pk.packr(D, rc), eT0, t => {CG3G.WL(D, Pk.packr(D, acc), w0) == CG3G.WL(D, t, w0) : LU}, hw)
          +hw2 = CG8F.TRG(Nat, w0, 8192n, ew0, n => {CG3G.WL(D, Pk.packr(D, acc), n) == CG3G.WL(D, Pk.packr(D, rc), n) : LU}, hw1)
          +hN = Equal.trans(Nat, Nat.double(Nat.double(8192n)), 32768n, R, Pk.eq.true(Nat.double(Nat.double(8192n)), 32768n, {==}), Equal.sym(Nat, R, 32768n, elr))
          +hlA = Arr.V.Lt.mono(A, 16n, Lk.Bd(D), hla)
          +hRL = Equal.trans(Bool, Nat.is_lt(R, 1n+TL), Nat.is_lt(R, 1n+Nat.add(R, U32.to_nat(CG3A.PY(threads)))), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(R, 1n+z), TL, Nat.add(R, U32.to_nat(CG3A.PY(threads))), hLim), Nt.le.addr(R, U32.to_nat(CG3A.PY(threads))))
          +hlr = Nt.lelt(R, TL, Lk.Bd(D), hRL, Nt.lt.k(16n, TL, Lk.Bd(D), hBL))
          TBEX(level, threads, bs, rc, out, vo, w, roots0, L, ps, inp, th, tr, ms, log, src, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch, CG3G.F2(D, acc, rc, 8192n, hw2, hN, hk, hlA, hlr, hby, hbr),
            hO, hH, hC, hfit, hbm, ecc, ett, ecf, hdd, hLim, hP, hpl, hla, h32, hby, hbnd, hBL, om, hnz)

# The batch out at gz on, fin False: the frame (cg8g BXF) then the GSD cases
# --------------------------------------------------------------------------

def TBF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +o: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool,
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B),
    bf: Sigma<&1, &1, CG8A.TBJT(G0.DD(level, threads), T0, w0, L, B, acc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), _ => Sigma<&1, &1, {CG3F.K(CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))) == B : Tar.Bx}, _ => {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}>>,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +hbnd: {U32.is_lt(L, (pp + 266241 : U32)) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, CG3.nb(BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch))), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})),
    +hnz: {G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log))) == False{} : Bool})
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, False{}, sc, BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)), MW0(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match g:
    case (+hfit, (+hbm, (+hO, (+hH, (+hC, (+hbr, (+base, (sd, gsd)))))))):
      match bf:
        case ((+hw, jr), (+eKB, +hq)):
              TBSD(sd, level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, ps, inp, th, tr, ms, log, src, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
                hO, hH, hC, hfit, hbm, hbr, base, gsd, hw, eKB, hq, hP, hpl, hby, hbnd, om, hnz)

# the Bx's fields and flags: gz off clashes with hz, a final batch with hnz
def TBB(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +sc: Tar.Sc, +bx: Tar.Bx, fin: Bool,
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B),
    +hz: {G0.gzt(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, bx), MW0(ps, inp, out, th, tr, ms, log))) == True{} : Bool},
    +hnz: {G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, bx), MW0(ps, inp, out, th, tr, ms, log))) == False{} : Bool},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hpl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hby: {BL.bytes_ok(acc) == True{} : Bool},
    +hbnd: {CG3S.BND(fin, pp, L) == True{} : Bool},
    om: CE9.OM(w, roots0, CE19.C0(level, threads), G0.DD(level, threads), L, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, CG3.nb(bx)), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})),
    fg: CG3F.FG(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, CG3.nb(bx)), G0.DD(level, threads), T0, w0, L, B, U))
    -> G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, bx), MW0(ps, inp, out, th, tr, ms, log)), w, roots0, L):
  match bx:
    case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{gz, +v, +o, +l, +dp, +cp, +pl, +ch}:
          match gz:
            case False{}:
              Arr.C1.Bool.clash.ft(G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, fin, sc, Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, o, l, dp, cp, pl, ch}}), (MW0(ps, inp, out, th, tr, ms, log))), w, roots0, L), hz)
            case True{}:
              match fin:
                case True{}:
                  +BX = BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
                  +zt = ZT2(Crc32.fast(Arr.AR.toArr(Pk.packr(G0.DD(level, threads), acc)), dd, (pp - dd : U32), cc), src, dd, (pp - dd : U32), pp, sc, BX, (MW0(ps, inp, out, th, tr, ms, log)))
                  Arr.C1.Bool.clash.tf(G0.TBO(level, threads, bs, Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, True{}, sc, BX), (MW0(ps, inp, out, th, tr, ms, log))), w, roots0, L),
                    Equal.trans(Bool, True{}, G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, True{}, sc, BX), (MW0(ps, inp, out, th, tr, ms, log)))), False{},
                      Equal.sym(Bool, G0.zsrc(Tar.m_turn(CG3.TBG(src, Pk.packr(G0.DD(level, threads), acc), U32.shln(1, G0.DD(level, threads)), pp, True{}, sc, BX), (MW0(ps, inp, out, th, tr, ms, log)))), True{}, zt), hnz))
                case False{}:
                  +BX = BXV(dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch)
                  TBF(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, ps, inp, th, tr, ms, log, src, acc, pp, sc, dd, cc, tt, bb, bad, v, o, l, dp, cp, pl, ch,
                    g, CG8G.BXF(G0.DD(level, threads), T0, w0, L, B, U, src, acc, pp, False{}, sc, BX, fg), hP, hpl, hby, hbnd, om, hnz)

# LXEF False's fields, the goal at the turn
def TB1(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, -tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B), +hz: {G0.gzt(tm) == True{} : Bool}, +hnz: {G0.zsrc(tm) == False{} : Bool},
    x: CG8C.LXEF(False{}, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U))
    -> G0.TBO(level, threads, bs, tm, w, roots0, L):
  match x:
    case (src, (+acc, (+pp, (fin, (+sc, (+bx, (+etm, ((+hP, (+hpl, +hby)), (+hbnd, (om, fg)))))))))):
      +D = G0.DD(level, threads)
      -T = Tar.m_turn(CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), MW0(ps, inp, out, th, tr, ms, log))
      +hz2 = CG8F.TRG(Tar.Mt, tm, T, etm, t => {G0.gzt(t) == True{} : Bool}, hz)
      +hnz2 = CG8F.TRG(Tar.Mt, tm, T, etm, t => {G0.zsrc(t) == False{} : Bool}, hnz)
      CG8F.TRG(Tar.Mt, T, tm, Equal.sym(Tar.Mt, tm, T, etm), t => G0.TBO(level, threads, bs, t, w, roots0, L), TBB(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, ps, inp, th, tr, ms, log, src, acc, pp, sc, bx, fin, g, hz2, hnz2, hP, hpl, hby, hbnd, om, fg))

# (TB) the batch out at cg8c LXEF False
def TBE_MK() -> G0.TBET():
  level => threads => bs => rc => out => vo => w => roots0 => L => T0 => w0 => B => U => tm => ps => inp => th => tr => ms => log => g => hz => hnz => x =>
    TB1(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, tm, ps, inp, th, tr, ms, log, g, hz, hnz, x)
