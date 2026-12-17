# tar_gz_bad, layer 1f: the gzip source over the archive FILE, damaged.
# A file's reader is told the size up front (core's x_gz: gz_start(a, k,
# size, 1048576)), so its states are not sched.bend's Reach states (gzr1's
# RQ, the standard input's). As xf16-xf18 do for a good file, the run
# carries gzip-frame's invariant J (gq2) with the reader's size |z| (xf17's
# gsz), here in the damage's run mode K (as gq7's SRA picks it): FK<z, q>,
# tar's request q is ga(v) for such a state. From there:
#   FKW: a window handed back is the next request (gq7's JW2) or damage
#     (GBad of a bad status); a done state is impossible (gq7's JD2).
#   FKY: the source never asks to yield (gq1's JNG).
#   FKF: a fill answered from the file (core's SOFeed: gz_fed with the
#     count asked, xf17's AFF) keeps FK (gq7's JF2, xf17's GSF).
#   FKE: every window tar sees has eof False (gzr1's EOFD, JD2).
#   FK0: the file's start (core x_gz's gz_start over z's first k bytes)
#     has FK in the run mode of tar_gz_bad's damage (xf16's FJ0).
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ./gzr2.bend as R2
import ./xf16.bend as XF16
import ./xf17.bend as XF17
import ./xf18.bend as XF18
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gq1.bend as Gq1
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/gzip-frame/proof/gq7.bend as Gq7
import ../../bend2-libs/gzip-frame/proof/gdt.bend as Gt
import ../../bend2-libs/gzip-frame/proof/gdu.bend as Gu
import ../../bend2-libs/gzip-frame/proof/gzwf.bend as Wf
import ../../bend2-libs/deflate/proof/spec.bend as S
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# tar's request q over a state with J in a damage mode K, the file's size
type FK<-z: List<&2, U32>, -q: Rr.Gq> is Type:
  FK{K: R4.Km, hk: {R4.isok(K) == False{} : Bool}, out: List<&2, U32>, hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, v: Sc.Sv, b: U64.U64, c: Nat, j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), e: {q == GZR1.ga(v) : Rr.Gq}, hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}}

# a window handed back: the next request, or damage
type FKO<-z: List<&2, U32>, -q: Rr.Gq> is Type:
  FKk{f: FK<z, q>}
  FKb{st: Rr.Rs, hb: {GZR1.isbad(st) == True{} : Bool}, e: {q == Rr.GBad{st} : Rr.Gq}}

# J moved along an equation of states (any mode)
def JTK(+K: R4.Km, -a: Sc.Sv, -b2: Sc.Sv, +e: {a == b2 : Sc.Sv}, +z: List<&2, U32>, +out: List<&2, U32>, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), a, b, c)) -> Gq2.J(K, z, out, Rr.out_lim(), b2, b, c):
  %e : Gq2.J(K, z, out, Rr.out_lim(), _, b, c)
  j

# FK of an equal request
def FKT(+z: List<&2, U32>, -q1: Rr.Gq, -q2: Rr.Gq, +e: {q1 == q2 : Rr.Gq}, f: FK<z, q1>) -> FK<z, q2>:
  match f:
    case FK{+K, +hk, +out, +hz, v, +b, +c, +j, +e1, +hs}:
      FK{K, hk, out, hz, v, b, c, j, Equal.trans(Rr.Gq, q2, q1, GZR1.ga(v), Equal.sym(Rr.Gq, q1, q2, e), e1), hs}

# a state with J in a damage mode is not done
def NDK(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, -v: Sc.Sv, w: Sc.Sv, +ew: {w == v : Sc.Sv}, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), +hd: {Sc.done(v) == True{} : Bool}) -> Empty:
  +nd = Gq7.JD2(K, hk, z, out, Rr.out_lim(), {==}, w, b, c, JTK(K, v, w, Equal.sym(Sc.Sv, w, v, ew), z, out, b, c, j))
  +hd2 = Equal.trans(Bool, Sc.done(w), Sc.done(v), True{}, Equal.cong(Sc.Sv, Bool, y => Sc.done(y), w, v, ew), hd)
  Arr.C1.Bool.clash.ft(Empty, Equal.trans(Bool, False{}, Sc.done(w), True{}, Equal.sym(Bool, Sc.done(w), False{}, nd), hd2))

# A window handed back
# --------------------

def FKW.f(+z: List<&2, U32>, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, w5: Sc.Sv, w6: Sc.Sv, +e5: {w5 == v : Sc.Sv}, +e6: {w6 == v : Sc.Sv}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -w3: Sc.Sv, +e3: {w3 == v : Sc.Sv}, -w4: Sc.Sv, -q: Rr.Gq, +s: U32, +b: U64.U64, +c: Nat,
    +ew: {q == GZR1.ga(Sc.win(w3, s, Rr.out_lim())) : Rr.Gq},
    jw: Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq2.J(K, z, out, Rr.out_lim(), Sc.win(w5, s, Rr.out_lim()), bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(w4), s)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(w4), s), 0))) : Nat}>>>>)
    -> FKO<z, q>:
  match jw:
    case (+bW, r0):
      match r0:
        case (+cW, r1):
          match r1:
            case (+jW, r2):
              +e35 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.win(y, s, Rr.out_lim()), w3, w5, XF18.EE(w3, w5, v, e3, e5))
              +e65 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.win(y, s, Rr.out_lim()), w6, w5, XF18.EE(w6, w5, v, e6, e5))
              +hs6 = XF18.ST(v, w6, Equal.sym(Sc.Sv, w6, v, e6), Pk.lenn(z), hs)
              +hsw = Equal.trans(Nat, U64.to_nat(XF17.gsz(Sc.win(w6, s, Rr.out_lim()))), U64.to_nat(XF17.gsz(w6)), Pk.lenn(z), Equal.cong(U64.U64, Nat, y => U64.to_nat(y), XF17.gsz(Sc.win(w6, s, Rr.out_lim())), XF17.gsz(w6), XF17.GSW(w6, s, Rr.out_lim())), hs6)
              FKk{FK{K, hk, out, hz, Sc.win(w5, s, Rr.out_lim()), bW, cW, jW, XF18.QT(q, Sc.win(w3, s, Rr.out_lim()), Sc.win(w5, s, Rr.out_lim()), ew, e35), XF18.ST(Sc.win(w6, s, Rr.out_lim()), Sc.win(w5, s, Rr.out_lim()), e65, Pk.lenn(z), hsw)}}

def FKW.k(+z: List<&2, U32>, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, -w3: Sc.Sv, w4: Sc.Sv, w5: Sc.Sv, w6: Sc.Sv, +e3: {w3 == v : Sc.Sv}, +e4: {w4 == v : Sc.Sv}, +e5: {w5 == v : Sc.Sv}, +e6: {w6 == v : Sc.Sv},
    +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -q: Rr.Gq, +s: U32, wr: GZR1.WR<w3, s, q>)
    -> FKO<z, q>:
  match wr:
    case GZR1.WFull{+hf, +ew}:
      +hf4 = Equal.trans(Rr.Rs, Sc.status(w4), Sc.status(w3), Rr.RFull{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w4, w3, XF18.EE(w4, w3, v, e4, e3)), hf)
      +hv = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.win(y, s, Rr.out_lim()), w5, w4, XF18.EE(w5, w4, v, e5, e4))
      FKW.f(z, K, hk, out, hz, v, w5, w6, e5, e6, hs, w3, e3, w4, q, s, b, c, ew, Gq7.JW2(K, z, out, hz, Rr.out_lim(), {==}, Sc.win(w5, s, Rr.out_lim()), w4, b, c, JTK(K, v, w4, Equal.sym(Sc.Sv, w4, v, e4), z, out, b, c, j), s, hf4, hv))
    case GZR1.WDone{+hd}:
      +hdv = Equal.trans(Bool, Sc.done(v), Sc.done(w3), True{}, Equal.cong(Sc.Sv, Bool, y => Sc.done(y), v, w3, Equal.sym(Sc.Sv, w3, v, e3)), hd)
      Empty.absurd(FKO<z, q>, NDK(K, hk, z, out, v, w4, e4, b, c, j, hdv))
    case GZR1.WBad{st, +hb, +e}:
      FKb{st, hb, e}

def FKW.c(+z: List<&2, U32>, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat},
    +t: Arr.D.BT, +n: U32, -eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{Arr.AR.toArr(t), n, eof, gs} : Rr.Gq}, +s: U32)
    -> FKO<z, Tar.gz_next(Arr.AR.toArr(t), gs, Rr.drop_for(n, s))>:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GWin{Arr.AR.toArr(t), n, eof, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh3 = Equal.trans(Rr.Gq, GZR1.ga(w3), GZR1.ga(v), Rr.GWin{Arr.AR.toArr(t), n, eof, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w3, v, e3), hv)
      FKW.k(z, K, hk, out, hz, v, w3, w4, w5, w6, e3, e4, e5, e6, b, c, j, hs, Tar.gz_next(Arr.AR.toArr(t), gs, Rr.drop_for(n, s)), s, GZR1.AW(w3, t, n, eof, gs, hh3, s))

# Exported: a window handed back (core's refill on the CGz source)
def FKW(+z: List<&2, U32>, -q: Rr.Gq, fk: FK<z, q>, +t: Arr.D.BT, +n: U32, -eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{Arr.AR.toArr(t), n, eof, gs} : Rr.Gq}, +s: U32)
    -> FKO<z, Tar.gz_next(Arr.AR.toArr(t), gs, Rr.drop_for(n, s))>:
  match fk:
    case FK{+K, +hk, +out, +hz, v, +b, +c, +j, +e, +hs}:
      FKW.c(z, K, hk, out, hz, v, XF18.CPJ(K, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, t, n, eof, gs, h, s)

# A window tar sees has eof False
# -------------------------------

def FKE.c(+z: List<&2, U32>, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, -a: Array<U32>, -n: U32, -gs: Rr.Gs, +h: {q == Rr.GWin{a, n, True{}, gs} : Rr.Gq}) -> Empty:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GWin{a, n, True{}, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GWin{a, n, True{}, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), hv)
      +hd1 = GZR1.EOFD(w1, a, n, gs, hh1)
      +hdv = Equal.trans(Bool, Sc.done(v), Sc.done(w1), True{}, Equal.cong(Sc.Sv, Bool, y => Sc.done(y), v, w1, Equal.sym(Sc.Sv, w1, v, e1)), hd1)
      NDK(K, hk, z, out, v, w2, e2, b, c, j, hdv)

def FKE.t(+z: List<&2, U32>, -q: Rr.Gq, fk: FK<z, q>, -a: Array<U32>, -n: U32, -gs: Rr.Gs, +h: {q == Rr.GWin{a, n, True{}, gs} : Rr.Gq}) -> Empty:
  match fk:
    case FK{+K, +hk, +out, +hz, v, +b, +c, +j, +e, +hs}:
      FKE.c(z, K, hk, out, v, XF18.CPJ(K, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, a, n, gs, h)

# Exported: every window tar sees has eof False
def FKE(+z: List<&2, U32>, -q: Rr.Gq, fk: FK<z, q>, -a: Array<U32>, -n: U32, eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{a, n, eof, gs} : Rr.Gq}) -> Pair(FK<z, q>, {eof == False{} : Bool}):
  match eof:
    case False{}:
      (fk, {==})
    case True{}:
      Empty.absurd(Pair(FK<z, q>, {True{} == False{} : Bool}), FKE.t(z, q, fk, a, n, gs, h))

# A fill answered from the file
# -----------------------------

def FKF.k(+z: List<&2, U32>, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, -w1: Sc.Sv, w3: Sc.Sv, w4: Sc.Sv, w5: Sc.Sv, +e1: {w1 == v : Sc.Sv}, +e3: {w3 == v : Sc.Sv}, +e4: {w4 == v : Sc.Sv}, +e5: {w5 == v : Sc.Sv},
    +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -q: Rr.Gq,
    p: Pair({Sc.status(w1) == Rr.RIn{} : Rr.Rs}, {q == GZR1.ga(Sc.feed(w1, z, Rr.out_lim())) : Rr.Gq}))
    -> FK<z, q>:
  match p:
    case (+hf1, +ea):
      +hf3 = Equal.trans(Rr.Rs, Sc.status(w3), Sc.status(w1), Rr.RIn{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w3, w1, XF18.EE(w3, w1, v, e3, e1)), hf1)
      +hv = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w4, w3, XF18.EE(w4, w3, v, e4, e3))
      +e14 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w1, w4, XF18.EE(w1, w4, v, e1, e4))
      +e54 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w5, w4, XF18.EE(w5, w4, v, e5, e4))
      +hs5 = XF17.GSF(w5, z, Rr.out_lim(), XF18.ST(v, w5, Equal.sym(Sc.Sv, w5, v, e5), Pk.lenn(z), hs))
      FK{K, hk, out, hz, Sc.feed(w4, z, Rr.out_lim()), b, 1n+c, Gq7.JF2(K, z, out, hz, Rr.out_lim(), {==}, Sc.feed(w4, z, Rr.out_lim()), w3, b, c, JTK(K, v, w3, Equal.sym(Sc.Sv, w3, v, e3), z, out, b, c, j), hf3, hv),
        XF18.QT(q, Sc.feed(w1, z, Rr.out_lim()), Sc.feed(w4, z, Rr.out_lim()), ea, e14), XF18.ST(Sc.feed(w5, z, Rr.out_lim()), Sc.feed(w4, z, Rr.out_lim()), e54, Pk.lenn(z), hs5)}

def FKF.c(+z: List<&2, U32>, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat},
    +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> FK<z, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs)>:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), hv)
      +hs1 = XF18.ST(v, w1, Equal.sym(Sc.Sv, w1, v, e1), Pk.lenn(z), hs)
      FKF.k(z, K, hk, out, hz, v, w1, w3, w4, w5, e1, e3, e4, e5, b, c, j, hs, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs),
        XF17.AFF(w1, w2, XF18.EE(w2, w1, v, e2, e1), z, hs1, t, off, start, k, gs, hh1))

# Exported: a fill answered from the file (z's bytes at off, wb_go into the
# input window), then core's SOFeed (gz_fed, count k)
def FKF(+z: List<&2, U32>, -q: Rr.Gq, fk: FK<z, q>, +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> FK<z, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs)>:
  match fk:
    case FK{+K, +hk, +out, +hz, v, +b, +c, +j, +e, +hs}:
      FKF.c(z, K, hk, out, hz, v, XF18.CPJ(K, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, t, off, start, k, gs, h)

# The source never yields
# -----------------------

def FKY.k(-T: Type, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, -v: Sc.Sv, w2: Sc.Sv, +e2: {w2 == v : Sc.Sv}, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), -w1: Sc.Sv, +e1: {w1 == v : Sc.Sv}, -gs: Rr.Gs,
    p: Pair({Sc.status(w1) == Rr.RGo{} : Rr.Rs}, {Tar.gz_go(gs) == GZR1.ga(Sc.yield(w1, Rr.out_lim())) : Rr.Gq})) -> T:
  match j:
    case (+d, q0):
      match q0:
        case (+cin, q1):
          match q1:
            case (+h9, q2):
              match q2:
                case (+h28, q3):
                  match q3:
                    case (+hC, js):
                      match p:
                        case (+hf1, +ey):
                          +hf2 = Equal.trans(Rr.Rs, Sc.status(w2), Sc.status(w1), Rr.RGo{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w2, w1, XF18.EE(w2, w1, v, e2, e1)), hf1)
                          Gq1.JNG(T, K, w2, z, out, d, cin, Rr.out_lim(), S.p2(15n), {==}, h28, {==}, b, c, Gq2.JSE(K, v, w2, Equal.sym(Sc.Sv, w2, v, e2), z, out, d, cin, Rr.out_lim(), S.p2(15n), b, c, js), hf2)

def FKY.c(-T: Type, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, -gs: Rr.Gs, +h: {q == Rr.GYield{gs} : Rr.Gq}) -> T:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GYield{gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GYield{gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), hv)
      FKY.k(T, z, K, out, v, w2, e2, b, c, j, w1, e1, gs, GZR1.AY(w1, gs, hh1))

# Exported: the source never asks to yield (gq1 JNG)
def FKY(-T: Type, +z: List<&2, U32>, -q: Rr.Gq, fk: FK<z, q>, -gs: Rr.Gs, +h: {q == Rr.GYield{gs} : Rr.Gq}) -> T:
  match fk:
    case FK{+K, +hk, +out, +hz, v, +b, +c, +j, +e, +hs}:
      FKY.c(T, z, K, out, v, XF18.CPJ(K, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, gs, h)

# The start
# ---------

def FK0.k(+K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool},
    +k: U32, +sz: U64.U64,
    +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hk2: {U32.is_le(k, (1048576 - 16 : U32)) == True{} : Bool},
    +hB: {Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool})
    -> FK<z, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, 1048576)>:
  +hC = Wt.BCN(1048576, 18n, {==}, {==})
  +hN = Gq2.H16(k, 1048576, 18n, hC, Gt.A4K(18n, {==}), hk2, U32.to_nat(k), Nt.lt.self(U32.to_nat(k)))
  FK{K, hk, out, hz, Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, U64.eq(U64.from_u32(k), sz), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), sz, 1048576}}, U64.zero(), 0n,
    XF16.FJ0(K, z, out, ch, Rr.out_lim(), k, sz, 1048576, 18n, {==}, {==}, hC, hS, hzI, hN, hB, ho), XF16.GZS(z, k, sz, 1048576), hS}

# Exported: the file's start, in the run mode of the damage (as gq7's SRA)
def FK0(+z: List<&2, U32>, +dm: R2.DM<z>, +k: U32, +sz: U64.U64,
    +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hk2: {U32.is_le(k, (1048576 - 16 : U32)) == True{} : Bool},
    +hB: {Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool})
    -> FK<z, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, 1048576)>:
  match dm:
    case R2.DM{+out, +v, +isb, +hz, +ho}:
      match v:
        case Gz.NoBytes{+hb, +ho0}:
          FK0.k(R4.KNo{}, {==}, z, out, hb, hz, ho, k, sz, hS, hzI, hk2, hB)
        case Gz.Stray{+t, +kk, +hne, +hid}:
          FK0.k(R4.KDm{}, {==}, z, out, R4.SY{t, kk, hne, Wf.IDH(t, hid), Gu.MTB(z, out, t, isb, kk)}, hz, ho, k, sz, hS, hzI, hk2, hB)
        case Gz.BadHeader{+t, +kk, +cm, +flg, +rest, +ht, +bad}:
          +hne = Equal.cong(List<&2, U32>, Bool, l => List.is_empty(&2, U32, l), t, List.append(&2, U32, [31, 139, cm, flg], rest), ht)
          FK0.k(R4.KDm{}, {==}, z, out, R4.SY{t, kk, hne, Wf.BHH(t, cm, flg, rest, ht, bad), Gu.MTB(z, out, t, isb, kk)}, hz, ho, k, sz, hS, hzI, hk2, hB)
        case Gz.BadHcrc{+t, +kk, +flg, +hfl, +mtime, +hm, +xfl, +osb, +ex, +hx, +nm, +hnm, +cm, +hcm, +hby, +hs, +c0, +c1, +hbad, +rest, +ht}:
          FK0.k(R4.KHc{}, {==}, z, out, Gu.HBC(z, out, t, kk, flg, hfl, mtime, hm, xfl, osb, ex, hx, nm, hnm, cm, hcm, hby, hs, c0, c1, hbad, rest, ht, isb), hz, ho, k, sz, hS, hzI, hk2, hB)
        case Gz.BadCheck{+o1, +rest, +kk, +body, +o2, +tail, +good, +crc, +isize, +hr, +bad, +ho0}:
          FK0.k(R4.KBad{Pk.lenn(tail), crc, isize}, {==}, z, out, R4.BC{o1, rest, kk, body, o2, tail, good, hr, bad, ho0, {==}}, hz, ho, k, sz, hS, hzI, hk2, hB)

# A live copy of the source's state at a window
# ---------------------------------------------

def gsof(q: Rr.Gq, d: Rr.Gs) -> Rr.Gs:
  match q:
    case Rr.GWin{a, n, eof, s}:
      s
    case _:
      d

def FGS.s(+z: List<&2, U32>, qq: Rr.Gq, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, +e: {qq == Rr.GWin{a, n, eof, gs} : Rr.Gq}, r: FK<z, Rr.GWin{a, n, eof, gs}>) -> Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, FK<z, Rr.GWin{a, n, eof, gs}>)>:
  match qq:
    case Rr.GWin{a1, n1, e1, s1}:
      (s1, (Equal.cong(Rr.Gq, Rr.Gs, y => gsof(y, gs), Rr.GWin{a1, n1, e1, s1}, Rr.GWin{a, n, eof, gs}, e), r))
    case Rr.GFill{a1, +o1, +t1, +k1, s1}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, FK<z, Rr.GWin{a, n, eof, gs}>)>, Equal.cong(Rr.Gq, Bool, y => GZR1.isw(y), Rr.GFill{a1, o1, t1, k1, s1}, Rr.GWin{a, n, eof, gs}, e))
    case Rr.GYield{s1}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, FK<z, Rr.GWin{a, n, eof, gs}>)>, Equal.cong(Rr.Gq, Bool, y => GZR1.isw(y), Rr.GYield{s1}, Rr.GWin{a, n, eof, gs}, e))
    case Rr.GBad{st}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, FK<z, Rr.GWin{a, n, eof, gs}>)>, Equal.cong(Rr.Gq, Bool, y => GZR1.isw(y), Rr.GBad{st}, Rr.GWin{a, n, eof, gs}, e))

def FGS.c(+z: List<&2, U32>, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, +K: R4.Km, +hk: {R4.isok(K) == False{} : Bool}, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, Rr.out_lim(), v, b, c), +e: {Rr.GWin{a, n, eof, gs} == GZR1.ga(v) : Rr.Gq}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat})
    -> Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, FK<z, Rr.GWin{a, n, eof, gs}>)>:
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +eq1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GWin{a, n, eof, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), Equal.sym(Rr.Gq, Rr.GWin{a, n, eof, gs}, GZR1.ga(v), e))
      +eq2 = Equal.trans(Rr.Gq, Rr.GWin{a, n, eof, gs}, GZR1.ga(v), GZR1.ga(w2), e, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), v, w2, Equal.sym(Sc.Sv, w2, v, e2)))
      FGS.s(z, GZR1.ga(w1), a, n, eof, gs, eq1, FK{K, hk, out, hz, w2, b, c, JTK(K, v, w2, Equal.sym(Sc.Sv, w2, v, e2), z, out, b, c, j), eq2, XF18.ST(v, w2, Equal.sym(Sc.Sv, w2, v, e2), Pk.lenn(z), hs)})

# Exported: the source's state at a window, copied (gzr6f's GSC)
def FGS(+z: List<&2, U32>, -a: Array<U32>, -n: U32, -eof: Bool, -gs: Rr.Gs, r: FK<z, Rr.GWin{a, n, eof, gs}>) -> Sigma<&1, &1, Rr.Gs, g => Pair({g == gs : Rr.Gs}, FK<z, Rr.GWin{a, n, eof, gs}>)>:
  match r:
    case FK{+K, +hk, +out, +hz, v, +b, +c, +j, +e, +hs}:
      FGS.c(z, a, n, eof, gs, K, hk, out, hz, v, XF18.CPJ(K, z, out, Rr.out_lim(), v, b, c, j), b, c, j, e, hs)
