# bridge-xgz 3, layer 7: the window's shape at a gz look (wsz) from
# gzip-frame's J. The library lemma is GV1.WSZJ (libs gzip-frame/proof/gv1,
# on libs scratch branch meta-libwin, NOT on libs meta until approved), so
# here it is a named premise WSZT() of exactly WSZJ's shape, over a local
# copy of GV1's gzr/gza (verbatim). Once libs meta has gv1: import it as
# GV1, drop gzr/gza here, and pass GV1.WSZJ for WSZT().
#   GAZ: gzr1's ga(v) == gza(v) (gza's body is core's gz_after; 7 cases {==}).
#   GQZ: at a window request of GQ<k, z, out, q, b, c>, xg1's wsz(T, n)
#     (perf(18, T), n <= wcap) and GQ back.
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ./xf18.bend as XF18
import ./xg1.bend as XG1
import ./xg3.bend as XG3
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# GV1.gzr / GV1.gza, verbatim (libs meta-libwin 1f0aad5)
def gzr(r: Rr.Rd, +g: Rr.Gi) -> Rr.Gq:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RBadCrc{}:
          Rr.gs_win(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}), False{}, g)
        case Rr.RBadSize{}:
          Rr.gs_win(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadSize{}}), False{}, g)
        case Rr.RBadData{}:
          Rr.gs_win(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadData{}}), False{}, g)
        case Rr.RGo{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}, g)
        case Rr.RFull{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}, g)
        case Rr.RIn{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}, g)
        case Rr.RDone{}:
          Rr.gs_after(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}, g)

def gza(v: Sc.Sv) -> Rr.Gq:
  match v:
    case Sc.Sv{r, +g}:
      gzr(r, g)

# Exported: the premise, GV1.WSZJ's type
def WSZT() -> Type:
  @+z: List<&2, U32> -> @+out: List<&2, U32> -> @+lim: U32 -> @+hl: {Rr.out_lim() == lim : U32} -> @v: Sc.Sv -> @+b: U64.U64 -> @+c: Nat ->
  @j: Gq2.J(R4.KOk{}, z, out, lim, v, b, c) -> @+T: Arr.D.BT -> @+nn: U32 -> @+ef: Bool -> @-gs: Rr.Gs -> @+hw: {gza(v) == Rr.GWin{Arr.AR.toArr(T), nn, ef, gs} : Rr.Gq} ->
  {Bool.and(Arr.AR.perf(18n, T), Nat.is_lt(U32.to_nat(nn), 1n+U32.to_nat(lim))) == True{} : Bool}

# Exported: gzr1's ga is gza
def GAZ(v: Sc.Sv) -> {GZR1.ga(v) == gza(v) : Rr.Gq}:
  match v:
    case Sc.Sv{r, +g}:
      match r:
        case Rr.Rd{z, +crc, +cnt, +total, +from, at, +eof, st}:
          match st:
            case Rr.RBadCrc{}:
              {==}
            case Rr.RBadSize{}:
              {==}
            case Rr.RBadData{}:
              {==}
            case Rr.RGo{}:
              {==}
            case Rr.RFull{}:
              {==}
            case Rr.RIn{}:
              {==}
            case Rr.RDone{}:
              {==}

def GQZ.c(+k: Bool, +z: List<&2, U32>, +out: List<&2, U32>, ws: WSZT(), -v: Sc.Sv, cp: XF18.C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, hs: XG3.szk(k, v, z),
    +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{Arr.AR.toArr(T), n, eof, gs} : Rr.Gq})
    -> Pair(XG1.wsz(T, n), XG3.GQ<k, z, out, q, b, c>):
  match cp:
    case XF18.C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +h2 = Equal.trans(Rr.Gq, GZR1.ga(w2), GZR1.ga(v), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w2, v, e2), hv)
      +hz2 = Equal.trans(Rr.Gq, gza(w2), GZR1.ga(w2), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, Equal.sym(Rr.Gq, GZR1.ga(w2), gza(w2), GAZ(w2)), h2)
      +hw = Equal.trans(Rr.Gq, gza(w1), gza(w2), Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => gza(y), w1, w2, XF18.EE(w1, w2, v, e1, e2)), hz2)
      +hb = ws(z, out, Rr.out_lim(), {==}, w1, b, c, XF18.JT(v, w1, Equal.sym(Sc.Sv, w1, v, e1), z, out, b, c, j), T, n, eof, gs, hw)
      +hp = Arr.BP.and.l(Arr.AR.perf(18n, T), Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Rr.out_lim())), hb)
      +hn = Arr.BP.and.r(Arr.AR.perf(18n, T), Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Rr.out_lim())), hb)
      +hn2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())), Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Rr.out_lim())), True{},
        Equal.cong(U32, Bool, y => Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(y)), Tar.wcap(), Rr.out_lim(), {==}), hn)
      +e3s = Equal.sym(Sc.Sv, w3, v, e3)
      ((hp, hn2), XG3.GQ{w3, XF18.JT(v, w3, e3s, z, out, b, c, j), XF18.QT(q, v, w3, e, e3s), XG3.SKT(k, z, v, w3, e3s, hs)})

# Exported: the window's shape at a window request, and GQ back
def GQZ(+k: Bool, +z: List<&2, U32>, +out: List<&2, U32>, ws: WSZT(), -q: Rr.Gq, +b: U64.U64, +c: Nat, g: XG3.GQ<k, z, out, q, b, c>,
    +T: Arr.D.BT, +n: U32, +eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{Arr.AR.toArr(T), n, eof, gs} : Rr.Gq})
    -> Pair(XG1.wsz(T, n), XG3.GQ<k, z, out, q, b, c>):
  match g:
    case XG3.GQ{v, +j, +e, hs}:
      GQZ.c(k, z, out, ws, v, XF18.CPJ(R4.KOk{}, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, T, n, eof, gs, h)
