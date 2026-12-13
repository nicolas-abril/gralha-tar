# tar x of a gzip'd archive FILE (bridge-xfile 5), part 3: tar's request
# over the file source, step by step. FQ<z, out, q>: q is ga(v) for a state
# v with gzip-frame's J (run mode KOk, any base b and moves c) and the
# reader's size |z| (xf17 gsz). A state (Sc.Sv) is linear; J is Data, and
# J's components rebuild the state (CPJ: fresh copies equal to it), so a
# step never reuses one.
#   FQW: a window handed back (core's refill on CGz: gz_next(a, gs,
#     drop_for(n, s))): FQ for the next request, or the state was done.
#   FQY: a yield answered (gz_go).  FQF: a fill answered from the file
#     (core's SOFeed after the model's QFill).  FQS: the state's window
#     shows out's bytes from b and c < |z| + |out| + 2 (gq8 SHJ).
#   FQ0: the start (core x_gz's gz_start over z's first k bytes).
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ./xf16.bend as XF16
import ./xf17.bend as XF17
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gd1.bend as Gq
import ../../bend2-libs/gzip-frame/proof/gq1.bend as Gq1
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/gzip-frame/proof/gq7.bend as Gq7
import ../../bend2-libs/gzip-frame/proof/gq8.bend as Gq8
import ../../bend2-libs/gzip-frame/proof/gdt.bend as Gt
import ../../bend2-libs/gzip-frame/proof/gzwd.bend as Gzw
import ../../bend2-libs/deflate/proof/spec.bend as S
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./xf18w.bend as XF18W
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/deflate/window.bend as W
import ../../bend2-libs/u64/u64.bend as U64

# tar's request q over a state with J and the file's size
type FQ<-z: List<&2, U32>, -out: List<&2, U32>, -q: Rr.Gq> is Type:
  FQ{v: Sc.Sv, b: U64.U64, c: Nat, j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), e: {q == GZR1.ga(v) : Rr.Gq}, hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}}

# copies of a state with J
type C6<-v: Sc.Sv> is Type:
  C6{w1: Sc.Sv, w2: Sc.Sv, w3: Sc.Sv, w4: Sc.Sv, w5: Sc.Sv, w6: Sc.Sv, e1: {w1 == v : Sc.Sv}, e2: {w2 == v : Sc.Sv}, e3: {w3 == v : Sc.Sv}, e4: {w4 == v : Sc.Sv}, e5: {w5 == v : Sc.Sv}, e6: {w6 == v : Sc.Sv}}

def SVE(-r: Rr.Rd, -r2: Rr.Rd, -g: Rr.Gi, -g2: Rr.Gi, +hr: {r == r2 : Rr.Rd}, +hg: {g == g2 : Rr.Gi}) -> {Sc.Sv{r2, g2} == Sc.Sv{r, g} : Sc.Sv}:
  Equal.trans(Sc.Sv, Sc.Sv{r2, g2}, Sc.Sv{r, g2}, Sc.Sv{r, g}, Equal.cong(Rr.Rd, Sc.Sv, y => Sc.Sv{y, g2}, r2, r, Equal.sym(Rr.Rd, r, r2, hr)), Equal.cong(Rr.Gi, Sc.Sv, y => Sc.Sv{r, y}, g2, g, Equal.sym(Rr.Gi, g, g2, hg)))

# Exported: six copies of a state, rebuilt from its J
def CPJ(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +lim: U32, v: Sc.Sv, +b: U64.U64, +c: Nat, +j: Gq2.J(K, z, out, lim, v, b, c)) -> C6<v>:
  match v:
    case Sc.Sv{r, g}:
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
                          match js:
                            case (+k, p0):
                              match p0:
                                case (+x, p1):
                                  match p1:
                                    case (+m, p2):
                                      match p2:
                                        case (+I, p3):
                                          match p3:
                                            case (+N, p4):
                                              match p4:
                                                case (+n, p5):
                                                  match p5:
                                                    case (+eof, p6):
                                                      match p6:
                                                        case (+inb, p7):
                                                          match p7:
                                                            case (+size, p8):
                                                              match p8:
                                                                case (+G, p9):
                                                                  match p9:
                                                                    case (+hr, p10):
                                                                      match p10:
                                                                        case (+hg, p11):
                                                                          C6{Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}}, Sc.Sv{Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), Rr.Gi{inb, size, cin}},
                                                                            SVE(r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, Rr.Gi{inb, size, cin}, hr, hg), SVE(r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, Rr.Gi{inb, size, cin}, hr, hg), SVE(r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, Rr.Gi{inb, size, cin}, hr, hg), SVE(r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, Rr.Gi{inb, size, cin}, hr, hg), SVE(r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, Rr.Gi{inb, size, cin}, hr, hg), SVE(r, Rr.go(k, Gq.mk(x, d, z, I, N, n, 18n), lim), g, Rr.Gi{inb, size, cin}, hr, hg)}

# J moved along an equation of states
def JT(-a: Sc.Sv, -b2: Sc.Sv, +e: {a == b2 : Sc.Sv}, +z: List<&2, U32>, +out: List<&2, U32>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), a, b, c)) -> Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), b2, b, c):
  %e : Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), _, b, c)
  j

# the request of an equal state
def QT(-q: Rr.Gq, -a: Sc.Sv, -b2: Sc.Sv, +h: {q == GZR1.ga(a) : Rr.Gq}, +e: {a == b2 : Sc.Sv}) -> {q == GZR1.ga(b2) : Rr.Gq}:
  Equal.trans(Rr.Gq, q, GZR1.ga(a), GZR1.ga(b2), h, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), a, b2, e))

# the size of an equal state
def ST(-a: Sc.Sv, -b2: Sc.Sv, +e: {a == b2 : Sc.Sv}, +L: Nat, +h: {U64.to_nat(XF17.gsz(a)) == L : Nat}) -> {U64.to_nat(XF17.gsz(b2)) == L : Nat}:
  Equal.trans(Nat, U64.to_nat(XF17.gsz(b2)), U64.to_nat(XF17.gsz(a)), L, Equal.cong(Sc.Sv, Nat, y => U64.to_nat(XF17.gsz(y)), b2, a, Equal.sym(Sc.Sv, a, b2, e)), h)

# w == v, u == v: w == u
def EE(-w: Sc.Sv, -u: Sc.Sv, -v: Sc.Sv, +ew: {w == v : Sc.Sv}, +eu: {u == v : Sc.Sv}) -> {w == u : Sc.Sv}:
  Equal.trans(Sc.Sv, w, v, u, ew, Equal.sym(Sc.Sv, u, v, eu))

# Exported: a state with J (run mode KOk) shows out's bytes from its base
# b, and its moves c are below |z| + |out| + 2
def FQS(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, v: Sc.Sv, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c))
    -> {Bool.and(Sc.shows(out, v, b, Rr.out_lim()), Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n))) == True{} : Bool}:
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
                      Gq8.SHJ(v, z, out, d, cin, Rr.out_lim(), S.p2(15n), {==}, h28, {==}, Gzw.GZB(1n+Pk.lenn(z), z, out, Nt.lt.self(Pk.lenn(z)), gzv), b, c, js)

# a state that shows anything (and X) is not damage
def SB(v: Sc.Sv, +out: List<&2, U32>, +b: U64.U64, -X: Bool, +h: {Bool.and(Sc.shows(out, v, b, Rr.out_lim()), X) == True{} : Bool}) -> {GZR1.isbad(Sc.status(v)) == False{} : Bool}:
  match v:
    case Sc.Sv{r, g}:
      match r:
        case Rr.Rd{z0, crc, cnt, total, from, at, eof0, st}:
          match z0:
            case W.Wz{br, out0, pos, ph, last}:
              match st:
                case Rr.RBadCrc{}:
                  Arr.C1.Bool.clash.ft({GZR1.isbad(Rr.RBadCrc{}) == False{} : Bool}, h)
                case Rr.RBadSize{}:
                  Arr.C1.Bool.clash.ft({GZR1.isbad(Rr.RBadSize{}) == False{} : Bool}, h)
                case Rr.RBadData{}:
                  Arr.C1.Bool.clash.ft({GZR1.isbad(Rr.RBadData{}) == False{} : Bool}, h)
                case Rr.RGo{}:
                  {==}
                case Rr.RFull{}:
                  {==}
                case Rr.RIn{}:
                  {==}
                case Rr.RDone{}:
                  {==}

# Exported: a state with J is not damage
def NBJ(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, -v: Sc.Sv, w1: Sc.Sv, w2: Sc.Sv, +e1: {w1 == v : Sc.Sv}, +e2: {w2 == v : Sc.Sv}, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c))
    -> {GZR1.isbad(Sc.status(v)) == False{} : Bool}:
  +h1 = FQS(z, out, gzv, w1, b, c, JT(v, w1, Equal.sym(Sc.Sv, w1, v, e1), z, out, b, c, j))
  +h3 = Equal.trans(Bool, Bool.and(Sc.shows(out, w2, b, Rr.out_lim()), Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n))), Bool.and(Sc.shows(out, w1, b, Rr.out_lim()), Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n))), True{}, Equal.cong(Sc.Sv, Bool, y => Bool.and(Sc.shows(out, y, b, Rr.out_lim()), Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n))), w2, w1, EE(w2, w1, v, e2, e1)), h1)
  Equal.trans(Bool, GZR1.isbad(Sc.status(v)), GZR1.isbad(Sc.status(w2)), False{}, Equal.cong(Sc.Sv, Bool, y => GZR1.isbad(Sc.status(y)), v, w2, Equal.sym(Sc.Sv, w2, v, e2)), SB(w2, out, b, Nat.is_lt(c, Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(out)), 2n)), h3))

# a window handed back: the next request, or the state was done
type FW<-z: List<&2, U32>, -out: List<&2, U32>, -q: Rr.Gq> is Type:
  FWk{f: FQ<z, out, q>}
  FWd{v: Sc.Sv, b: U64.U64, c: Nat, j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), hd: {Sc.done(v) == True{} : Bool}}

def FQW.f(+z: List<&2, U32>, +out: List<&2, U32>, -v: Sc.Sv, w5: Sc.Sv, w6: Sc.Sv, +e5: {w5 == v : Sc.Sv}, +e6: {w6 == v : Sc.Sv}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -w3: Sc.Sv, +e3: {w3 == v : Sc.Sv}, -w4: Sc.Sv, -q: Rr.Gq, +s: U32, +b: U64.U64, +c: Nat,
    +ew: {q == GZR1.ga(Sc.win(w3, s, Rr.out_lim())) : Rr.Gq},
    jw: Sigma<&2, &2, U64.U64, bW => Sigma<&2, &2, Nat, cW => Sigma<&2, &2, Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), Sc.win(w5, s, Rr.out_lim()), bW, cW), _ => Sigma<&2, &2, {bW == U64.add_u32(b, Rr.drop_for(Sc.wpos(w4), s)) : U64.U64}, _ => {cW == Nat.add(c, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(w4), s), 0))) : Nat}>>>>)
    -> FW<z, out, q>:
  match jw:
    case (+bW, r0):
      match r0:
        case (+cW, r1):
          match r1:
            case (+jW, r2):
              +e35 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.win(y, s, Rr.out_lim()), w3, w5, EE(w3, w5, v, e3, e5))
              +e65 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.win(y, s, Rr.out_lim()), w6, w5, EE(w6, w5, v, e6, e5))
              +hs6 = ST(v, w6, Equal.sym(Sc.Sv, w6, v, e6), Pk.lenn(z), hs)
              +hsw = Equal.trans(Nat, U64.to_nat(XF17.gsz(Sc.win(w6, s, Rr.out_lim()))), U64.to_nat(XF17.gsz(w6)), Pk.lenn(z), Equal.cong(U64.U64, Nat, y => U64.to_nat(y), XF17.gsz(Sc.win(w6, s, Rr.out_lim())), XF17.gsz(w6), XF17.GSW(w6, s, Rr.out_lim())), hs6)
              FWk{FQ{Sc.win(w5, s, Rr.out_lim()), bW, cW, jW, QT(q, Sc.win(w3, s, Rr.out_lim()), Sc.win(w5, s, Rr.out_lim()), ew, e35), ST(Sc.win(w6, s, Rr.out_lim()), Sc.win(w5, s, Rr.out_lim()), e65, Pk.lenn(z), hsw)}}

def FQW.k(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, -w3: Sc.Sv, w4: Sc.Sv, w5: Sc.Sv, w6: Sc.Sv, +e3: {w3 == v : Sc.Sv}, +e4: {w4 == v : Sc.Sv}, +e5: {w5 == v : Sc.Sv}, +e6: {w6 == v : Sc.Sv},
    +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -q: Rr.Gq, +s: U32, wk: XF18W.WK<w3, s, q>)
    -> FW<z, out, q>:
  match wk:
    case XF18W.WFull{+hf, +ew}:
      +hf4 = Equal.trans(Rr.Rs, Sc.status(w4), Sc.status(w3), Rr.RFull{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w4, w3, EE(w4, w3, v, e4, e3)), hf)
      +hv = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.win(y, s, Rr.out_lim()), w5, w4, EE(w5, w4, v, e5, e4))
      FQW.f(z, out, v, w5, w6, e5, e6, hs, w3, e3, w4, q, s, b, c, ew, Gq7.JW2(R4.KOk{}, z, out, hz, Rr.out_lim(), {==}, Sc.win(w5, s, Rr.out_lim()), w4, b, c, JT(v, w4, Equal.sym(Sc.Sv, w4, v, e4), z, out, b, c, j), s, hf4, hv))
    case XF18W.WDone{+hd}:
      FWd{w4, b, c, JT(v, w4, Equal.sym(Sc.Sv, w4, v, e4), z, out, b, c, j), Equal.trans(Bool, Sc.done(w4), Sc.done(w3), True{}, Equal.cong(Sc.Sv, Bool, y => Sc.done(y), w4, w3, EE(w4, w3, v, e4, e3)), hd)}

def FQW.c(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, cp: C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat},
    +t: Arr.D.BT, +n: U32, -eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{Arr.AR.toArr(t), n, eof, gs} : Rr.Gq}, +s: U32)
    -> FW<z, out, Tar.gz_next(Arr.AR.toArr(t), gs, Rr.drop_for(n, s))>:
  match cp:
    case C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hok = NBJ(z, out, gzv, v, w1, w2, e1, e2, b, c, j)
      +hok3 = Equal.trans(Bool, GZR1.isbad(Sc.status(w3)), GZR1.isbad(Sc.status(v)), False{}, Equal.cong(Sc.Sv, Bool, y => GZR1.isbad(Sc.status(y)), w3, v, e3), hok)
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GWin{Arr.AR.toArr(t), n, eof, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh3 = Equal.trans(Rr.Gq, GZR1.ga(w3), GZR1.ga(v), Rr.GWin{Arr.AR.toArr(t), n, eof, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w3, v, e3), hv)
      FQW.k(z, out, hz, v, w3, w4, w5, w6, e3, e4, e5, e6, b, c, j, hs, Tar.gz_next(Arr.AR.toArr(t), gs, Rr.drop_for(n, s)), s, XF18W.AWK(w3, hok3, t, n, eof, gs, hh3, s))

# Exported: a window handed back (core's refill on the CGz source)
def FQW(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -q: Rr.Gq, fq: FQ<z, out, q>,
    +t: Arr.D.BT, +n: U32, -eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{Arr.AR.toArr(t), n, eof, gs} : Rr.Gq}, +s: U32)
    -> FW<z, out, Tar.gz_next(Arr.AR.toArr(t), gs, Rr.drop_for(n, s))>:
  match fq:
    case FQ{v, +b, +c, +j, +e, +hs}:
      FQW.c(z, out, gzv, hz, v, CPJ(R4.KOk{}, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, t, n, eof, gs, h, s)

def FQF.k(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, -w1: Sc.Sv, w3: Sc.Sv, w4: Sc.Sv, w5: Sc.Sv, +e1: {w1 == v : Sc.Sv}, +e3: {w3 == v : Sc.Sv}, +e4: {w4 == v : Sc.Sv}, +e5: {w5 == v : Sc.Sv},
    +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat}, -q: Rr.Gq,
    p: Pair({Sc.status(w1) == Rr.RIn{} : Rr.Rs}, {q == GZR1.ga(Sc.feed(w1, z, Rr.out_lim())) : Rr.Gq}))
    -> FQ<z, out, q>:
  match p:
    case (+hf1, +ea):
      +hf3 = Equal.trans(Rr.Rs, Sc.status(w3), Sc.status(w1), Rr.RIn{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w3, w1, EE(w3, w1, v, e3, e1)), hf1)
      +hv = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w4, w3, EE(w4, w3, v, e4, e3))
      +e14 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w1, w4, EE(w1, w4, v, e1, e4))
      +e54 = Equal.cong(Sc.Sv, Sc.Sv, y => Sc.feed(y, z, Rr.out_lim()), w5, w4, EE(w5, w4, v, e5, e4))
      +hs5 = XF17.GSF(w5, z, Rr.out_lim(), ST(v, w5, Equal.sym(Sc.Sv, w5, v, e5), Pk.lenn(z), hs))
      FQ{Sc.feed(w4, z, Rr.out_lim()), b, 1n+c, Gq7.JF2(R4.KOk{}, z, out, hz, Rr.out_lim(), {==}, Sc.feed(w4, z, Rr.out_lim()), w3, b, c, JT(v, w3, Equal.sym(Sc.Sv, w3, v, e3), z, out, b, c, j), hf3, hv),
        QT(q, Sc.feed(w1, z, Rr.out_lim()), Sc.feed(w4, z, Rr.out_lim()), ea, e14), ST(Sc.feed(w5, z, Rr.out_lim()), Sc.feed(w4, z, Rr.out_lim()), e54, Pk.lenn(z), hs5)}

def FQF.c(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -v: Sc.Sv, cp: C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat},
    +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> FQ<z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs)>:
  match cp:
    case C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), hv)
      +hs1 = ST(v, w1, Equal.sym(Sc.Sv, w1, v, e1), Pk.lenn(z), hs)
      FQF.k(z, out, hz, v, w1, w3, w4, w5, e1, e3, e4, e5, b, c, j, hs, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs),
        XF17.AFF(w1, w2, EE(w2, w1, v, e2, e1), z, hs1, t, off, start, k, gs, hh1))

# Exported: a fill answered from the file: the model's QFill (z's bytes at
# off, wb_go into the input window), then core's SOFeed (gz_fed, count k)
def FQF(+z: List<&2, U32>, +out: List<&2, U32>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, -q: Rr.Gq, fq: FQ<z, out, q>,
    +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +h: {q == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> FQ<z, out, Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs)>:
  match fq:
    case FQ{v, +b, +c, +j, +e, +hs}:
      FQF.c(z, out, hz, v, CPJ(R4.KOk{}, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, hs, t, off, start, k, gs, h)

def FQY.k(-T: Type, +z: List<&2, U32>, +out: List<&2, U32>, -v: Sc.Sv, w2: Sc.Sv, +e2: {w2 == v : Sc.Sv}, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -w1: Sc.Sv, +e1: {w1 == v : Sc.Sv}, -gs: Rr.Gs,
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
                          +hf2 = Equal.trans(Rr.Rs, Sc.status(w2), Sc.status(w1), Rr.RGo{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), w2, w1, EE(w2, w1, v, e2, e1)), hf1)
                          Gq1.JNG(T, R4.KOk{}, w2, z, out, d, cin, Rr.out_lim(), S.p2(15n), {==}, h28, {==}, b, c, Gq2.JSE(R4.KOk{}, v, w2, Equal.sym(Sc.Sv, w2, v, e2), z, out, d, cin, Rr.out_lim(), S.p2(15n), b, c, js), hf2)

def FQY.c(-T: Type, +z: List<&2, U32>, +out: List<&2, U32>, -v: Sc.Sv, cp: C6<v>, +b: U64.U64, +c: Nat, +j: Gq2.J(R4.KOk{}, z, out, Rr.out_lim(), v, b, c), -q: Rr.Gq, +e: {q == GZR1.ga(v) : Rr.Gq}, -gs: Rr.Gs, +h: {q == Rr.GYield{gs} : Rr.Gq}) -> T:
  match cp:
    case C6{w1, w2, w3, w4, w5, w6, +e1, +e2, +e3, +e4, +e5, +e6}:
      +hv = Equal.trans(Rr.Gq, GZR1.ga(v), q, Rr.GYield{gs}, Equal.sym(Rr.Gq, q, GZR1.ga(v), e), h)
      +hh1 = Equal.trans(Rr.Gq, GZR1.ga(w1), GZR1.ga(v), Rr.GYield{gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w1, v, e1), hv)
      FQY.k(T, z, out, v, w2, e2, b, c, j, w1, e1, gs, GZR1.AY(w1, gs, hh1))

# Exported: the source never asks to yield (gq1 JNG: J's state ran to a stop)
def FQY(-T: Type, +z: List<&2, U32>, +out: List<&2, U32>, -q: Rr.Gq, fq: FQ<z, out, q>, -gs: Rr.Gs, +h: {q == Rr.GYield{gs} : Rr.Gq}) -> T:
  match fq:
    case FQ{v, +b, +c, +j, +e, +hs}:
      FQY.c(T, z, out, v, CPJ(R4.KOk{}, z, out, Rr.out_lim(), v, b, c, j), b, c, j, q, e, gs, h)

# Exported: the file's start: core x_gz's gz_start over z's first k bytes
# (k <= |z|; k = |z| or more than 1056 bytes; k <= 2^20 - 16)
def FQ0(+z: List<&2, U32>, +out: List<&2, U32>, +gzv: Gz.Gzip<z, out>, +k: U32, +sz: U64.U64,
    +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hk: {U32.is_le(k, (1048576 - 16 : U32)) == True{} : Bool},
    +hB: {Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> FQ<z, out, Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, 1048576)>:
  +hC = Wt.BCN(1048576, 18n, {==}, {==})
  +hN = Gq2.H16(k, 1048576, 18n, hC, Gt.A4K(18n, {==}), hk, U32.to_nat(k), Nt.lt.self(U32.to_nat(k)))
  FQ{Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, U64.eq(U64.from_u32(k), sz), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), sz, 1048576}}, U64.zero(), 0n,
    XF16.FJ0(R4.KOk{}, z, out, gzv, Rr.out_lim(), k, sz, 1048576, 18n, {==}, {==}, hC, hS, hzI, hN, hB, ho), XF16.GZS(z, k, sz, 1048576), hS}
