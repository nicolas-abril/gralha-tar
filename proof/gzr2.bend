# tar_gz_bad, layer 2: the damage. For the damaged input of tar_gz_bad
# (gzip-frame's G.Damaged with its byte and size facts, DM as one Data
# value), no reached state is done (ND: gzip-frame's law
# source_rejected_any, proof/gq7.bend's SRA), so a window handed back is
# reached or damage (NG), and every window tar sees has eof False (EF).
import Base
import ./gzr1.bend as R1
import ../core.bend as Tar
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ../../bend2-libs/gzip-frame/proof/gq7.bend as Gq7
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# tar_gz_bad's damage facts
type DM<-z: List<&2, U32>> is Data:
  DM{out: List<&2, U32>, v: G.Damaged<z, out>, isb: {Sp.is_bytes(z) == True{} : Bool}, hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}}

# no reached state is done
def ND(+z: List<&2, U32>, +dm: DM<z>, w: Sc.Sv, p: Sc.Reach<z, Rr.out_lim(), w>) -> {Sc.done(w) == False{} : Bool}:
  match dm:
    case DM{+out, +v, +isb, +hz, +ho}:
      Gq7.SRA(z, out, v, isb, hz, ho, Rr.out_lim(), {==}, w, p)

def NDT(-A: Type, +z: List<&2, U32>, +dm: DM<z>, w: Sc.Sv, p: Sc.Reach<z, Rr.out_lim(), w>, +hd: {Sc.done(w) == True{} : Bool}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.trans(Bool, False{}, Sc.done(w), True{}, Equal.sym(Bool, Sc.done(w), False{}, ND(z, dm, w, p)), hd))

# a window handed back: reached, or damage
type GB<-z: List<&2, U32>, -q: Rr.Gq> is Type:
  BOk{r: R1.RQ<z, q>}
  BBad{st: Rr.Rs, hb: {R1.isbad(st) == True{} : Bool}, e: {q == Rr.GBad{st} : Rr.Gq}}

def NG(+z: List<&2, U32>, +dm: DM<z>, -q: Rr.Gq, g: R1.GO<z, q>) -> GB<z, q>:
  match g:
    case R1.GOk{r}:
      BOk{r}
    case R1.GBd{st, +hb, +e}:
      BBad{st, hb, e}
    case R1.GDn{w, p, +hd}:
      NDT(GB<z, q>, z, dm, w, p, hd)

def EF.k(+z: List<&2, U32>, +dm: DM<z>, -v: Sc.Sv, +hd: {Sc.done(v) == True{} : Bool}, c: R1.C2<z, Rr.out_lim(), v>) -> Empty:
  match c:
    case R1.C2{u, pu, u2, +eu, +eu2}:
      NDT(Empty, z, dm, u, pu, Equal.trans(Bool, Sc.done(u), Sc.done(v), True{}, Equal.cong(Sc.Sv, Bool, y => Sc.done(y), u, v, eu), hd))

def EF.t(+z: List<&2, U32>, +dm: DM<z>, -q: Rr.Gq, rq: R1.RQ<z, q>, -a: Array<U32>, -n: U32, -gs: Rr.Gs, +h: {q == Rr.GWin{a, n, True{}, gs} : Rr.Gq}) -> Empty:
  match rq:
    case R1.RQ{v, p, +e}:
      +hh = Equal.trans(Rr.Gq, R1.ga(v), q, Rr.GWin{a, n, True{}, gs}, Equal.sym(Rr.Gq, q, R1.ga(v), e), h)
      EF.k(z, dm, v, R1.EOFD(v, a, n, gs, hh), R1.CP2(z, Rr.out_lim(), v, p))

# every window tar sees has eof False
def EF(+z: List<&2, U32>, +dm: DM<z>, -q: Rr.Gq, rq: R1.RQ<z, q>, -a: Array<U32>, -n: U32, eof: Bool, -gs: Rr.Gs, +h: {q == Rr.GWin{a, n, eof, gs} : Rr.Gq}) -> Pair(R1.RQ<z, q>, {eof == False{} : Bool}):
  match eof:
    case False{}:
      (rq, {==})
    case True{}:
      Empty.absurd(Pair(R1.RQ<z, q>, {True{} == False{} : Bool}), EF.t(z, dm, q, rq, a, n, gs, h))
