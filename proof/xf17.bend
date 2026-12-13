# tar x of a gzip'd archive FILE (bridge-xfile 5), part 2: the file
# source's steps keep gzip-frame's invariant J (gq2) and the reader's size
# (gsz, the file's |z|). The window and yield answers are the stdin
# source's (gzr1 AW/AY, gq7 JW2/JY2); the fill differs: core's SOFeed
# takes the model's QFill answer (z's bytes at off, wb_go into the input
# window, gz_fed with the count ASKED, ffile), the stdin's fed_in the count
# READ (gzr1 fq). With the reader told z's size, each fill asks at most
# what z has from off (Rr.gs_fill's clamp of size - off), so the counts
# agree (LLF) and the file's answer is sched's feed (AFF).
#   gsz(v): the reader's size; GSW/GSY/GSF: window, yield, feed keep it
#     (a feed's read is never short: GSI).
#   FQ<z, out, q>: tar's request q is ga(v) for a state v with J (any base
#     b, moves c) and gsz(v) == |z|.
#   FQ0: the file's start (core x_gz's gz_start over z's first k bytes).
#   FQW: a window handed back (core's refill on CGz): FQ for the next
#     request, or the state was done (RDone).  FQY: a yield answered.
#   FQF: a fill answered by the model from the file (SOFeed's gz_fed).
#   FQS: the state's window shows out's bytes from b (gq8 SHJ).
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ./xf16.bend as XF16
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gq1.bend as Gq1
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/gzip-frame/proof/gq7.bend as Gq7
import ../../bend2-libs/gzip-frame/proof/gq8.bend as Gq8
import ../../bend2-libs/gzip-frame/proof/gdt.bend as Gt
import ../../bend2-libs/gzip-frame/proof/gzwd.bend as Gzw
import ../../bend2-libs/deflate/SPEC.bend as Sp
import ../../bend2-libs/deflate/proof/spec.bend as S
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# The fill's count
# ----------------

def MINL(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+ap, 0n:
      {==}
    case 1n+ap, 1n+bp:
      MINL(ap, bp)

def TK(X: List<&2, U32>, k: Nat, h: {Nat.is_lt(k, 1n+Pk.lenn(X)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, X, k)) == k : Nat}:
  match X, k:
    case Nil{}, 0n:
      {==}
    case Nil{}, 1n+q:
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Nt.lt0(q)), h))
    case Con{x, tl}, 0n:
      {==}
    case Con{x, tl}, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(List.take(&2, U32, tl, q)), q, TK(tl, q, h))

def TDK(X: List<&2, U32>, o: Nat, k: Nat, h: {Nat.is_lt(k, 1n+Nat.sub(Pk.lenn(X), o)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, List.drop(&2, U32, X, o), k)) == k : Nat}:
  match X, o:
    case Nil{}, o:
      TK([], k, h)
    case Con{x, tl}, 0n:
      TK(Con{x, tl}, k, h)
    case Con{x, tl}, 1n+p:
      TDK(tl, p, k, h)

# llen counts from a without wrapping (U: 2^32, abstract in the proof)
def LLV(xs: List<&2, U32>, +a: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(a), Pk.lenn(xs)), U) == True{} : Bool}) -> {U32.to_nat(Tar.llen(xs, a)) == Nat.add(U32.to_nat(a), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), Arr.C4.Nat.add_zero(U32.to_nat(a)))
    case Con{h, +t}:
      +n = U32.to_nat(a)
      +m = Pk.lenn(t)
      +es = Arr.C4.Nat.add_succ(n, m)
      +hb2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(n, m), U), Nat.is_lt(Nat.add(n, 1n+m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)), hb)
      +h0 = Nt.lt.sub2(n, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es, Nt.le.addr(n, m))
      +hU = Equal.trans(Bool, Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+n, z), Arr.C4.Nat.up(32n, 1n), U, eU), Nt.lt.st(n, Nat.add(n, 1n+m), U, h0, hb))
      +e1 = Nt.succ.gen(a, n, {==}, hU)
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((a + 1 : U32)), m), U), Nat.is_lt(1n+Nat.add(n, m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, m), U), U32.to_nat((a + 1 : U32)), 1n+n, e1), hb2)
      Equal.trans(Nat, U32.to_nat(Tar.llen(t, (a + 1 : U32))), Nat.add(U32.to_nat((a + 1 : U32)), m), Nat.add(n, 1n+m), LLV(t, (a + 1 : U32), U, eU, hb3),
        Equal.trans(Nat, Nat.add(U32.to_nat((a + 1 : U32)), m), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.cong(Nat, Nat, z => Nat.add(z, m), U32.to_nat((a + 1 : U32)), 1n+n, e1), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)))

def CLAMP(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# Exported: a fill of k at off, k clamped to size - off with size = |z|:
# k bytes come back
def LLF(+z: List<&2, U32>, +size: U64.U64, +hS: {U64.to_nat(size) == Pk.lenn(z) : Nat}, +off: U64.U64, +room: U32)
    -> {Tar.llen(Sc.fill(z, off, U64.clamp(U64.sub_sat(size, off), room)), 0) == U64.clamp(U64.sub_sat(size, off), room) : U32}:
  +k = U64.clamp(U64.sub_sat(size, off), room)
  +o = U64.to_nat(off)
  +K = U32.to_nat(k)
  +bs = Sc.fill(z, off, k)
  +h1 = Nt.le.rw(K, Nat.min(U64.to_nat(U64.sub_sat(size, off)), U32.to_nat(room)), U64.to_nat(U64.sub_sat(size, off)), CLAMP(U64.sub_sat(size, off), room), MINL(U64.to_nat(U64.sub_sat(size, off)), U32.to_nat(room)))
  +e2 = Equal.trans(Nat, U64.to_nat(U64.sub_sat(size, off)), Nat.sub(U64.to_nat(size), o), Nat.sub(Pk.lenn(z), o), UP.SUBSAT(size, off), Equal.cong(Nat, Nat, y => Nat.sub(y, o), U64.to_nat(size), Pk.lenn(z), hS))
  +h3 = Nt.le.rwb(K, U64.to_nat(U64.sub_sat(size, off)), Nat.sub(Pk.lenn(z), o), e2, h1)
  +eL = TDK(z, o, K, h3)
  +hb = Nt.lt.rw(Nat.add(U32.to_nat(0), Pk.lenn(bs)), K, Arr.C4.Nat.up(32n, 1n), eL, Nt.u.val(k))
  Nt.uinj(Tar.llen(bs, 0), k, Equal.trans(Nat, U32.to_nat(Tar.llen(bs, 0)), Nat.add(U32.to_nat(0), Pk.lenn(bs)), K, LLV(bs, 0, Arr.C4.Nat.up(32n, 1n), {==}, hb), eL))

# U32's is_lt is irreflexive
def ULT(+k: U32) -> {U32.is_lt(k, k) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(k, k), Nat.is_lt(U32.to_nat(k), U32.to_nat(k)), False{}, Arr.AR.u32.lt(k, k), Pk.lt.irrefl(U32.to_nat(k)))

# The reader's size
# -----------------

def gsz(v: Sc.Sv) -> U64.U64:
  match v:
    case Sc.Sv{r, g}:
      match g:
        case Rr.Gi{inb, size, cin}:
          size

# a window answer keeps the size
def GWG(t: Array<U32> & U32 & Rr.Rd, +inb: U64.U64, +size: U64.U64, +cin: U32, +s: U32, +lim: U32) -> {gsz(Sc.win_go(t, Rr.Gi{inb, size, cin}, s, lim)) == size : U64.U64}:
  match t:
    case (a, +pos, r):
      {==}

def GSW(v: Sc.Sv, +s: U32, +lim: U32) -> {gsz(Sc.win(v, s, lim)) == gsz(v) : U64.U64}:
  match v:
    case Sc.Sv{r, g}:
      match g:
        case Rr.Gi{+inb, +size, +cin}:
          GWG(Rr.take(r), inb, size, cin, s, lim)

def GSY(v: Sc.Sv, +lim: U32) -> {gsz(Sc.yield(v, lim)) == gsz(v) : U64.U64}:
  match v:
    case Sc.Sv{r, g}:
      match g:
        case Rr.Gi{+inb, +size, +cin}:
          {==}

# the fill's read is never short: the size kept
def GSI(tr: Array<U32> & U32 & U32 & Rr.Rd, +inb: U64.U64, +size: U64.U64, +cin: U32, +z: List<&2, U32>, +lim: U32, +hS: {U64.to_nat(size) == Pk.lenn(z) : Nat})
    -> {gsz(Sc.fed_in(tr, Rr.Gi{inb, size, cin}, z, lim)) == size : U64.U64}:
  match tr:
    case (A, +nn, +p, r2):
      +off = U64.add_u32(inb, nn)
      +k = U64.clamp(U64.sub_sat(size, off), (cin - 16 - nn : U32))
      +bs = Sc.fill(z, off, k)
      +eg = Equal.trans(U32, BL.len(bs), Tar.llen(bs, 0), k, Equal.sym(U32, Tar.llen(bs, 0), BL.len(bs), GZR1.LL(bs, 0)), LLF(z, size, hS, off, (cin - 16 - nn : U32)))
      +e1 = Equal.cong(U32, U64.U64, x => gsz(Sc.fed_go(Dr.put_bytes(bs, A, nn), nn, x, r2, Sc.sized(U32.is_lt(x, k), Rr.Gi{inb, size, cin}, U64.add_u32(off, x)), lim)), BL.len(bs), k, eg)
      +e2 = Equal.cong(Bool, U64.U64, b => gsz(Sc.fed_go(Dr.put_bytes(bs, A, nn), nn, k, r2, Sc.sized(b, Rr.Gi{inb, size, cin}, U64.add_u32(off, k)), lim)), U32.is_lt(k, k), False{}, ULT(k))
      Equal.trans(U64.U64, gsz(Sc.fed_go(Dr.put_bytes(bs, A, nn), nn, BL.len(bs), r2, Sc.sized(U32.is_lt(BL.len(bs), k), Rr.Gi{inb, size, cin}, U64.add_u32(off, BL.len(bs))), lim)), gsz(Sc.fed_go(Dr.put_bytes(bs, A, nn), nn, k, r2, Sc.sized(U32.is_lt(k, k), Rr.Gi{inb, size, cin}, U64.add_u32(off, k)), lim)), size, e1, e2)

def GSC(c: Rr.Rd & U32, +inb: U64.U64, +size: U64.U64, +cin: U32, +z: List<&2, U32>, +lim: U32, +hS: {U64.to_nat(size) == Pk.lenn(z) : Nat})
    -> {gsz(Sc.feed_go(c, Rr.Gi{inb, size, cin}, z, lim)) == size : U64.U64}:
  match c:
    case (r1, +s0):
      GSI(Rr.take_in(r1), U64.add_u32(inb, s0), size, cin, z, lim, hS)

# Exported: a feed keeps the size (|z|)
def GSF(v: Sc.Sv, +z: List<&2, U32>, +lim: U32, +hS: {U64.to_nat(gsz(v)) == Pk.lenn(z) : Nat}) -> {U64.to_nat(gsz(Sc.feed(v, z, lim))) == Pk.lenn(z) : Nat}:
  match v:
    case Sc.Sv{r, g}:
      match g:
        case Rr.Gi{+inb, +size, +cin}:
          Equal.trans(Nat, U64.to_nat(gsz(Sc.feed_go(Rr.compact_in(r), Rr.Gi{inb, size, cin}, z, lim))), U64.to_nat(size), Pk.lenn(z), Equal.cong(U64.U64, Nat, y => U64.to_nat(y), gsz(Sc.feed_go(Rr.compact_in(r), Rr.Gi{inb, size, cin}, z, lim)), size, GSC(Rr.compact_in(r), inb, size, cin, z, lim, hS)), hS)

# The file's fill answer
# ---------------------

# core's SOFeed after the model's QFill (wb_go of z's bytes at off, the
# count asked)
def ffile(q: Rr.Gq, +z: List<&2, U32>) -> Rr.Gq:
  match q:
    case Rr.GFill{a, +off, +start, +k, gs}:
      Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), a, start), start, k, gs)
    case _:
      Rr.GBad{Rr.RBadData{}}

# the file's answer to the reader's fill is gzr1's (stdin) answer
def FFQ(tr: Array<U32> & U32 & U32 & Rr.Rd, +inb: U64.U64, +size: U64.U64, +cin: U32, +z: List<&2, U32>, +hS: {U64.to_nat(size) == Pk.lenn(z) : Nat})
    -> {ffile(Rr.gs_fill(tr, Rr.Gi{inb, size, cin}), z) == GZR1.ff(Rr.gs_fill(tr, Rr.Gi{inb, size, cin}), z) : Rr.Gq}:
  match tr:
    case (A, +nn, +p, r2):
      +off = U64.add_u32(inb, nn)
      +k = U64.clamp(U64.sub_sat(size, off), (cin - 16 - nn : U32))
      +bs = Sc.fill(z, off, k)
      +e1 = Equal.cong(U32, Rr.Gq, x => Tar.gz_fed(Tar.wb_go(bs, A, nn), nn, x, Tar.gs_sized(U32.is_lt(x, k), Rr.Gs{r2, Rr.Gi{inb, size, cin}}, U64.add_u32(off, x))), k, Tar.llen(bs, 0), Equal.sym(U32, Tar.llen(bs, 0), k, LLF(z, size, hS, off, (cin - 16 - nn : U32))))
      +e0 = Equal.cong(Bool, Rr.Gq, b => Tar.gz_fed(Tar.wb_go(bs, A, nn), nn, k, Tar.gs_sized(b, Rr.Gs{r2, Rr.Gi{inb, size, cin}}, U64.add_u32(off, k))), False{}, U32.is_lt(k, k), Equal.sym(Bool, U32.is_lt(k, k), False{}, ULT(k)))
      Equal.trans(Rr.Gq, Tar.gz_fed(Tar.wb_go(bs, A, nn), nn, k, Rr.Gs{r2, Rr.Gi{inb, size, cin}}), Tar.gz_fed(Tar.wb_go(bs, A, nn), nn, k, Tar.gs_sized(U32.is_lt(k, k), Rr.Gs{r2, Rr.Gi{inb, size, cin}}, U64.add_u32(off, k))), Tar.gz_fed(Tar.wb_go(bs, A, nn), nn, Tar.llen(bs, 0), Tar.gs_sized(U32.is_lt(Tar.llen(bs, 0), k), Rr.Gs{r2, Rr.Gi{inb, size, cin}}, U64.add_u32(off, Tar.llen(bs, 0)))), e0, e1)

def FFC(c: Rr.Rd & U32, +inb: U64.U64, +size: U64.U64, +cin: U32, +z: List<&2, U32>, +hS: {U64.to_nat(size) == Pk.lenn(z) : Nat})
    -> {ffile(Rr.gs_feed(c, Rr.Gi{inb, size, cin}), z) == GZR1.ff(Rr.gs_feed(c, Rr.Gi{inb, size, cin}), z) : Rr.Gq}:
  match c:
    case (r1, +s0):
      FFQ(Rr.take_in(r1), U64.add_u32(inb, s0), size, cin, z, hS)

# whether a status asks for input
def SIN(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RIn{}:
      True{}
    case _:
      False{}

# at a state asking for input, with size |z|, the two answers agree
def FV(v: Sc.Sv, +z: List<&2, U32>, +hS: {U64.to_nat(gsz(v)) == Pk.lenn(z) : Nat}, +hf: {Sc.status(v) == Rr.RIn{} : Rr.Rs})
    -> {ffile(GZR1.ga(v), z) == GZR1.ff(GZR1.ga(v), z) : Rr.Gq}:
  match v:
    case Sc.Sv{r, g}:
      match r:
        case Rr.Rd{z0, crc, cnt, total, from, at, eof0, st}:
          match st:
            case Rr.RIn{}:
              match g:
                case Rr.Gi{+inb, +size, +cin}:
                  FFC(Rr.compact_in(Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RIn{}}), inb, size, cin, z, hS)
            case Rr.RGo{}:
              Arr.C1.Bool.clash.ft({ffile(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RGo{}}, g}), z) == GZR1.ff(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RGo{}}, g}), z) : Rr.Gq}, Equal.cong(Rr.Rs, Bool, y => SIN(y), Rr.RGo{}, Rr.RIn{}, hf))
            case Rr.RFull{}:
              Arr.C1.Bool.clash.ft({ffile(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RFull{}}, g}), z) == GZR1.ff(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RFull{}}, g}), z) : Rr.Gq}, Equal.cong(Rr.Rs, Bool, y => SIN(y), Rr.RFull{}, Rr.RIn{}, hf))
            case Rr.RDone{}:
              Arr.C1.Bool.clash.ft({ffile(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RDone{}}, g}), z) == GZR1.ff(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RDone{}}, g}), z) : Rr.Gq}, Equal.cong(Rr.Rs, Bool, y => SIN(y), Rr.RDone{}, Rr.RIn{}, hf))
            case Rr.RBadCrc{}:
              Arr.C1.Bool.clash.ft({ffile(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RBadCrc{}}, g}), z) == GZR1.ff(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RBadCrc{}}, g}), z) : Rr.Gq}, Equal.cong(Rr.Rs, Bool, y => SIN(y), Rr.RBadCrc{}, Rr.RIn{}, hf))
            case Rr.RBadSize{}:
              Arr.C1.Bool.clash.ft({ffile(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RBadSize{}}, g}), z) == GZR1.ff(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RBadSize{}}, g}), z) : Rr.Gq}, Equal.cong(Rr.Rs, Bool, y => SIN(y), Rr.RBadSize{}, Rr.RIn{}, hf))
            case Rr.RBadData{}:
              Arr.C1.Bool.clash.ft({ffile(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RBadData{}}, g}), z) == GZR1.ff(GZR1.ga(Sc.Sv{Rr.Rd{z0, crc, cnt, total, from, at, eof0, Rr.RBadData{}}, g}), z) : Rr.Gq}, Equal.cong(Rr.Rs, Bool, y => SIN(y), Rr.RBadData{}, Rr.RIn{}, hf))

def AFF.k(v: Sc.Sv, -w: Sc.Sv, +ew: {w == v : Sc.Sv}, +z: List<&2, U32>, +hS: {U64.to_nat(gsz(v)) == Pk.lenn(z) : Nat}, +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +hh: {GZR1.ga(v) == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq},
    p: Pair({Sc.status(w) == Rr.RIn{} : Rr.Rs}, {GZR1.fq(Arr.AR.toArr(t), off, start, k, gs, z) == GZR1.ga(Sc.feed(w, z, Rr.out_lim())) : Rr.Gq}))
    -> Pair({Sc.status(v) == Rr.RIn{} : Rr.Rs}, {Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs) == GZR1.ga(Sc.feed(v, z, Rr.out_lim())) : Rr.Gq}):
  match p:
    case (+hfw, +ew2):
      +hf = Equal.trans(Rr.Rs, Sc.status(v), Sc.status(w), Rr.RIn{}, Equal.cong(Sc.Sv, Rr.Rs, y => Sc.status(y), v, w, Equal.sym(Sc.Sv, w, v, ew)), hfw)
      +e = Equal.trans(Rr.Gq, GZR1.fq(Arr.AR.toArr(t), off, start, k, gs, z), GZR1.ga(Sc.feed(w, z, Rr.out_lim())), GZR1.ga(Sc.feed(v, z, Rr.out_lim())), ew2, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(Sc.feed(y, z, Rr.out_lim())), w, v, ew))
      +e1 = Equal.cong(Rr.Gq, Rr.Gq, q => ffile(q, z), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, GZR1.ga(v), Equal.sym(Rr.Gq, GZR1.ga(v), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, hh))
      +e2 = Equal.cong(Rr.Gq, Rr.Gq, q => GZR1.ff(q, z), GZR1.ga(v), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, hh)
      (hf, Equal.trans(Rr.Gq, ffile(Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, z), ffile(GZR1.ga(v), z), GZR1.ga(Sc.feed(v, z, Rr.out_lim())), e1,
        Equal.trans(Rr.Gq, ffile(GZR1.ga(v), z), GZR1.ff(GZR1.ga(v), z), GZR1.ga(Sc.feed(v, z, Rr.out_lim())), FV(v, z, hS, hf),
          Equal.trans(Rr.Gq, GZR1.ff(GZR1.ga(v), z), GZR1.ff(Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, z), GZR1.ga(Sc.feed(v, z, Rr.out_lim())), e2, e))))

# Exported: the file's answer to a fill request is the request of sched's
# feed of the state (and the state asked for input); v and w: two copies
def AFF(v: Sc.Sv, w: Sc.Sv, +ew: {w == v : Sc.Sv}, +z: List<&2, U32>, +hS: {U64.to_nat(gsz(v)) == Pk.lenn(z) : Nat}, +t: Arr.D.BT, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +hh: {GZR1.ga(v) == Rr.GFill{Arr.AR.toArr(t), off, start, k, gs} : Rr.Gq})
    -> Pair({Sc.status(v) == Rr.RIn{} : Rr.Rs}, {Tar.gz_fed(Tar.wb_go(Sc.fill(z, off, k), Arr.AR.toArr(t), start), start, k, gs) == GZR1.ga(Sc.feed(v, z, Rr.out_lim())) : Rr.Gq}):
  AFF.k(v, w, ew, z, hS, t, off, start, k, gs, hh, GZR1.AF(w, z, t, off, start, k, gs, Equal.trans(Rr.Gq, GZR1.ga(w), GZR1.ga(v), Rr.GFill{Arr.AR.toArr(t), off, start, k, gs}, Equal.cong(Sc.Sv, Rr.Gq, y => GZR1.ga(y), w, v, ew), hh)))
