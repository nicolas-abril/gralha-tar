# tar x of a gzip'd archive FILE (bridge-xfile 5), part 4: the source's
# moves at run level, for any oracle (QPreadIn goes to m_other).
#   FILLZ: a fill request of the gzip source over the archive's descriptor
#     fd (not in_fd(): rd_step's gz_fill asks QPreadIn, not QFillIn),
#     answered by the model from the archive's bytes B = inp (hI), the read
#     whole (hR: rd_full lets it on), is xf17's ffile: the reader goes on
#     with gz_fed(wb_go(fill(B, off, k), a, start), start, k, gs) one walk
#     fuel unit later (xf18 FQF steps FQ over it).
#   GKV: a fill the source asks (ga(v) = GFill{.., off, .., k, ..}) is
#     inside the file: k <= size - off (gs_fill's k = clamp(size - off,
#     room)); RDZ: so, with size = |z|, the read of k bytes from off is
#     whole.
#   RDW: a window request is the walk's look at it over CGz (the walk's
#     refill on CGz is core's AcRd{w_shift, gz_next(a, gs, drop_for), fd}:
#     xf18 FQW).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./gzr1.bend as GZR1
import ./rl35.bend as RL35
import ./rl42.bend as RL42
import ./xf1.bend as XF1
import ./xf3.bend as XF3
import ./xf17.bend as XF17
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/deflate/deflate.bend as D
import ../../bend2-libs/deflate/window.bend as W
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# Exported: the file's fill, one model step
def FILLZ(p: Nat, +o: U64.U64, -w: Tar.Want, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +fd: U32, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hn: {U32.is_eq(fd, Tar.in_fd()) == False{} : Bool},
    +B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(Sc.fill(B, off, k), 0), k) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcRd{w, Rr.GFill{a, off, start, k, gs}, fd}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  match p:
    case 0n:
      +e1 = Equal.cong(Bool, Tar.Mt, b => Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(b, w, a, off, start, k, gs, fd, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), U32.is_eq(fd, Tar.in_fd()), False{}, hn)
      +e2 = Equal.cong(List<&2, U32>, Tar.Mt, L => Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, L, U64.to_nat(off)), U32.to_nat(k)), 0), k), Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, L, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, gs), fd}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), inp, B, hI)
      +e3 = Equal.cong(Bool, Tar.Mt, b => Tar.m_turn(Tar.rd_full(b, Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.rd_ok(0, Tar.llen(Sc.fill(B, off, k), 0), k), True{}, hR)
      Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(U32.is_eq(fd, Tar.in_fd()), w, a, off, start, k, gs, fd, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(False{}, w, a, off, start, k, gs, fd, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), e1,
        Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(False{}, w, a, off, start, k, gs, fd, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(Sc.fill(B, off, k), 0), k), Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), e2, e3))

    case 1n+q:
      +e1 = Equal.cong(Bool, Tar.Mt, b => Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(b, w, a, off, start, k, gs, fd, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), U32.is_eq(fd, Tar.in_fd()), False{}, hn)
      +e2 = Equal.cong(List<&2, U32>, Tar.Mt, L => Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(List.take(&2, U32, List.drop(&2, U32, L, U64.to_nat(off)), U32.to_nat(k)), 0), k), Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, L, U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, gs), fd}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), inp, B, hI)
      +e3 = Equal.cong(Bool, Tar.Mt, b => Tar.m_turn(Tar.rd_full(b, Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.rd_ok(0, Tar.llen(Sc.fill(B, off, k), 0), k), True{}, hR)
      Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(U32.is_eq(fd, Tar.in_fd()), w, a, off, start, k, gs, fd, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(False{}, w, a, off, start, k, gs, fd, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), e1,
        Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(False{}, w, a, off, start, k, gs, fd, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), Tar.m_turn(Tar.rd_full(Tar.rd_ok(0, Tar.llen(Sc.fill(B, off, k), 0), k), Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v)), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.m_turn(Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), fd}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), e2, e3))

# a fill's offset and size
def gfo(q: Rr.Gq) -> U64.U64:
  match q:
    case Rr.GFill{a, off, start, k, s}:
      off
    case _:
      U64.zero()

def gfk(q: Rr.Gq) -> U32:
  match q:
    case Rr.GFill{a, off, start, k, s}:
      k
    case _:
      0

def MINA(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINA(x, y)

# gs_fill's k = clamp(size - off, room) <= size - off
def KFT(tr: Array<U32> & U32 & U32 & Rr.Rd, +inb: U64.U64, +size: U64.U64, +cin: U32, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs,
    +hh: {Rr.gs_fill(tr, Rr.Gi{inb, size, cin}) == Rr.GFill{a, off, start, k, gs} : Rr.Gq})
    -> {Nat.is_lt(Nat.sub(U64.to_nat(size), U64.to_nat(off)), U32.to_nat(k)) == False{} : Bool}:
  match tr:
    case (A, +nn, +p, r2):
      +o2 = U64.add_u32(inb, nn)
      +R = U32.to_nat((cin - 16 - nn : U32))
      +k2 = U64.clamp(U64.sub_sat(size, o2), (cin - 16 - nn : U32))
      +X = Nat.sub(U64.to_nat(size), U64.to_nat(off))
      +eo = Equal.cong(Rr.Gq, U64.U64, q => gfo(q), Rr.GFill{A, o2, nn, k2, Rr.Gs{r2, Rr.Gi{inb, size, cin}}}, Rr.GFill{a, off, start, k, gs}, hh)
      +ek = Equal.cong(Rr.Gq, U32, q => gfk(q), Rr.GFill{A, o2, nn, k2, Rr.Gs{r2, Rr.Gi{inb, size, cin}}}, Rr.GFill{a, off, start, k, gs}, hh)
      +eS = Equal.trans(Nat, U64.to_nat(U64.sub_sat(size, o2)), Nat.sub(U64.to_nat(size), U64.to_nat(o2)), X, UP.SUBSAT(size, o2),
        Equal.cong(U64.U64, Nat, y => Nat.sub(U64.to_nat(size), U64.to_nat(y)), o2, off, eo))
      +eK = Equal.trans(Nat, U32.to_nat(k), U32.to_nat(k2), Nat.min(X, R), Equal.cong(U32, Nat, y => U32.to_nat(y), k, k2, Equal.sym(U32, k2, k, ek)),
        Equal.trans(Nat, U32.to_nat(k2), Nat.min(U64.to_nat(U64.sub_sat(size, o2)), R), Nat.min(X, R), RL35.CLAMP(U64.sub_sat(size, o2), (cin - 16 - nn : U32)),
          Equal.cong(Nat, Nat, y => Nat.min(y, R), U64.to_nat(U64.sub_sat(size, o2)), X, eS)))
      Nt.le.nlt(U32.to_nat(k), X, Nt.le.rw(U32.to_nat(k), Nat.min(X, R), X, eK, MINA(X, R)))

def KFC(c: Rr.Rd & U32, +inb: U64.U64, +size: U64.U64, +cin: U32, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs,
    +hh: {Rr.gs_feed(c, Rr.Gi{inb, size, cin}) == Rr.GFill{a, off, start, k, gs} : Rr.Gq})
    -> {Nat.is_lt(Nat.sub(U64.to_nat(size), U64.to_nat(off)), U32.to_nat(k)) == False{} : Bool}:
  match c:
    case (r1, +s0):
      KFT(Rr.take_in(r1), U64.add_u32(inb, s0), size, cin, a, off, start, k, gs, hh)

# Exported: a read of k bytes from off inside z (k <= size - off, size =
# |z|) is whole
def RDZ(+z: List<&2, U32>, +sz: U64.U64, +off: U64.U64, +k: U32, +hs: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hk: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(off)), U32.to_nat(k)) == False{} : Bool})
    -> {Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}:
  +O = U64.to_nat(off)
  +K = U32.to_nat(k)
  +eL = Equal.trans(Nat, U64.to_nat(sz), Pk.lenn(z), List.length(&2, U32, z), hs, Equal.sym(Nat, List.length(&2, U32, z), Pk.lenn(z), XF3.LENL(z)))
  +eD = Equal.trans(Nat, Nat.sub(U64.to_nat(sz), O), Nat.sub(List.length(&2, U32, z), O), List.length(&2, U32, List.drop(&2, U32, z, O)),
    Equal.cong(Nat, Nat, y => Nat.sub(y, O), U64.to_nat(sz), List.length(&2, U32, z), eL),
    Equal.sym(Nat, List.length(&2, U32, List.drop(&2, U32, z, O)), Nat.sub(List.length(&2, U32, z), O), XF1.LDR(z, O)))
  +hK = RL42.RWL(Nat.sub(U64.to_nat(sz), O), List.length(&2, U32, List.drop(&2, U32, z, O)), K, False{}, eD, hk)
  +r = XF3.RDK(Sc.fill(z, off, k), k, Arr.C4.Nat.up(32n, 1n), {==}, XF1.LTK(List.drop(&2, U32, z, O), K, hK))
  %Equal.sym(Bool, U32.is_eq(Tar.llen(Sc.fill(z, off, k), 0), k), True{}, r) : {Bool.and(U32.is_eq(0, 0), _) == True{} : Bool}
  {==}

# Exported: the fill the source asks is inside the file, so read whole when
# the file's size is |z|
def GKV(v: Sc.Sv, +z: List<&2, U32>, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +hh: {GZR1.ga(v) == Rr.GFill{a, off, start, k, gs} : Rr.Gq},
    +hs: {U64.to_nat(XF17.gsz(v)) == Pk.lenn(z) : Nat})
    -> {Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}:
  match v:
    case Sc.Sv{r, +g}:
      match r:
        case Rr.Rd{z0, crc, cnt, total, from, at, eof0, st}:
          match z0:
            case W.Wz{br, out, pos, ph, last}:
              match br:
                case D.Br{a0, bp, nn, buf, bc}:
                  match st:
                    case Rr.RGo{}:
                      Arr.C1.Bool.clash.ft({Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}, Equal.cong(Rr.Gq, Bool, q => GZR1.isf(q), GZR1.ga(Sc.Sv{Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RGo{}}, g}), Rr.GFill{a, off, start, k, gs}, hh))
                    case Rr.RFull{}:
                      Arr.C1.Bool.clash.ft({Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}, Equal.cong(Rr.Gq, Bool, q => GZR1.isf(q), GZR1.ga(Sc.Sv{Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RFull{}}, g}), Rr.GFill{a, off, start, k, gs}, hh))
                    case Rr.RIn{}:
                      match g:
                        case Rr.Gi{+inb, +size, +cin}:
                          RDZ(z, size, off, k, hs, KFC(Rr.compact_in(Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RIn{}}), inb, size, cin, a, off, start, k, gs, hh))
                    case Rr.RDone{}:
                      Arr.C1.Bool.clash.ft({Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}, Equal.cong(Rr.Gq, Bool, q => GZR1.isf(q), GZR1.ga(Sc.Sv{Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RDone{}}, g}), Rr.GFill{a, off, start, k, gs}, hh))
                    case Rr.RBadCrc{}:
                      Arr.C1.Bool.clash.ft({Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}, Equal.cong(Rr.Gq, Bool, q => GZR1.isf(q), GZR1.ga(Sc.Sv{Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RBadCrc{}}, g}), Rr.GFill{a, off, start, k, gs}, hh))
                    case Rr.RBadSize{}:
                      Arr.C1.Bool.clash.ft({Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}, Equal.cong(Rr.Gq, Bool, q => GZR1.isf(q), GZR1.ga(Sc.Sv{Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RBadSize{}}, g}), Rr.GFill{a, off, start, k, gs}, hh))
                    case Rr.RBadData{}:
                      Arr.C1.Bool.clash.ft({Tar.rd_ok(0, Tar.llen(Sc.fill(z, off, k), 0), k) == True{} : Bool}, Equal.cong(Rr.Gq, Bool, q => GZR1.isf(q), GZR1.ga(Sc.Sv{Rr.Rd{W.Wz{D.Br{a0, bp, nn, buf, bc}, out, pos, ph, last}, crc, cnt, total, from, at, eof0, Rr.RBadData{}}, g}), Rr.GFill{a, off, start, k, gs}, hh))

# Exported: a window request is the look at the window over CGz
def RDW(+p: Nat, +o: U64.U64, -w: Tar.Want, -a: Array<U32>, +n: U32, -eof: Bool, -gs: Rr.Gs, +fd: U32, +x: Tar.Xs, +v: Bool)
    -> {Tar.pl_go(1n+p, o, Tar.AcRd{w, Rr.GWin{a, n, eof, gs}, fd}, x, v) == Tar.pl_go(p, o, Tar.AcWin{w, a, Tar.CGz{gs, n, eof, fd}}, x, v) : Tar.Go}:
  {==}
