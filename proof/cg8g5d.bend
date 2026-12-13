# tar_entries, create half, gzip (bridge-gzo 20), step 8g5d: PNL_MK, the
# step at PNL (no parts left) on bridge-gzo 21's revised statement:
#   PNL_MK(sp: G0I.SEEDPT(), zp: ZPT()) : G0.PNLT()
# fin True / KaTrailer: the trailer (cg8g5b PTX) with ENDF (a copy of GF);
# fin False / KaNext{src, dw}: src not a zero source -> NXB (cg8g5c PSXP
# through SEEDPT, the next batch's GB at rc1 = rev_onto(carry acc0, []),
# vo1 = vn(acc0, vo0), sd True); src CsZero / CsDone (the end's zeros) ->
# ZPT, the zero phase's step, a typed parameter (stated here). The other
# (fin, k) pairs: GK is Empty. (Expanded by gen_cg8g5d.py.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ./cg1.bend as CG1
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg5c.bend as CG5C
import ./cg7.bend as CG7
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8i0.bend as G0I
import ./cg8g5a.bend as G5A
import ./cg8g5b.bend as G5B
import ./cg8g5c.bend as G5C
import ./cr28.bend as C28
import ./cr30.bend as C30
import ./cr31.bend as C31

# Lists
# -----

def TDA(acc: List<&2, U32>, n: Nat, +vo: List<&2, U32>)
    -> {List.append(&2, U32, acc, vo) == Lk.lapp(List.take(&2, U32, acc, n), List.append(&2, U32, List.drop(&2, U32, acc, n), vo)) : List<&2, U32>}:
  match acc, n:
    case Nil{}, k:
      {==}
    case Con{+h, t}, 0n:
      {==}
    case Con{+h, +t}, 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.append(&2, U32, t, vo), Lk.lapp(List.take(&2, U32, t, p), List.append(&2, U32, List.drop(&2, U32, t, p), vo)), TDA(t, p, vo))

def TK0(vo: List<&2, U32>) -> {List.take(&2, U32, vo, 0n) == [] : List<&2, U32>}:
  match vo:
    case Nil{}:
      {==}
    case Con{+x, t}:
      {==}

def TKA(acc: List<&2, U32>, n: Nat, +vo: List<&2, U32>, +h: {Nat.is_lt(Pk.lenn(acc), n) == False{} : Bool})
    -> {List.take(&2, U32, List.append(&2, U32, acc, vo), n) == List.take(&2, U32, acc, n) : List<&2, U32>}:
  match acc, n:
    case Nil{}, 0n:
      TK0(vo)
    case Nil{}, 1n+p:
      Arr.C1.Bool.clash.tf({List.take(&2, U32, List.append(&2, U32, Nil{}, vo), 1n+p) == List.take(&2, U32, Nil{}, 1n+p) : List<&2, U32>}, h)
    case Con{+x, t}, 0n:
      {==}
    case Con{+x, +t}, 1n+(+p):
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.take(&2, U32, List.append(&2, U32, t, vo), p), List.take(&2, U32, t, p), TKA(t, p, vo, h))

# The zero phase (a typed parameter)
# ----------------------------------

# at PNL{[], KaNext{src, dw}, ..} after a non-final batch, src the end's zeros (CsZero / CsDone):
# one run step seeds, fills the zeros and goes out as the last batch: PNF False
def ZPT() -> Type:
  @level: U32 -> @threads: U32 -> @bs: List<&2, List<&2, U32>> -> @xs: List<&2, U32> -> @w: Fs.World -> @roots0: List<&2, String> -> @L: U32 -> @U: Nat ->
  @eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat} -> @-T: Tar.Mt -> @hi: {C30.im(C31.mst(T)) == True{} : Bool} -> @hej: G0.EJT(T, w, roots0) ->
  @src: Tar.Cs -> @dw: Array<U32> -> @sc: Tar.Sc -> @bx: Tar.Bx -> @a: Array<U32> -> @ps: M.Ps -> @inp: List<&2, U32> -> @out: List<&2, U32> ->
  @th: U32 -> @tr: List<&2, Ft.Ev> -> @mu: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> ->
  @eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt} ->
  @hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>} ->
  @hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool} ->
  @f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(Tar.KaNext{src, dw}, sc, bx, ps, inp, th, tr, mu, log) ->
  @hz: {G0.zcs(src) == True{} : Bool} ->
  G0.PNF(False{}, T, level, threads, bs, xs, w, roots0, U)

# fin True
# --------

def PT2(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, -T: Tar.Mt,
    +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaTrailer{}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, True{}) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool},
    f: G0.GF(level, threads, bs, xs, True{}, w, roots0, L)(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, mu, log))
    -> G0.PNO(True{}, T, level, threads, bs, xs, w, roots0, L, 0n):
  match f:
    case (+ecfg, (+ecc, (+ett, (+hfit, (+bmf, (+acc0, (+vo0, (+eh, (+bxi, (+fds, (+eps, gk))))))))))):
      match gk:
        case (+ms0, (+hP, (+hrd, (+hok, (+T9, (+eTT, +hT)))))):
          ((sc, (bx, (ps, (inp, (th, (tr, (mu, (log, (ecfg, (ecc, (ett, (hfit, (bmf, (acc0, (vo0, (eh, (bxi, (fds, (eps, (ms0, (hP, (hrd, (hok, (T9, (eTT, hT))))))))))))))))))))))))),
            G5B.PTX(sc, bx, a, ps, inp, out, th, tr, mu, log, T, G0.SB(level, bs, xs, True{}), G0.GF(level, threads, bs, xs, True{}, w, roots0, L),
              G0.crcs(0, CG1.snoc(bs, xs)), G0.tots(0, CG1.snoc(bs, xs)), eT, hS, hso, ecc, ett, (ecfg, (ecc, (ett, (hfit, (bmf, (acc0, (vo0, (eh, (bxi, (fds, (eps, (ms0, (hP, (hrd, (hok, (T9, (eTT, hT)))))))))))))))))))

def PTK(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat, -T: Tar.Mt, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, True{}) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool},
    f: G0.GF(level, threads, bs, xs, True{}, w, roots0, L)(k, sc, bx, ps, inp, th, tr, mu, log))
    -> G0.PNO(True{}, T, level, threads, bs, xs, w, roots0, L, U):
  match k:
    case Tar.KaTrailer{}:
      PT2(level, threads, bs, xs, w, roots0, L, T, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f)
    case Tar.KaNext{src, dw}:
      match f:
        case (ecfg, (ecc, (ett, (hfit, (bmf, (acc0, (vo0, (eh, (bxi, (fds, (eps, gk))))))))))):
          Empty.absurd(G0.PNO(True{}, T, level, threads, bs, xs, w, roots0, L, U), gk)

def PT(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat, -T: Tar.Mt,
    x: CG8F.PNL(T, G0.SB(level, bs, xs, True{}), G0.GF(level, threads, bs, xs, True{}, w, roots0, L)))
    -> G0.PNO(True{}, T, level, threads, bs, xs, w, roots0, L, U):
  match x:
    case (k, (+sc, (+bx, (a, (+ps, (+inp, (+out, (+th, (+tr, (+mu, (+log, (+eT, (+hS, (+hso, f)))))))))))))):
      PTK(level, threads, bs, xs, w, roots0, L, U, T, k, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f)

# fin False, a source that is not the end's zeros: the next batch (NXB)
# ---------------------------------------------------------------------

def PS(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, -T: Tar.Mt, src: Tar.Cs, dw: Array<U32>, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(Tar.KaNext{src, dw}, sc, bx, ps, inp, th, tr, mu, log),
    +hv: {C28.sinv(src, C30.HM()) == True{} : Bool}, sp: G0I.SEEDPT(), +hnz: {G0.zcs(src) == False{} : Bool}, hej: G0.EJT(T, w, roots0))
    -> G0.PNF(True{}, T, level, threads, bs, xs, w, roots0, U):
  match bx:
    case Tar.Bx{+dict, +crc, +total, +base, +bad, +cfg}:
      match f:
        case (+ecfg, (+ecc, (+ett, (+hfit, (+bmf, (+acc0, (+vo0, (+eh, (+bxi, (+fds, (+eps, gk))))))))))):
          match gk:
            case (+edw, (+h32, (+hba, (os, zx)))):
              -LU = List<&2, U32>
              +RC1 = {Lk.rev_onto(R.carry(acc0), []) : List<&2, U32>}
              +TK = {List.take(&2, U32, acc0, 32768n) : List<&2, U32>}
              +VN = {CG7.vn(acc0, vo0) : List<&2, U32>}
              +AV = {List.append(&2, U32, acc0, vo0) : List<&2, U32>}
              +H = {CG1.hist(CG1.snoc(bs, xs), []) : List<&2, U32>}
              +eT2 = G5A.TR(Tar.Cfg, cfg, CG5C.Cz(level, threads), ecfg, c => {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, Tar.Bx{dict, crc, total, base, bad, c}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt}, eT)
              +hH = Equal.trans(LU, H, AV, Lk.lapp(RC1, VN), eh,
                Equal.trans(LU, AV, Lk.lapp(TK, VN), Lk.lapp(RC1, VN), TDA(acc0, 32768n, vo0),
                  Equal.cong(LU, LU, y => Lk.lapp(y, VN), TK, RC1, Equal.sym(LU, RC1, TK, CG7.RC(acc0)))))
              +hC = Equal.trans(LU, Lk.rev_onto(R.carry(H), []), Lk.rev_onto(R.carry(AV), []), RC1,
                Equal.cong(LU, LU, y => Lk.rev_onto(R.carry(y), []), H, AV, eh),
                Equal.trans(LU, Lk.rev_onto(R.carry(AV), []), List.take(&2, U32, AV, 32768n), RC1, CG7.RC(AV),
                  Equal.trans(LU, List.take(&2, U32, AV, 32768n), TK, RC1, TKA(acc0, 32768n, vo0, h32), Equal.sym(LU, RC1, TK, CG7.RC(acc0)))))
              +hrb = Equal.trans(Bool, BL.bytes_ok(RC1), BL.bytes_ok(TK), True{}, Equal.cong(LU, Bool, y => BL.bytes_ok(y), RC1, TK, CG7.RC(acc0)), CG7.BTK(acc0, 32768n, hba))
              +eB = Equal.trans(Tar.Bx, CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})), CG3F.K(CG3.nb(Tar.Bx{32768, G0.crcs(0, CG1.snoc(bs, xs)), total, base, bad, CG5C.Cz(level, threads)})), CG3F.K(CG3.nb(Tar.Bx{32768, G0.crcs(0, CG1.snoc(bs, xs)), G0.tots(0, CG1.snoc(bs, xs)), base, bad, CG5C.Cz(level, threads)})),
                Equal.cong(U32, Tar.Bx, c => CG3F.K(CG3.nb(Tar.Bx{32768, c, total, base, bad, CG5C.Cz(level, threads)})), crc, G0.crcs(0, CG1.snoc(bs, xs)), ecc),
                Equal.cong(U32, Tar.Bx, t => CG3F.K(CG3.nb(Tar.Bx{32768, G0.crcs(0, CG1.snoc(bs, xs)), t, base, bad, CG5C.Cz(level, threads)})), total, G0.tots(0, CG1.snoc(bs, xs)), ett))
              (RC1, (out, (VN, (CG3F.K(CG3.nb(Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)})),
                ((hfit, (bmf, (hS, (hH, (hC, (hrb, (base, (True{}, (G5A.RCN(acc0, h32), ({==}, ({==}, ({==}, eB)))))))))))),
                (M.Ps{w, fds}, (inp, (th, (tr, (mu, (log,
                  G5C.PSXP(T, src, sp, hnz, dw, sc, dict, crc, total, base, bad, a, bxi, w, roots0, level, threads, L, U, eU, acc0, vo0, ps, fds, inp, out, th, tr, mu, log, G5A.TR(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}, eT, z => G0.EJT(z, w, roots0), hej),
                    eT2, edw, eps, h32, hba, hv, os))))))))))))

# fin False: per source
# ---------------------

def PFS(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, -T: Tar.Mt, +hi: {C30.im(C31.mst(T)) == True{} : Bool}, hej: G0.EJT(T, w, roots0), src: Tar.Cs, dw: Array<U32>, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], Tar.KaNext{src, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool},
    f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(Tar.KaNext{src, dw}, sc, bx, ps, inp, th, tr, mu, log), sp: G0I.SEEDPT(), zp: ZPT())
    -> G0.PNO(False{}, T, level, threads, bs, xs, w, roots0, L, U):
  match src:
    case Tar.CsNext{}:
      +hi2 = G5A.TR(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsNext{}, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}, eT, z => {C30.im(C31.mst(z)) == True{} : Bool}, hi)
      +hv = Arr.BP.and.l(C28.sinv(Tar.CsNext{}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx)), Arr.BP.and.r(C30.ibx(bx), Bool.and(C28.sinv(Tar.CsNext{}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx))), hi2))
      (True{}, PS(level, threads, bs, xs, w, roots0, L, U, eU, T, Tar.CsNext{}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, hv, sp, {==}, hej))
    case Tar.CsHead{+h, +len, +fd, +size, +path}:
      +hi2 = G5A.TR(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsHead{h, len, fd, size, path}, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}, eT, z => {C30.im(C31.mst(z)) == True{} : Bool}, hi)
      +hv = Arr.BP.and.l(C28.sinv(Tar.CsHead{h, len, fd, size, path}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx)), Arr.BP.and.r(C30.ibx(bx), Bool.and(C28.sinv(Tar.CsHead{h, len, fd, size, path}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx))), hi2))
      (True{}, PS(level, threads, bs, xs, w, roots0, L, U, eU, T, Tar.CsHead{h, len, fd, size, path}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, hv, sp, {==}, hej))
    case Tar.CsData{+fd, +size, +at, +path}:
      +hi2 = G5A.TR(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsData{fd, size, at, path}, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}, eT, z => {C30.im(C31.mst(z)) == True{} : Bool}, hi)
      +hv = Arr.BP.and.l(C28.sinv(Tar.CsData{fd, size, at, path}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx)), Arr.BP.and.r(C30.ibx(bx), Bool.and(C28.sinv(Tar.CsData{fd, size, at, path}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx))), hi2))
      (True{}, PS(level, threads, bs, xs, w, roots0, L, U, eU, T, Tar.CsData{fd, size, at, path}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, hv, sp, {==}, hej))
    case Tar.CsPad{+left}:
      +hi2 = G5A.TR(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaNext{Tar.CsPad{left}, dw}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}}, eT, z => {C30.im(C31.mst(z)) == True{} : Bool}, hi)
      +hv = Arr.BP.and.l(C28.sinv(Tar.CsPad{left}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx)), Arr.BP.and.r(C30.ibx(bx), Bool.and(C28.sinv(Tar.CsPad{left}, C30.HM()), Tar.cfg_gz(Tar.bx_cfg(bx))), hi2))
      (True{}, PS(level, threads, bs, xs, w, roots0, L, U, eU, T, Tar.CsPad{left}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, hv, sp, {==}, hej))
    case Tar.CsZero{+left}:
      (False{}, zp(level, threads, bs, xs, w, roots0, L, U, eU, T, hi, hej, Tar.CsZero{left}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f, {==}))
    case Tar.CsDone{}:
      (False{}, zp(level, threads, bs, xs, w, roots0, L, U, eU, T, hi, hej, Tar.CsDone{}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f, {==}))
def PFK(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, -T: Tar.Mt, +hi: {C30.im(C31.mst(T)) == True{} : Bool}, hej: G0.EJT(T, w, roots0), k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +eT: {T == Tar.Mt{Tar.SCParts{[], k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == G0.SB(level, bs, xs, False{}) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool},
    f: G0.GF(level, threads, bs, xs, False{}, w, roots0, L)(k, sc, bx, ps, inp, th, tr, mu, log), sp: G0I.SEEDPT(), zp: ZPT())
    -> G0.PNO(False{}, T, level, threads, bs, xs, w, roots0, L, U):
  match k:
    case Tar.KaTrailer{}:
      match f:
        case (ecfg, (ecc, (ett, (hfit, (bmf, (acc0, (vo0, (eh, (bxi, (fds, (eps, gk))))))))))):
          Empty.absurd(G0.PNO(False{}, T, level, threads, bs, xs, w, roots0, L, U), gk)
    case Tar.KaNext{src, dw}:
      PFS(level, threads, bs, xs, w, roots0, L, U, eU, T, hi, hej, src, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f, sp, zp)

def PF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, -T: Tar.Mt, +hi: {C30.im(C31.mst(T)) == True{} : Bool}, hej: G0.EJT(T, w, roots0),
    x: CG8F.PNL(T, G0.SB(level, bs, xs, False{}), G0.GF(level, threads, bs, xs, False{}, w, roots0, L)), sp: G0I.SEEDPT(), zp: ZPT())
    -> G0.PNO(False{}, T, level, threads, bs, xs, w, roots0, L, U):
  match x:
    case (k, (+sc, (+bx, (a, (+ps, (+inp, (+out, (+th, (+tr, (+mu, (+log, (+eT, (+hS, (+hso, f)))))))))))))):
      PFK(level, threads, bs, xs, w, roots0, L, U, eU, T, hi, hej, k, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f, sp, zp)

# The step at PNL
# ---------------

def PM(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat,
    +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, -T: Tar.Mt, +hi: {C30.im(C31.mst(T)) == True{} : Bool}, hej: G0.EJT(T, w, roots0),
    x: CG8F.PNL(T, G0.SB(level, bs, xs, fin), G0.GF(level, threads, bs, xs, fin, w, roots0, L)), sp: G0I.SEEDPT(), zp: ZPT())
    -> G0.PNO(fin, T, level, threads, bs, xs, w, roots0, L, U):
  match fin:
    case True{}:
      PT(level, threads, bs, xs, w, roots0, L, U, T, x)
    case False{}:
      PF(level, threads, bs, xs, w, roots0, L, U, eU, T, hi, hej, x, sp, zp)

def PNL_MK(sp: G0I.SEEDPT(), zp: ZPT()) -> G0.PNLT():
  level => threads => bs => xs => fin => w => roots0 => L => U => eU => T => hi => hej => x => PM(level, threads, bs, xs, fin, w, roots0, L, U, eU, T, hi, hej, x, sp, zp)
