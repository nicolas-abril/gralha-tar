# tar_entries, create half, gzip (bridge-gzo 6): the fill's end (cf_next) in
# lockstep, from ce5's R of the fill: RB with the packed sink. cfk(cf, L): a
# full batch ends past L - 266241 unless final (BND), the scan's next move
# has fuel for the end's zeros. (Hand-written.)
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./cg3.bend as CG3
import ./cg3s.bend as CG3S

def TRG(-A: Type, -x: A, -y: A, e: {x == y : A}, -P: A -> Type, p: P(x)) -> P(y):
  %e : P(_)
  p

# what the fill's end needs of the fill beyond R
def cfk(cf: Tar.Cf, +L: U32) -> Bool:
  match cf:
    case Tar.CfFull{s, Words.Sink{a, cap, pos}, fin}:
      CG3S.BND(fin, pos, L)
    case Tar.CfScan{fuel, ob}:
      Nat.is_lt(0n, fuel)
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      True{}

# a sink's position
def skp(s: Words.Sink) -> U32:
  match s:
    case Words.Sink{a, c, p}:
      p

# the sink's bytes from the fill's V
def FSB(+acc: List<&2, U32>, -s: Tar.Cs, +d: List<&2, U32>, -V: List<&2, U32>, +hV: {Lk.rev_onto(acc, CE4.cb(s, d)) == V : List<&2, U32>}, +hb: {BL.bytes_ok(V) == True{} : Bool})
    -> {BL.bytes_ok(acc) == True{} : Bool}:
  -LU = List<&2, U32>
  +hby = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(acc, CE4.cb(s, d))), BL.bytes_ok(V), True{}, Equal.cong(LU, Bool, y => BL.bytes_ok(y), Lk.rev_onto(acc, CE4.cb(s, d)), V, hV), hb)
  CE9.BYL(acc, CE4.cb(s, d), CE9.BYR2(acc, CE4.cb(s, d), hby))

# the batch-out leaf at a packed sink (cg3 TBK3's copy of src)
def TBSK(+D: Nat, +L: U32, -src: Tar.Cs, +acc: List<&2, U32>, +pp: U32, +fin: Bool, +sc: Tar.Sc, +bx: Tar.Bx,
    hk: CG3S.SNKF(D, L, acc, pp), +hf: {CG3S.BND(fin, pp, L) == True{} : Bool},
    d: Sigma<&1, &1, Tar.Cs, p => Sigma<&1, &1, Tar.Cs, q => Sigma<&1, &1, {p == src : Tar.Cs}, z => {q == src : Tar.Cs}>>>)
    -> CG3S.RB(D, L, CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, CG3.nb(bx))):
  match d:
    case (p, (q, (+ep, +eq))):
      %eq : CG3S.RB(D, L, CG3.TBG(src, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), CG3.TBG(_, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, CG3.nb(bx)))
      %ep : CG3S.RB(D, L, CG3.TBG(_, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), CG3.TBG(q, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, CG3.nb(bx)))
      +pq = Equal.trans(Tar.Cs, p, src, q, ep, Equal.sym(Tar.Cs, q, src, eq))
      +eg = Equal.cong(Tar.Cs, Tar.Go, s => CG3.TBG(s, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), p, q, pq)
      (CG3.TBG(p, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), ({==}, (True{}, (False{}, (q, (acc, (pp, (fin, (sc, (bx, (eg, ({==}, (hk, hf)))))))))))))

# R of a fill without srcok (Data: a copy kept while O's R goes to OSTEPK)
def FS0(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, -s: Tar.Cs, -ob: Words.Sink) -> Type:
  Sigma<&1, &1, List<&2, U32>, acc =>
  Sigma<&1, &1, U32, pp =>
  Sigma<&1, &1, {ob == CE4.snk(D, acc, pp) : Words.Sink}, _ =>
  Sigma<&1, &1, {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, _ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}, _ =>
  {Lk.rev_onto(acc, CE4.cb(s, d)) == V : List<&2, U32>}>>>>>

def RS0(cf: Tar.Cf, +D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32) -> Type:
  match cf:
    case Tar.CfFull{s, ob, done}:
      FS0(D, d, V, limit, s, ob)
    case Tar.CfScan{fuel, ob}:
      FS0(D, d, V, limit, Tar.CsNext{}, ob)
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      Unit

def RSPLIT(cf: Tar.Cf, +D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, r: CE5.R(cf, D, d, V, limit))
    -> Sigma<&1, &1, CE5.R(cf, D, d, V, limit), _ => RS0(cf, D, d, V, limit)>:
  match cf:
    case Tar.CfFull{s, ob, done}:
      match r:
        case (+acc, (+pp, (+eob, (+hP, (+hl, (hs, +hV)))))):
          ((acc, (pp, (eob, (hP, (hl, (hs, hV)))))), (acc, (pp, (eob, (hP, (hl, hV))))))
    case Tar.CfScan{fuel, ob}:
      match r:
        case (+acc, (+pp, (+eob, (+hP, (+hl, (hs, +hV)))))):
          ((acc, (pp, (eob, (hP, (hl, (hs, hV)))))), (acc, (pp, (eob, (hP, (hl, hV))))))
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      (r, Unit{})

def CFB(+D: Nat, +L: U32, cf: Tar.Cf, +sc: Tar.Sc, done: Bool, +bx: Tar.Bx, +d: List<&2, U32>, +V: List<&2, U32>,
    r: RS0(cf, D, d, V, L), +hb: {BL.bytes_ok(V) == True{} : Bool}, +hk: {cfk(cf, L) == True{} : Bool})
    -> CG3S.RB(D, L, Tar.cf_next(cf, sc, bx, done), Tar.cf_next(cf, sc, CG3.nb(bx), done)):
  match cf, done:
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}, dn:
      (Tar.cf_next(Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}, sc, bx, dn), ({==}, (False{}, ({==}, ({==}, {==})))))
    case Tar.CfScan{fuel, ob}, False{}:
      CG3S.SN.sc_next(D, L, sc, fuel, ob, bx)
    case Tar.CfScan{+fuel, ob}, True{}:
      match r:
        case (+acc, (+pp, (+eob, (+hP, (+hl, +hV))))):
          +hba = FSB(acc, Tar.CsNext{}, d, V, hV, hb)
          %Equal.sym(Words.Sink, ob, CE4.snk(D, acc, pp), eob) : CG3S.RB(D, L, Tar.cf_next(Tar.CfScan{fuel, _}, sc, bx, True{}), Tar.cf_next(Tar.CfScan{fuel, _}, sc, CG3.nb(bx), True{}))
          (CG3.TG(fuel, Pk.packr(D, acc), U32.shln(1, D), pp, sc, bx), ({==}, (True{}, (True{}, (fuel, (acc, (pp, (sc, (bx, ({==}, ({==}, ((hP, (hl, hba)), hk))))))))))))
    case Tar.CfFull{s, Words.Sink{a, +cap, +pos}, +fin}, dn:
      match r:
        case (+acc, (+pp, (+eob, (+hP, (+hl, +hV))))):
          +hba = FSB(acc, s, d, V, hV, hb)
          +hpos = Equal.cong(Words.Sink, U32, x => skp(x), Words.Sink{a, cap, pos}, CE4.snk(D, acc, pp), eob)
          +hf = TRG(U32, pos, pp, hpos, x => {CG3S.BND(fin, x, L) == True{} : Bool}, hk)
          %Equal.sym(Words.Sink, Words.Sink{a, cap, pos}, CE4.snk(D, acc, pp), eob) : CG3S.RB(D, L, Tar.cf_next(Tar.CfFull{s, _, fin}, sc, bx, dn), Tar.cf_next(Tar.CfFull{s, _, fin}, sc, CG3.nb(bx), dn))
          TBSK(D, L, s, acc, pp, fin, sc, bx, (hP, (hl, hba)), hf, CG3.CSD(s))
