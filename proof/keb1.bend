# tar_entries, create half, KEB part 1 (bridge-emit 6): a member's head
# fill on both sides of tar cz's lockstep (gzip run at bx, plain image at
# CG3.nb(bx)), into CG3S.RB (cg3's relation with the packed sink).
# BCF: a fill's result with ce5 R's facts and the shape facts SH (a non-final
# CfFull ends past L - 266241: CG3S.BND; a CfScan has fuel left), then
# cf_next on both sides (CfNeed: RN; CfScan, scan not done: CG3S.SN.sc_next;
# scan done: TLS; CfFull: TBS). SHH: SH of the head fill cf_go(16384, True,
# CsHead{H, ..}, snk(D, acc, pp), L) (two iterations: the head, then
# CsNext / CsData; the head <= 266240 bytes, L + 266241 < 2^32). KFILLB:
# cr_emit's fill (ce5 CFG for R) on both sides, generic in the Bx.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./aw2.bend as AW2
import ./cg3.bend as CG3
import ./cg3s.bend as CG3S

def spos(ob: Words.Sink) -> U32:
  match ob:
    case Words.Sink{a, cap, +pos}:
      pos

# the shape facts of a fill's result
def SH(cf: Tar.Cf, +L: U32) -> Type:
  match cf:
    case Tar.CfNeed{fuel, more, src, fd, at, a, start, n, cap, pos, path}:
      Unit
    case Tar.CfScan{fuel, ob}:
      {Nat.is_lt(0n, fuel) == True{} : Bool}
    case Tar.CfFull{s, ob, fin}:
      {CG3S.BND(fin, spos(ob), L) == True{} : Bool}

def ULT(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

# BND from the limit below pp + 266241 (no wrap)
def BNDL(fin: Bool, +pp: U32, +L: U32, +h: {Nat.is_lt(U32.to_nat(L), Nat.add(U32.to_nat(pp), 266241n)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(pp), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {CG3S.BND(fin, pp, L) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      +e6 = Pk.eq.true(U32.to_nat(266241), 266241n, {==})
      +hW2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(pp), U32.to_nat(266241)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(U32.to_nat(pp), 266241n), Arr.C4.Nat.up(32n, 1n)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(pp), z), Arr.C4.Nat.up(32n, 1n)), U32.to_nat(266241), 266241n, e6), hW)
      +eA = Equal.trans(Nat, U32.to_nat((pp + 266241 : U32)), Nat.add(U32.to_nat(pp), U32.to_nat(266241)), Nat.add(U32.to_nat(pp), 266241n), Arr.BP.U.add(pp, 266241, hW2),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(pp), z), U32.to_nat(266241), 266241n, e6))
      +e1 = ULT(L, (pp + 266241 : U32))
      +e2 = Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(L), z), U32.to_nat((pp + 266241 : U32)), Nat.add(U32.to_nat(pp), 266241n), eA)
      Equal.trans(Bool, U32.is_lt(L, (pp + 266241 : U32)), Nat.is_lt(U32.to_nat(L), Nat.add(U32.to_nat(pp), 266241n)), True{}, Equal.trans(Bool, U32.is_lt(L, (pp + 266241 : U32)), Nat.is_lt(U32.to_nat(L), U32.to_nat((pp + 266241 : U32))), Nat.is_lt(U32.to_nat(L), Nat.add(U32.to_nat(pp), 266241n)), e1, e2), h)

# a position X at least the limit: BND(False, X, L) (X + 266241 < 2^32)
def BNDX(+X: U32, +L: U32, +hle: {Nat.is_lt(U32.to_nat(L), 1n+U32.to_nat(X)) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(X), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {CG3S.BND(False{}, X, L) == True{} : Bool}:
  +x = U32.to_nat(X)
  +e0 = Nt.add.comm(x, 0n)
  +h1 = Nt.lt.rw(x, Nat.add(x, 0n), Nat.add(x, 266241n), Equal.sym(Nat, Nat.add(x, 0n), x, e0), Nt.lt.addl(x, 0n, 266241n, {==}))
  BNDL(False{}, X, L, Nt.le.lt(U32.to_nat(L), x, Nat.add(x, 266241n), hle, h1), hW)


# the head's second iteration: more m, the source after the head (z: no data)
def SHM(m: Bool, z: Bool, +D: Nat, +L: U32, +H: String, +fd: U32, +sz: U64.U64, +ph: String, +pp: U32, +acc2: List<&2, U32>, +q: U32,
    +hm: {U32.is_lt((pp + Hd.slen(H) : U32), L) == m : Bool}, +eq: {U32.to_nat(q) == U32.to_nat((pp + Hd.slen(H) : U32)) : Nat},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(q), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> SH(Tar.cf_go(16383n, m, Bool.pick(Tar.Cs, z, Tar.CsNext{}, Tar.CsData{fd, sz, U64.zero(), ph}), Words.Sink{Arr.AR.toArr(Pk.packr(D, acc2)), U32.shln(1, D), q}, L), L):
  match m, z:
    case False{}, True{}:
      +hn = Nt.nlt.le(U32.to_nat(L), U32.to_nat((pp + Hd.slen(H) : U32)), Equal.trans(Bool, Nat.is_lt(U32.to_nat((pp + Hd.slen(H) : U32)), U32.to_nat(L)), U32.is_lt((pp + Hd.slen(H) : U32), L), False{}, Equal.sym(Bool, U32.is_lt((pp + Hd.slen(H) : U32), L), Nat.is_lt(U32.to_nat((pp + Hd.slen(H) : U32)), U32.to_nat(L)), ULT((pp + Hd.slen(H) : U32), L)), hm))
      BNDX(q, L, Equal.trans(Bool, Nat.is_lt(U32.to_nat(L), 1n+U32.to_nat(q)), Nat.is_lt(U32.to_nat(L), 1n+U32.to_nat((pp + Hd.slen(H) : U32))), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(L), 1n+x), U32.to_nat(q), U32.to_nat((pp + Hd.slen(H) : U32)), eq), hn), hW)
    case False{}, False{}:
      +hn = Nt.nlt.le(U32.to_nat(L), U32.to_nat((pp + Hd.slen(H) : U32)), Equal.trans(Bool, Nat.is_lt(U32.to_nat((pp + Hd.slen(H) : U32)), U32.to_nat(L)), U32.is_lt((pp + Hd.slen(H) : U32), L), False{}, Equal.sym(Bool, U32.is_lt((pp + Hd.slen(H) : U32), L), Nat.is_lt(U32.to_nat((pp + Hd.slen(H) : U32)), U32.to_nat(L)), ULT((pp + Hd.slen(H) : U32), L)), hm))
      BNDX(q, L, Equal.trans(Bool, Nat.is_lt(U32.to_nat(L), 1n+U32.to_nat(q)), Nat.is_lt(U32.to_nat(L), 1n+U32.to_nat((pp + Hd.slen(H) : U32))), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(L), 1n+x), U32.to_nat(q), U32.to_nat((pp + Hd.slen(H) : U32)), eq), hn), hW)
    case True{}, True{}:
      {==}
    case True{}, False{}:
      Unit{}

# the head's first iteration (c: it fits before L)
def SHC(c: Bool, +D: Nat, +L: U32, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +H: String, +fd: U32, +sz: U64.U64, +ph: String, +acc: List<&2, U32>, +pp: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hlen: {U32.to_nat(Hd.slen(H)) == Pk.lenn(BL.str_bytes(H)) : Nat}, +hbs: {BL.bytes(BL.str_bytes(H)) == BL.str_bytes(H) : List<&2, U32>},
    +hlim: {Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(Hd.slen(H))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hHM: {Nat.is_lt(U32.to_nat(Hd.slen(H)), 266241n) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hc: {U32.is_le((pp + Hd.slen(H) : U32), L) == c : Bool})
    -> SH(Tar.cf_go(16383n, Bool.and(c, U32.is_lt((pp + Hd.slen(H) : U32), L)), Tar.cs_after(c, H, Hd.slen(H), fd, sz, ph), Tar.cs_put(c, H, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp}), L), L):
  match c:
    case False{}:
      +Ln = U32.to_nat(Hd.slen(H))
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(L)
      +nx = (pp + Hd.slen(H) : U32)
      +hPL = Nt.le.lt(Nat.add(P, Ln), Nat.add(Lim, Ln), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(P, Lim, Ln, hl), hlim)
      +eNx = Arr.BP.U.add(pp, Hd.slen(H), hPL)
      +hlt0 = Nt.not.f(Nat.is_lt(Lim, U32.to_nat(nx)), Equal.trans(Bool, False{}, U32.is_le(nx, L), Bool.not(Nat.is_lt(Lim, U32.to_nat(nx))), Equal.sym(Bool, U32.is_le(nx, L), False{}, hc), Arr.BP.U.le(nx, L)))
      +hX = Equal.trans(Bool, Nat.is_lt(Lim, Nat.add(P, Ln)), Nat.is_lt(Lim, U32.to_nat(nx)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Lim, z), Nat.add(P, Ln), U32.to_nat(nx), Equal.sym(Nat, U32.to_nat(nx), Nat.add(P, Ln), eNx)), hlt0)
      +hK = Nt.add.le.r(P, Ln, 266241n, Nt.lt.succ(Ln, 266241n, hHM))
      +hB = Nt.lt.le(Nat.add(P, Ln), Lim, Nat.add(P, 266241n), hX, hK)
      +hWp = Nt.le.lt(Nat.add(P, 266241n), Nat.add(Lim, 266241n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(P, Lim, 266241n, hl), hW)
      BNDL(False{}, pp, L, hB, hWp)
    case True{}:
      +Ln = U32.to_nat(Hd.slen(H))
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(L)
      +nx = (pp + Hd.slen(H) : U32)
      +hPL = Nt.le.lt(Nat.add(P, Ln), Nat.add(Lim, Ln), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(P, Lim, Ln, hl), hlim)
      +eNx = Arr.BP.U.add(pp, Hd.slen(H), hPL)
      +sb = BL.str_bytes(H)
      +acc2 = Lk.rev_onto(sb, acc)
      +S = Pk.lenn(acc2)
      +hf2 = Nt.not.t(Nat.is_lt(Lim, U32.to_nat(nx)), Equal.trans(Bool, True{}, U32.is_le(nx, L), Bool.not(Nat.is_lt(Lim, U32.to_nat(nx))), Equal.sym(Bool, U32.is_le(nx, L), True{}, hc), Arr.BP.U.le(nx, L)))
      +hfit = Nt.le.rw(Nat.add(P, Ln), U32.to_nat(nx), Lim, Equal.sym(Nat, U32.to_nat(nx), Nat.add(P, Ln), eNx), Nt.nlt.le(U32.to_nat(nx), Lim, hf2))
      +eS = Equal.trans(Nat, S, Nat.add(Pk.lenn(sb), Pk.lenn(acc)), Nat.add(P, Ln), Lk.ro.len(sb, acc), CE5.ESW(Ln, P, Pk.lenn(sb), Pk.lenn(acc), hlen, hP))
      +h16 = Nt.le.lt(Nat.add(16n, Nat.add(P, Ln)), Nat.add(16n, Lim), Lk.Bd(D), Nt.add.le.r(16n, Nat.add(P, Ln), Lim, hfit), hBL)
      +hb16 = Nt.lt.rw(Nat.add(16n, S), Nat.add(16n, Nat.add(P, Ln)), Lk.Bd(D), Equal.cong(Nat, Nat, z => Nat.add(16n, z), S, Nat.add(P, Ln), eS), h16)
      +hbS = Nt.lt.k(16n, S, Lk.Bd(D), hb16)
      +eW = AW2.ps.ok(D, hd, h2, H, acc, pp, hP, hbs, hb16)
      +hP2 = Lk.posn.ok(D, h2, sb, acc, pp, hP, hbS)
      +eQ = Equal.trans(Nat, U32.to_nat(Lk.posn(sb, pp)), S, Nat.add(P, Ln), hP2, eS)
      +eq = Equal.trans(Nat, U32.to_nat(Lk.posn(sb, pp)), Nat.add(P, Ln), U32.to_nat(nx), eQ, Equal.sym(Nat, U32.to_nat(nx), Nat.add(P, Ln), eNx))
      +hWq = Nt.le.lt(Nat.add(U32.to_nat(Lk.posn(sb, pp)), 266241n), Nat.add(Lim, 266241n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(U32.to_nat(Lk.posn(sb, pp)), Lim, 266241n, Nt.le.rw(U32.to_nat(Lk.posn(sb, pp)), Nat.add(P, Ln), Lim, eQ, hfit)), hW)
      %Equal.sym(Words.Sink, Words.put_str(H, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp}), Words.Sink{Arr.AR.toArr(Pk.packr(D, acc2)), U32.shln(1, D), Lk.posn(sb, pp)}, eW) : SH(Tar.cf_go(16383n, U32.is_lt(nx, L), Bool.pick(Tar.Cs, U64.is_zero(sz), Tar.CsNext{}, Tar.CsData{fd, sz, U64.zero(), ph}), _, L), L)
      SHM(U32.is_lt(nx, L), U64.is_zero(sz), D, L, H, fd, sz, ph, pp, acc2, Lk.posn(sb, pp), {==}, eq, hWq)

# the head fill's shape
def SHH(+D: Nat, +L: U32, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +H: String, +fd: U32, +sz: U64.U64, +ph: String, +acc: List<&2, U32>, +pp: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hlen: {U32.to_nat(Hd.slen(H)) == Pk.lenn(BL.str_bytes(H)) : Nat}, +hbs: {BL.bytes(BL.str_bytes(H)) == BL.str_bytes(H) : List<&2, U32>},
    +hlim: {Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(Hd.slen(H))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hHM: {Nat.is_lt(U32.to_nat(Hd.slen(H)), 266241n) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> SH(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, CE4.snk(D, acc, pp), L), L):
  SHC(U32.is_le((pp + Hd.slen(H) : U32), L), D, L, hd, h2, hBL, H, fd, sz, ph, acc, pp, hP, hl, hlen, hbs, hlim, hHM, hW, {==})

# The fill's result on both sides
# -------------------------------

# bytes_ok of a sink's acc from V's
def BACC(acc: List<&2, U32>, -c: List<&2, U32>, -V: List<&2, U32>, +hV: {Lk.rev_onto(acc, c) == V : List<&2, U32>}, +hb: {BL.bytes_ok(V) == True{} : Bool}) -> {BL.bytes_ok(acc) == True{} : Bool}:
  +hby = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(acc, c)), BL.bytes_ok(V), True{}, Equal.cong(List<&2, U32>, Bool, y => BL.bytes_ok(y), Lk.rev_onto(acc, c), V, hV), hb)
  CE9.BYL(acc, c, CE9.BYR2(acc, c, hby))

# the batch-out leaf on both sides (src copied by cg3 CSD)
def TBF(-src: Tar.Cs, +D: Nat, +L: U32, +acc: List<&2, U32>, +pp: U32, +fin: Bool, +sc: Tar.Sc, +bx: Tar.Bx, -dn: Bool,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, +hba: {BL.bytes_ok(acc) == True{} : Bool},
    +hbn: {CG3S.BND(fin, pp, L) == True{} : Bool},
    d: Sigma<&1, &1, Tar.Cs, p => Sigma<&1, &1, Tar.Cs, q => Sigma<&1, &1, {p == src : Tar.Cs}, z => {q == src : Tar.Cs}>>>)
    -> CG3S.RB(D, L, Tar.cf_next(Tar.CfFull{src, CE4.snk(D, acc, pp), fin}, sc, bx, dn), Tar.cf_next(Tar.CfFull{src, CE4.snk(D, acc, pp), fin}, sc, CG3.nb(bx), dn)):
  match d:
    case (p, (q, (+ep, +eq))):
      %eq : CG3S.RB(D, L, Tar.cf_next(Tar.CfFull{src, CE4.snk(D, acc, pp), fin}, sc, bx, dn), Tar.cf_next(Tar.CfFull{_, CE4.snk(D, acc, pp), fin}, sc, CG3.nb(bx), dn))
      %ep : CG3S.RB(D, L, Tar.cf_next(Tar.CfFull{_, CE4.snk(D, acc, pp), fin}, sc, bx, dn), Tar.cf_next(Tar.CfFull{q, CE4.snk(D, acc, pp), fin}, sc, CG3.nb(bx), dn))
      +pq = Equal.trans(Tar.Cs, p, src, q, ep, Equal.sym(Tar.Cs, q, src, eq))
      +eg = Equal.cong(Tar.Cs, Tar.Go, z => CG3.TBG(z, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), p, q, pq)
      (CG3.TBG(p, Pk.packr(D, acc), U32.shln(1, D), pp, fin, sc, bx), ({==}, (True{}, (False{}, (q, (acc, (pp, (fin, (sc, (bx, (eg, ({==}, ((hP, (hl, hba)), hbn)))))))))))))

def BCF(cf: Tar.Cf, done: Bool, +sc: Tar.Sc, +bx: Tar.Bx, +D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +L: U32,
    +hb: {BL.bytes_ok(V) == True{} : Bool}, r: CE5.R(cf, D, d, V, L), sh: SH(cf, L))
    -> CG3S.RB(D, L, Tar.cf_next(cf, sc, bx, done), Tar.cf_next(cf, sc, CG3.nb(bx), done)):
  match cf, done:
    case Tar.CfNeed{fuel, more, src, fd, at, a, start, n, cap, pos, path}, dn:
      (Tar.cf_next(Tar.CfNeed{fuel, more, src, fd, at, a, start, n, cap, pos, path}, sc, bx, dn), ({==}, (False{}, ({==}, ({==}, {==})))))
    case Tar.CfScan{fuel, ob}, False{}:
      CG3S.SN.sc_next(D, L, sc, fuel, ob, bx)
    case Tar.CfScan{+fuel, ob}, True{}:
      match r:
        case (+acc, r1):
          match r1:
            case (+pp, r2):
              match r2:
                case (+eob, r3):
                  match r3:
                    case (+hP, r4):
                      match r4:
                        case (+hl, r5):
                          match r5:
                            case (hs, +hV):
                              +hba = BACC(acc, CE4.cb(Tar.CsNext{}, d), V, hV, hb)
                              %Equal.sym(Words.Sink, ob, CE4.snk(D, acc, pp), eob) : CG3S.RB(D, L, Tar.cf_next(Tar.CfScan{fuel, _}, sc, bx, True{}), Tar.cf_next(Tar.CfScan{fuel, _}, sc, CG3.nb(bx), True{}))
                              (CG3.TG(fuel, Pk.packr(D, acc), U32.shln(1, D), pp, sc, bx), ({==}, (True{}, (True{}, (fuel, (acc, (pp, (sc, (bx, ({==}, ({==}, ((hP, (hl, hba)), sh))))))))))))
    case Tar.CfFull{src, ob, +fin}, dn:
      match r:
        case (+acc, r1):
          match r1:
            case (+pp, r2):
              match r2:
                case (+eob, r3):
                  match r3:
                    case (+hP, r4):
                      match r4:
                        case (+hl, r5):
                          match r5:
                            case (hs, +hV):
                              +hba = BACC(acc, CE4.cb(src, d), V, hV, hb)
                              +hbn = Equal.trans(Bool, CG3S.BND(fin, pp, L), CG3S.BND(fin, spos(ob), L), True{},
                                Equal.cong(Words.Sink, Bool, x => CG3S.BND(fin, spos(x), L), CE4.snk(D, acc, pp), ob, Equal.sym(Words.Sink, ob, CE4.snk(D, acc, pp), eob)), sh)
                              %Equal.sym(Words.Sink, ob, CE4.snk(D, acc, pp), eob) : CG3S.RB(D, L, Tar.cf_next(Tar.CfFull{src, _, fin}, sc, bx, dn), Tar.cf_next(Tar.CfFull{src, _, fin}, sc, CG3.nb(bx), dn))
                              TBF(src, D, L, acc, pp, fin, sc, bx, dn, hP, hl, hba, hbn, CG3.CSD(src))

# a member's head from a scan point's sink, then the fill, on both sides
def KFILLB(+D: Nat, +L: U32, +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +sc: Tar.Sc, +bx: Tar.Bx, -fuel: Nat, +d: List<&2, U32>,
    +H: String, +fd: U32, +sz: U64.U64, +ph: String, +acc: List<&2, U32>, +pp: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hlen: {U32.to_nat(Hd.slen(H)) == Pk.lenn(BL.str_bytes(H)) : Nat}, +hbs: {BL.bytes(BL.str_bytes(H)) == BL.str_bytes(H) : List<&2, U32>},
    +hlim: {Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(Hd.slen(H))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +hHM: {Nat.is_lt(U32.to_nat(Hd.slen(H)), 266241n) == True{} : Bool}, +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    +eL: {Tar.bx_limit(CG3.nb(bx)) == L : U32}, +hba: {BL.bytes_ok(acc) == True{} : Bool},
    +hbc: {BL.bytes_ok(CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d)) == True{} : Bool}, +hdl: {Pk.lenn(d) == U64.to_nat(sz) : Nat})
    -> CG3S.RB(D, L, Tar.cr_emit(H, fd, sz, ph, sc, fuel, CE4.snk(D, acc, pp), bx), Tar.cr_emit(H, fd, sz, ph, sc, fuel, CE4.snk(D, acc, pp), CG3.nb(bx))):
  match bx:
    case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
      match cfg:
        case Tar.Cfg{+g, +v, +o, +l, +dp, +cp, +pl, +ch}:
          +CB = {CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d) : List<&2, U32>}
          %Equal.sym(U32, Tar.bx_limit(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}}), L, eL) : CG3S.RB(D, L, Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, CE4.snk(D, acc, pp), _), sc, Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}}, Tar.sc_done(sc)), Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, CE4.snk(D, acc, pp), _), sc, CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}}), Tar.sc_done(sc)))
          BCF(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, CE4.snk(D, acc, pp), L), Tar.sc_done(sc), sc, Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{g, v, o, l, dp, cp, pl, ch}}, D, d, Lk.rev_onto(acc, CB), L, CE9.BRO(acc, CB, hba, hbc),
            CE5.CFG(D, d, Lk.rev_onto(acc, CB), L, hd, h2, hBL, 16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, acc, pp, hP, hl, (hlen, (hbs, (hlim, hdl))), {==}),
            SHH(D, L, hd, h2, hBL, H, fd, sz, ph, acc, pp, hP, hl, hlen, hbs, hlim, hHM, hW))
