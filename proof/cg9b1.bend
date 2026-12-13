# tar_entries, create half, gzip (bridge-gzo 25), step 9b1: EC_MK, the
# end's facts (cg8g0 ENDF) to CE24.CEZ of the gz output (cg9 ENDCT), by
# cg9b's ECP and the stream's U64 size bound. The bound: gzip-frame's
# size_any (2 |S| <= 3 |A| + 183 J + 36, A the batches' bytes, J their
# count), every batch but the last at least 183 bytes (ENDF's bmf True:
# CB, 183 J <= |A| + 183), |A| = |P| <= t (GK True's pinned T = arch_cap +
# 2^32, t its value), so 2 |S| < 2 (3 t + 220) and |S| < to_nat(X) for the
# U64 word X = T + (T + (T + 220)), no carry (concrete words; t itself is
# never unfolded: the arithmetic is over the variable T, as cr38 NB0; GK
# True pins T by a U64 equation, never by its value).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/deflate/batches.bend as Bt
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ./ce2.bend as CE2
import ./ce24.bend as CE24
import ./cg1.bend as CG1
import ./cg8g0.bend as G0
import ./cg9b.bend as CG9B
import ./cg9.bend as CG9

# The batch count
# ---------------

# 183 J <= |A| + 183 when every batch but the last holds 183 bytes or more
def CB(bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +h: {G0.bmin(bs) == True{} : Bool})
    -> {Nat.is_lt(Nat.mul(Bt.batch_count(Lk.up(CG1.snoc(bs, xs))), 183n), 1n+Nat.add(Pk.lenn(CG9B.AL(CG1.snoc(bs, xs))), 183n)) == True{} : Bool}:
  match bs:
    case Nil{}:
      Nt.le.addl(Pk.lenn(CG9B.AL(CG1.snoc([], xs))), 183n)
    case Con{+b, +t}:
      -L = List<&2, U32>
      +AL1 = CG9B.AL(CG1.snoc(t, xs))
      +A1 = Pk.lenn(AL1)
      +c = Bt.batch_count(Lk.up(CG1.snoc(t, xs)))
      +hb : {Nat.is_lt(183n, 1n+Pk.lenn(b)) == True{} : Bool} = Arr.BP.and.l(Nat.is_lt(182n, Pk.lenn(b)), G0.bmin(t), h)
      +ih = CB(t, xs, Arr.BP.and.r(Nat.is_lt(182n, Pk.lenn(b)), G0.bmin(t), h))
      +s = Nt.add.le(183n, Nat.mul(c, 183n), Pk.lenn(b), Nat.add(A1, 183n), hb, ih)
      +eL = Equal.trans(Nat, Pk.lenn(R.cat_bytes(b, AL1)), Pk.lenn(List.append(&2, U32, b, AL1)), Nat.add(Pk.lenn(b), A1),
        Equal.cong(L, Nat, z => Pk.lenn(z), R.cat_bytes(b, AL1), List.append(&2, U32, b, AL1), CG9B.CAP(b, AL1)), CG9B.LNA(b, AL1))
      +e = Equal.trans(Nat, Nat.add(Pk.lenn(b), Nat.add(A1, 183n)), Nat.add(Nat.add(Pk.lenn(b), A1), 183n), Nat.add(Pk.lenn(R.cat_bytes(b, AL1)), 183n),
        Equal.sym(Nat, Nat.add(Nat.add(Pk.lenn(b), A1), 183n), Nat.add(Pk.lenn(b), Nat.add(A1, 183n)), Arr.C4.Nat.add_assoc(Pk.lenn(b), A1, 183n)),
        Equal.cong(Nat, Nat, z => Nat.add(z, 183n), Nat.add(Pk.lenn(b), A1), Pk.lenn(R.cat_bytes(b, AL1)), Equal.sym(Nat, Pk.lenn(R.cat_bytes(b, AL1)), Nat.add(Pk.lenn(b), A1), eL)))
      Nt.le.rwb(Nat.add(183n, Nat.mul(c, 183n)), Nat.add(Pk.lenn(b), Nat.add(A1, 183n)), Nat.add(Pk.lenn(R.cat_bytes(b, AL1)), 183n), e, s)

# The arithmetic
# --------------

# c + b < c + d from b < d
def PLT(c: Nat, +b: Nat, +d: Nat, +h: {Nat.is_lt(b, d) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, b), Nat.add(c, d)) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+p):
      PLT(p, b, d, h)

def Y3(+t: Nat) -> Nat:
  Nat.add(t, Nat.add(t, Nat.add(t, 220n)))

# 3 t + (t + 183 + 36) < 2 (3 t + 220)
def Q(+t: Nat) -> {Nat.is_lt(Nat.add(Nat.mul(3n, t), Nat.add(Nat.add(t, 183n), 36n)), Nat.add(Y3(t), Y3(t))) == True{} : Bool}:
  +Y = Y3(t)
  +hm : {Nat.is_lt(Nat.mul(3n, t), Y) == True{} : Bool} = PLT(t, Nat.add(t, Nat.add(t, 0n)), Nat.add(t, Nat.add(t, 220n)), PLT(t, Nat.add(t, 0n), Nat.add(t, 220n), PLT(t, 0n, 220n, {==})))
  +h1 = Nt.le.trans(Nat.add(183n, 36n), 220n, Nat.add(t, Nat.add(t, 220n)), {==},
    Nt.le.trans(220n, Nat.add(t, 220n), Nat.add(t, Nat.add(t, 220n)), Nt.le.addl(t, 220n), Nt.le.addl(t, Nat.add(t, 220n))))
  +hr = Nt.le.rw(Nat.add(Nat.add(t, 183n), 36n), Nat.add(t, Nat.add(183n, 36n)), Y, Arr.C4.Nat.add_assoc(t, 183n, 36n),
    Nt.add.le.r(t, Nat.add(183n, 36n), Nat.add(t, Nat.add(t, 220n)), h1))
  Nt.lt.add2(Nat.mul(3n, t), Y, Nat.add(Nat.add(t, 183n), 36n), Y, hm, hr)

def K220() -> U64.U64:
  U64.from_u32(220)

def X3(+Cw: U64.U64) -> U64.U64:
  U64.add(Cw, U64.add(Cw, U64.add(Cw, K220())))

def TW() -> U64.U64:
  U64.add(Tar.arch_cap(), U64.U64{1, 0})

# a carry fact at the concrete word, moved to the variable
def CY(+Cw: U64.U64, +eCw: {TW() == Cw : U64.U64}, -f: U64.U64 -> Bool, +h: {f(TW()) == False{} : Bool}) -> {f(Cw) == False{} : Bool}:
  Equal.trans(Bool, f(Cw), f(TW()), False{}, Equal.cong(U64.U64, Bool, z => f(z), Cw, TW(), Equal.sym(U64.U64, TW(), Cw, eCw)), h)

# to_nat(X3 Cw) = 3 t + 220, without a carry
def EX(+Cw: U64.U64, +eCw: {TW() == Cw : U64.U64}) -> {U64.to_nat(X3(Cw)) == Y3(U64.to_nat(Cw)) : Nat}:
  +K = K220()
  +t = U64.to_nat(Cw)
  +X1 = U64.add(Cw, K)
  +X2 = U64.add(Cw, X1)
  +h1 = CY(Cw, eCw, z => U64.carry(z, K), {==})
  +h2 = CY(Cw, eCw, z => U64.carry(z, U64.add(z, K)), {==})
  +h3 = CY(Cw, eCw, z => U64.carry(z, U64.add(z, U64.add(z, K))), {==})
  +eK : {U64.to_nat(K) == 220n : Nat} = {==}
  +e1 = Equal.trans(Nat, U64.to_nat(X1), Nat.add(t, U64.to_nat(K)), Nat.add(t, 220n), UP.ADDNC(Cw, K, h1), Equal.cong(Nat, Nat, z => Nat.add(t, z), U64.to_nat(K), 220n, eK))
  +e2 = Equal.trans(Nat, U64.to_nat(X2), Nat.add(t, U64.to_nat(X1)), Nat.add(t, Nat.add(t, 220n)), UP.ADDNC(Cw, X1, h2), Equal.cong(Nat, Nat, z => Nat.add(t, z), U64.to_nat(X1), Nat.add(t, 220n), e1))
  Equal.trans(Nat, U64.to_nat(U64.add(Cw, X2)), Nat.add(t, U64.to_nat(X2)), Y3(t), UP.ADDNC(Cw, X2, h3), Equal.cong(Nat, Nat, z => Nat.add(t, z), U64.to_nat(X2), Nat.add(t, Nat.add(t, 220n)), e2))

# 2 S <= 3 A + 183 J + 36, 183 J <= A + 183, A <= t: S < 1 + to_nat(X3 Cw)
def SZ(+S: Nat, +A: Nat, +J: Nat, +Cw: U64.U64, +eCw: {TW() == Cw : U64.U64},
    +h1: {Nat.is_lt(Nat.double(S), 1n+Nat.add(Nat.add(Nat.mul(3n, A), Nat.mul(J, 183n)), 36n)) == True{} : Bool},
    +hcb: {Nat.is_lt(Nat.mul(J, 183n), 1n+Nat.add(A, 183n)) == True{} : Bool},
    +hA: {Nat.is_lt(A, 1n+U64.to_nat(Cw)) == True{} : Bool}) -> {Nat.is_lt(S, 1n+U64.to_nat(X3(Cw))) == True{} : Bool}:
  +t = U64.to_nat(Cw)
  +Y = Y3(t)
  +m3 = Nat.mul(3n, A)
  +mc = Nat.mul(J, 183n)
  +R0 = Nat.add(Nat.add(m3, mc), 36n)
  +R1 = Nat.add(Nat.mul(3n, t), Nat.add(Nat.add(t, 183n), 36n))
  +hc = Nt.le.trans(mc, Nat.add(A, 183n), Nat.add(t, 183n), hcb, Nt.add.le.l(A, t, 183n, hA))
  +hR = Nt.le.rw(R0, Nat.add(m3, Nat.add(mc, 36n)), R1, Arr.C4.Nat.add_assoc(m3, mc, 36n),
    Nt.add.le(m3, Nat.add(mc, 36n), Nat.mul(3n, t), Nat.add(Nat.add(t, 183n), 36n), Nt.MR(3n, A, t, hA), Nt.add.le.l(mc, Nat.add(t, 183n), 36n, hc)))
  +h2 = Nt.le.lt(Nat.double(S), R1, Nat.add(Y, Y), Nt.le.trans(Nat.double(S), R0, R1, h1, hR), Q(t))
  +h3 = Nt.lt.sub2(Nat.double(S), Nat.double(Y), Nat.add(Y, Y), Nt.dbl.add(Y), h2)
  +h4 = Equal.trans(Bool, Nat.is_lt(S, Y), Nat.is_lt(Nat.double(S), Nat.double(Y)), True{},
    Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(S, Y), Nat.cmp(Nat.double(S), Nat.double(Y)), Equal.sym(Cmp, Nat.cmp(Nat.double(S), Nat.double(Y)), Nat.cmp(S, Y), Nt.dbl.cmp(S, Y))), h3)
  Nt.lt.succ(S, U64.to_nat(X3(Cw)), Nt.lt.sub2(S, U64.to_nat(X3(Cw)), Y, EX(Cw, eCw), h4))

# The end
# -------

# ENDF -> CEZ: the size bound from ENDF's fields, then ECP
def EC(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32,
    endf: G0.ENDF(level, threads, bs, xs, w, roots0, L)) -> CE24.CEZ(w, roots0, CG9B.SEB(level, bs, xs)):
  match endf:
    case (+sc, (+bx, (+ps, (+inp, (+th, (+tr, (+mu, (+log, gf)))))))):
      match gf:
        case (+hcfg, (+hcrc, (+htot, (+fit, (+hbm, (+acc0, (+vo0, (+hH, (+bxi, (+fds, (+hps, gk))))))))))):
          match gk:
            case (+ms, (+hP, (+hrd, (+hok, (+T, (+eT, +hT)))))):
              -LU = List<&2, U32>
              +B = CG1.snoc(bs, xs)
              +P = CE2.plain(ms, 1024n)
              +eP = Equal.trans(LU, CG9B.AL(B), Lk.rev_onto(CG1.hist(B, []), []), P, CG9B.AB(B),
                Equal.trans(LU, Lk.rev_onto(CG1.hist(B, []), []), Lk.rev_onto(List.append(&2, U32, acc0, vo0), []), P,
                  Equal.cong(LU, LU, z => Lk.rev_onto(z, []), CG1.hist(B, []), List.append(&2, U32, acc0, vo0), hH), hP))
              +A = Pk.lenn(CG9B.AL(B))
              +hA = Nt.le.rw(A, Pk.lenn(P), U64.to_nat(T), Equal.cong(LU, Nat, z => Pk.lenn(z), CG9B.AL(B), P, eP), hT)
              +crc = G0.crcs(0, B)
              +n = G0.tots(0, B)
              +G = GR.gz_stream(level, crc, Lk.up(B), n)
              +S = Pk.lenn(CG9B.SEB(level, bs, xs))
              +hsa = GzL.size_any(level, crc, Lk.up(B), n, fit)
              +h1 = Nt.le.rw(Nat.double(S), Nat.double(Pk.lenn(G)), Nat.add(Nat.add(Nat.mul(3n, A), Nat.mul(Bt.batch_count(Lk.up(B)), 183n)), 36n),
                Equal.cong(LU, Nat, z => Nat.double(Pk.lenn(z)), CG9B.SEB(level, bs, xs), G, Equal.sym(LU, G, CG9B.SEB(level, bs, xs), CG9B.SEM(level, bs, xs, crc, n))), hsa)
              +hT2 = SZ(S, A, Bt.batch_count(Lk.up(B)), T, Equal.sym(U64.U64, T, TW(), eT), h1, CB(bs, xs, hbm), hA)
              CG9B.ECP(level, threads, bs, xs, w, roots0, L,
                (sc, (bx, (ps, (inp, (th, (tr, (mu, (log, (hcfg, (hcrc, (htot, (fit, (hbm, (acc0, (vo0, (hH, (bxi, (fds, (hps, (ms, (hP, (hrd, (hok, (T, (eT, hT))))))))))))))))))))))))),
                X3(T), hT2)

# cg9's ENDCT
def EC_MK() -> CG9.ENDCT():
  level => threads => bs => xs => w => roots0 => L => endf => EC(level, threads, bs, xs, w, roots0, L, endf)
