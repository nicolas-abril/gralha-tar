# bridge-xgz 11, layer 34: the fuel bound of xg24 LGHYPS at ls24b's costs
# (ls27 LF's twin with the gzip potential A; light imports: no ls28).
#   FUELZ(ms, b, hms, Tp, hTp, Tb, hTb, A, eA, o, ho):
#     2 + fs(ls24b csl(ms, bmx ms), A + 8) < lw(xinner o, o)
#   Y1 = to_nat(o) (a stuck term: up(k, Y1) never unfolds), 1 <= |zeros
#   1024| <= |plain| <= Y1 (ls27 LAPP, TLE), |b| <= Y1, Bm <= up(2, Y1), A <= up(4, Y1), A + 8 <= up(5, Y1); ls27 FSB:
#   fs <= up(15, |tarb|) + (A + 8) <= up(16, Y1); 3 + fs <= up(17, Y1) <=
#   up(20, Y1) = Y1 up(20, 1) <= Y1 xinner(o) (rl29 XGE). No closed 2^k
#   beyond up(3, 1) == 8.
#   K6 / K8 / CM / CSL / BM / BMX / FS53: ls24b's and rl53's cost terms are
#   ls27's copies (ls28's proofs, rl53 fs in place of ls13 fs).
import Base
import ../core.bend as Tar
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./ls8.bend as L8
import ./ls24.bend as L24
import ./ls24b.bend as L24B
import ./ls27.bend as L27
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

# The cost terms are ls27's copies
# --------------------------------

def K6(k: Nat) -> {RP6.k5(k) == L27.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 5n+z, RP6.k5(q), L27.k5(q), K6(q))

def K8(k: Nat) -> {L8.k5(k) == L27.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 5n+z, L8.k5(q), L27.k5(q), K8(q))

def CM(m: CE1.Mm, +B: Nat) -> {L24B.cm(m, B) == L27.cm(m, B) : Nat}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          +H : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
          +A1 = RP7.kk(H)
          +A2 = Nat.add(2n, Nat.double(U64.to_nat(sz)))
          Equal.trans(Nat, L24.cu(RP7.pc(H), B, sz),
            Nat.add(Nat.add(4n, 3n+(6n+L27.k5(A1))), Nat.add(L24.gbu(B), 2n+L8.k5(A2))),
            L27.cu(L27.pc(H), B, sz),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(4n, 3n+(6n+z)), Nat.add(L24.gbu(B), 2n+L8.k5(A2))), RP6.k5(A1), L27.k5(A1), K6(A1)),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(4n, 3n+(6n+L27.k5(A1))), Nat.add(L27.gbu(B), 2n+z)), L8.k5(A2), L27.k5(A2), K8(A2)))

def CSL(ms: List<&2, CE1.Mm>, +B: Nat) -> {L24B.csl(ms, B) == L27.csl(ms, B) : List<&2, Nat>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      Equal.trans(List<&2, Nat>, Con{L24B.cm(m, B), L24B.csl(t, B)}, Con{L27.cm(m, B), L24B.csl(t, B)}, Con{L27.cm(m, B), L27.csl(t, B)},
        Equal.cong(Nat, List<&2, Nat>, z => Con{z, L24B.csl(t, B)}, L24B.cm(m, B), L27.cm(m, B), CM(m, B)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{L27.cm(m, B), z}, L24B.csl(t, B), L27.csl(t, B), CSL(t, B)))

def BM(m: CE1.Mm) -> {L24B.bm(m) == L27.bm(m) : Nat}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          {==}

def BMX(ms: List<&2, CE1.Mm>) -> {L24B.bmx(ms) == L27.bmx(ms) : Nat}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      Equal.trans(Nat, Nat.max(L24B.bm(m), L24B.bmx(t)), Nat.max(L27.bm(m), L24B.bmx(t)), Nat.max(L27.bm(m), L27.bmx(t)),
        Equal.cong(Nat, Nat, z => Nat.max(z, L24B.bmx(t)), L24B.bm(m), L27.bm(m), BM(m)),
        Equal.cong(Nat, Nat, z => Nat.max(L27.bm(m), z), L24B.bmx(t), L27.bmx(t), BMX(t)))

def FS53(cs: List<&2, Nat>, +E: Nat) -> {RL53.fs(cs, E) == L27.fs(cs, E) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Equal.cong(Nat, Nat, z => Nat.add(c, z), RL53.fs(r, E), L27.fs(r, E), FS53(r, E))

# The bound
# ---------

# x <= T <= to_nat(o) <= 1 + to_nat(o)
def LB(+x: Nat, +T: U64.U64, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +h: {Nat.is_lt(x, 1n+U64.to_nat(T)) == True{} : Bool})
    -> {Nat.is_lt(x, 1n+U64.to_nat(o)) == True{} : Bool}:
  Nt.le.trans(x, U64.to_nat(T), U64.to_nat(o), h, L27.TLE(T, o, ho))

# Exported: the fuel premise of xg24 LGHYPS at cs = csl(ms, bmx ms)
def FUELZ(+ms: List<&2, CE1.Mm>, +b: List<&2, U32>, +hms: {CE21.msok(ms) == True{} : Bool},
    +Tp: U64.U64, +hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool},
    +Tb: U64.U64, +hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool},
    +A: Nat, +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(b), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> {Nat.is_lt(2n+RL53.fs(L24B.csl(ms, L24B.bmx(ms)), Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}:
  +Y1 : Nat = U64.to_nat(o)
  +XI : Nat = Tar.xinner(o)
  +Lb : Nat = Pk.lenn(b)
  +Lp : Nat = Pk.lenn(CE2.plain(ms, 1024n))
  +L : Nat = Pk.lenn(CE2.tarb(ms))
  +E : Nat = Nat.add(A, 8n)
  +cs : List<&2, Nat> = L24B.csl(ms, L24B.bmx(ms))
  +F : Nat = L27.fs(L27.csl(ms, L27.bmx(ms)), E)
  +e = Equal.trans(Nat, RL53.fs(cs, E), L27.fs(cs, E), F, FS53(cs, E),
    Equal.trans(Nat, L27.fs(cs, E), L27.fs(L27.csl(ms, L24B.bmx(ms)), E), F,
      Equal.cong(List<&2, Nat>, Nat, y => L27.fs(y, E), cs, L27.csl(ms, L24B.bmx(ms)), CSL(ms, L24B.bmx(ms))),
      Equal.cong(Nat, Nat, x => L27.fs(L27.csl(ms, x), E), L24B.bmx(ms), L27.bmx(ms), BMX(ms))))
  +f1 = L27.FSB(ms, L27.bmx(ms), E, hms, L27.BMX(ms, U64.up(Nat.add(7n, 7n), 4n), L27.BD4(14n, 7n, 7n, {==}), hms))
  +hbY = LB(Lb, Tb, o, ho, hTb)
  +hpY = LB(Lp, Tp, o, ho, hTp)
  +hLP = Nt.le.rwb(L, Nat.add(L, Pk.lenn(BL.zeros(1024n))), Lp, Equal.sym(Nat, Lp, Nat.add(L, Pk.lenn(BL.zeros(1024n))), L27.LAPP(CE2.tarb(ms), BL.zeros(1024n))),
    Nt.le.addr(L, Pk.lenn(BL.zeros(1024n))))
  +hLY = Nt.le.trans(L, Lp, Y1, hLP, hpY)
  +hz1 : {Nat.is_lt(1n, 1n+Pk.lenn(BL.zeros(1024n))) == True{} : Bool} = {==}
  +h1 = Nt.le.trans(1n, Pk.lenn(BL.zeros(1024n)), Y1, hz1,
    Nt.le.trans(Pk.lenn(BL.zeros(1024n)), Lp, Y1,
      Nt.le.rwb(Pk.lenn(BL.zeros(1024n)), Nat.add(L, Pk.lenn(BL.zeros(1024n))), Lp, Equal.sym(Nat, Lp, Nat.add(L, Pk.lenn(BL.zeros(1024n))), L27.LAPP(CE2.tarb(ms), BL.zeros(1024n))),
        Nt.le.addl(L, Pk.lenn(BL.zeros(1024n)))), hpY))
  +hS = L27.ADDU(Lb, Lp, 0n, Y1, hbY, hpY)
  +h2 = L27.ADDU(1n, 1n, 0n, Y1, h1, h1)
  +Bm : Nat = Nat.add(Nat.add(Lb, Lp), 2n)
  +hB = L27.ADDU(Nat.add(Lb, Lp), 2n, 1n, Y1, hS, h2)
  +hBB = L27.ADDU(Bm, Bm, 2n, Y1, hB, hB)
  +h1B = L27.ADDU(1n, Bm, 2n, Y1, Nt.le.trans(1n, Y1, U64.up(2n, Y1), h1, L27.UL(2n, Y1)), hB)
  +hA0 = L27.ADDU(Nat.add(Bm, Bm), 1n+Bm, 3n, Y1, hBB, h1B)
  +hA = Nt.le.rw(A, Nat.add(Nat.add(Bm, Bm), 1n+Bm), U64.up(4n, Y1), eA, hA0)
  +h8 : {Nat.is_lt(8n, 1n+U64.up(4n, Y1)) == True{} : Bool} = L27.LIFTN(8n, 1n, 3n, Y1, L27.UPM(3n, 1n, Y1, h1))
  +hE = L27.ADDU(A, 8n, 4n, Y1, hA, h8)
  +hU = L27.UPM(15n, L, Y1, hLY)
  +hF0 = L27.ADDU(U64.up(15n, L), E, 15n, Y1, hU, L27.LIFTN(E, 10n, 5n, Y1, hE))
  +hF = Nt.le.trans(F, Nat.add(U64.up(15n, L), E), U64.up(16n, Y1), f1, hF0)
  +h3 = Nt.le.trans(3n, 8n, U64.up(16n, Y1), {==}, L27.LIFTN(8n, 12n, 4n, Y1, h8))
  +hG = L27.ADDU(3n, F, 16n, Y1, h3, hF)
  +hM = Nt.le.trans(U64.up(17n, Y1), U64.up(20n, Y1), Nat.mul(Y1, XI), L27.UK(17n, 20n, Y1, {==}),
    Nt.le.rw(U64.up(20n, Y1), Nat.mul(Y1, U64.up(20n, 1n)), Nat.mul(Y1, XI), Equal.sym(Nat, Nat.mul(Y1, U64.up(20n, 1n)), U64.up(20n, Y1), L27.MULUP(Y1, 20n)),
      Nt.MR(Y1, U64.up(20n, 1n), XI, RL29.XGE(o, 20n, {==}))))
  +hG2 = Nt.le.trans(3n+F, U64.up(17n, Y1), Nat.mul(Y1, XI), hG, hM)
  +hS2 = Nt.lt.le(3n+F, 2n+F, Nat.add(XI, Nat.mul(Y1, XI)), Nt.le.refl(2n+F), Nt.le.trans(3n+F, Nat.mul(Y1, XI), Nat.add(XI, Nat.mul(Y1, XI)), hG2, Nt.le.addl(XI, Nat.mul(Y1, XI))))
  Nt.lt.rw(2n+RL53.fs(cs, E), 2n+F, RL29.lw(XI, o), Equal.cong(Nat, Nat, y => 2n+y, RL53.fs(cs, E), F, e), hS2)
