# bridge-xgx 3, layer 50: the fuel of tar x over the gzip'd standard input
# (xg19 GHYPS's last component) at rl95's uniform costs.
#   FUELX(ms, B, hms, T, hT, T2, hT2, U, eU2, hx, A, eA, o, ho)
#     : 2 + fs(RL95.csx(ms, U), A + 8) < lw(xinner o, o)
#   rl97 CSUM's sum (FSX: fs(csx, E) <= U(15, |tarb|) + U(42, snm) + E,
#   U(15, L) + U(42, S) <= U(16, Y), Y = to_nat o) plus xg34 FUELZ's
#   bound of the gzip potential A + 8 <= U(5, Y) (|B|, |plain| <= Y,
#   1 <= Y from the 1024 zeros); 3 + fs <= U(18, Y) <= U(20, Y) <= Y xinner(o).
#   HX: xfd_go(rdall ms) < U from xsmall_b (rl153 HX's text);
#   HZB / LLN / HI: |B| < 2^64 (xg35's text).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl59.bend as RL59
import ./rl95.bend as RL95
import ./rl97.bend as RL97
import ./ls27.bend as L27
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/u64/proof/word.bend as Wd

# |B| < 2^64 from |B| < 1 + T (xg35's text)
def HZB(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(B), U64.up(64n, 1n)) == True{} : Bool}:
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

def LLN(xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, tl}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, tl), Pk.lenn(tl), LLN(tl))

def HI(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(List.length(&2, U32, B), U64.up(64n, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, B), Pk.lenn(B), LLN(B)) : {Nat.is_lt(_, U64.up(64n, 1n)) == True{} : Bool}
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

# xfd_go(rdall ms) < U from xsmall_b (rl153 HX's text)
def HX(+w: Fs.World, +roots: List<&2, String>, +sm: {SM.xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +ms: List<&2, CE1.Mm>, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat})
    -> {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool}:
  +a = RL59.XFDG(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)
  +b = Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)), True{},
    Equal.trans(Bool, Nat.is_lt(SM.xfd(CE2.rdall(ms)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U), Nat.is_lt(SM.xfd(M.entries(w, roots)), U64.up(32n, 1n)),
      Equal.cong(List<&2, Fs.Xe>, Bool, x => Nat.is_lt(SM.xfd(x), U), CE2.rdall(ms), M.entries(w, roots), er),
      Equal.cong(Nat, Bool, x => Nat.is_lt(SM.xfd(M.entries(w, roots)), x), U, U64.up(32n, 1n), Equal.sym(Nat, U64.up(32n, 1n), U, eU))), a)
  Nt.lt.k(1n, SM.xfd_go(CE2.rdall(ms)), U, b)

# the member sum: U(15, |tarb|) + U(42, snm) <= U(16, Y) (rl97 CSUM's steps)
def SUMB(+ms: List<&2, CE1.Mm>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat},
    +hx: {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U64.up(15n, Pk.lenn(CE2.tarb(ms))), U64.up(42n, RL97.snm(ms))), 1n+U64.up(16n, U64.to_nat(o))) == True{} : Bool}:
  +L : Nat = Pk.lenn(CE2.tarb(ms))
  +S : Nat = RL97.snm(ms)
  +Y : Nat = U64.to_nat(o)
  +hLP = Nt.le.rwb(L, Nat.add(L, Pk.lenn(BL.zeros(1024n))), Pk.lenn(CE2.plain(ms, 1024n)), Equal.sym(Nat, Pk.lenn(CE2.plain(ms, 1024n)), Nat.add(L, Pk.lenn(BL.zeros(1024n))), L27.LAPP(CE2.tarb(ms), BL.zeros(1024n))),
    Nt.le.addr(L, Pk.lenn(BL.zeros(1024n))))
  +hLY = Nt.le.trans(L, U64.to_nat(T), Y, Nt.le.trans(L, Pk.lenn(CE2.plain(ms, 1024n)), U64.to_nat(T), hLP, hT), L27.TLE(T, o, ho))
  +hS = Nt.le.lt(S, SM.xfd_go(CE2.rdall(ms)), U, RL97.SNX(ms), hx)
  +T2 : U64.U64 = U64.U64{U32.from_nat(S), 0}
  +eT = Equal.trans(Nat, Nat.add(U64.up(32n, U32.to_nat(U32.from_nat(S))), 0n), Nat.add(U64.up(32n, S), 0n), U64.up(32n, S),
    Equal.cong(Nat, Nat, x => Nat.add(U64.up(32n, x), 0n), U32.to_nat(U32.from_nat(S)), S, Wd.TNFN(S, U, eU2, hS)), L27.ADDZ(U64.up(32n, S)))
  +h32 = Nt.le.rw(U64.up(32n, S), U64.to_nat(T2), Y, Equal.sym(Nat, U64.to_nat(T2), U64.up(32n, S), eT), L27.TLE(T2, o, ho))
  +h42 = Nt.le.rw(U64.up(42n, S), U64.up(10n, U64.up(32n, S)), U64.up(10n, Y), Equal.sym(Nat, U64.up(10n, U64.up(32n, S)), U64.up(Nat.add(10n, 32n), S), L27.UPA(10n, 32n, S)),
    L27.UPM(10n, U64.up(32n, S), Y, h32))
  L27.ADDU(U64.up(15n, L), U64.up(42n, S), 15n, Y, L27.UPM(15n, L, Y, hLY), RL97.LIFT(U64.up(42n, S), 10n, 15n, Y, h42, {==}))

# the gzip potential: A + 8 <= U(5, Y), and 1 <= Y (xg34 FUELZ's steps)
def AEB(+ms: List<&2, CE1.Mm>, +B: List<&2, U32>,
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool},
    +A: Nat, +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> {Nat.is_lt(Nat.add(A, 8n), 1n+U64.up(5n, U64.to_nat(o))) == True{} : Bool}:
  +Y1 : Nat = U64.to_nat(o)
  +Lb : Nat = Pk.lenn(B)
  +Lp : Nat = Pk.lenn(CE2.plain(ms, 1024n))
  +L : Nat = Pk.lenn(CE2.tarb(ms))
  +hbY = Nt.le.trans(Lb, U64.to_nat(T2), Y1, hT2, L27.TLE(T2, o, ho))
  +hpY = Nt.le.trans(Lp, U64.to_nat(T), Y1, hT, L27.TLE(T, o, ho))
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
  L27.ADDU(A, 8n, 4n, Y1, hA, h8)

# 3 <= U(17, Y) (8 <= A + 8)
def T3(+A: Nat, +Y: Nat, +hE: {Nat.is_lt(Nat.add(A, 8n), 1n+U64.up(5n, Y)) == True{} : Bool}) -> {Nat.is_lt(3n, 1n+U64.up(17n, Y)) == True{} : Bool}:
  +h8 : {Nat.is_lt(8n, 1n+Nat.add(A, 8n)) == True{} : Bool} = Nt.le.addl(A, 8n)
  Nt.le.trans(3n, 8n, U64.up(17n, Y), {==}, L27.LIFTN(8n, 12n, 5n, Y, Nt.le.trans(8n, Nat.add(A, 8n), U64.up(5n, Y), h8, hE)))

# Exported: xg19 GHYPS's fuel component at cs = RL95.csx(ms, U)
def FUELX(+ms: List<&2, CE1.Mm>, +B: List<&2, U32>, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool},
    +T2: U64.U64, +hT2: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T2)) == True{} : Bool},
    +U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +hx: {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool},
    +A: Nat, +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n), Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(B), Pk.lenn(CE2.plain(ms, 1024n))), 2n)) : Nat},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> {Nat.is_lt(2n+RL53.fs(RL95.csx(ms, U), Nat.add(A, 8n)), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}:
  +Y : Nat = U64.to_nat(o)
  +XI : Nat = Tar.xinner(o)
  +E : Nat = Nat.add(A, 8n)
  +Sm : Nat = Nat.add(U64.up(15n, Pk.lenn(CE2.tarb(ms))), U64.up(42n, RL97.snm(ms)))
  +F : Nat = RL53.fs(RL95.csx(ms, U), E)
  +f1 = RL97.FSX(ms, U, eU2, E, hms)
  +hE = AEB(ms, B, T, hT, T2, hT2, A, eA, o, ho)
  +hSE = L27.ADDU(Sm, E, 16n, Y, SUMB(ms, T, hT, o, ho, U, eU2, hx), L27.LIFTN(E, 11n, 5n, Y, hE))
  +hF = Nt.le.trans(F, Nat.add(Sm, E), U64.up(17n, Y), f1, hSE)
  +hG = L27.ADDU(3n, F, 17n, Y, T3(A, Y, hE), hF)
  +hM = Nt.le.trans(U64.up(18n, Y), U64.up(20n, Y), Nat.mul(Y, XI), L27.UK(18n, 20n, Y, {==}),
    Nt.le.rw(U64.up(20n, Y), Nat.mul(Y, U64.up(20n, 1n)), Nat.mul(Y, XI), Equal.sym(Nat, Nat.mul(Y, U64.up(20n, 1n)), U64.up(20n, Y), L27.MULUP(Y, 20n)),
      Nt.MR(Y, U64.up(20n, 1n), XI, RL29.XGE(o, 20n, {==}))))
  +hG2 = Nt.le.trans(3n+F, U64.up(18n, Y), Nat.mul(Y, XI), hG, hM)
  +hS2 = Nt.lt.le(3n+F, 2n+F, Nat.add(XI, Nat.mul(Y, XI)), Nt.le.refl(2n+F), Nt.le.trans(3n+F, Nat.mul(Y, XI), Nat.add(XI, Nat.mul(Y, XI)), hG2, Nt.le.addl(XI, Nat.mul(Y, XI))))
  Nt.lt.rw(2n+F, 2n+F, RL29.lw(XI, o), {==}, hS2)
