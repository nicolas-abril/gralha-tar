# bridge-real, layer 97 (bridge-real 30): the fuel of rl83 HYPSF --
# fs(csx(ms, U), 8) < lw(xinner o, o) for the member list (o = u64_max,
# U = 2^32, at most U descriptors: xfd_go(rdall ms) < U).
#   A member's cost cmx(m, U) = cr(pc h, Fk49, G53, sz) splits into
#     its head + tail (4 + (3 + pc h)) + (2 + k5(kd sz)) <= ls27 cm(m, 0)
#     <= U(15, |mmb m|) (ls27 PM), and its fs part Fk49 + (3 + G53) <=
#     U(42, nm m), nm m = 1 + |comps p| (p the entry's path): every
#     length is <= nm, U and the link's parents (short: <= Bd(14)) are
#     <= U(32, nm), fcq(U, l) = U 2|l| <= U(33, nm).
#   NMX: nm m <= x_one(rd m) (any kind), so sum nm <= xfd_go(rdall ms) < U.
#   CSUM: sum <= U(15, |tarb|) + U(42, S) <= U(15, Y) + U(10, U(32, S)) <=
#     U(16, Y) (Y = to_nat o: |tarb| <= T <= Y, U(32, S) = to_nat(U64{S, 0})
#     <= Y), then ls27 LF's tail: U(20, Y) <= Y xinner(o), 8 < xinner(o).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as SM
import ./rx0.bend as RX0
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./rl13.bend as RL13
import ./rl14.bend as RL14
import ./rl16.bend as RL16
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl46.bend as RL46
import ./rl58.bend as RL58
import ./rl70.bend as RL70
import ./rl77.bend as RL77
import ./rl90.bend as RL90
import ./rl93.bend as RL93
import ./rl95.bend as RL95
import ./rl100.bend as RL100
import ./ls27.bend as L27
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/proof/word.bend as Wd

# Small equalities
# ----------------

def K5A(n: Nat) -> {RP6.k5(n) == L27.k5(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => 5n+x, RP6.k5(q), L27.k5(q), K5A(q))

def K5B(n: Nat) -> {RL46.k5(n) == L27.k5(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => 5n+x, RL46.k5(q), L27.k5(q), K5B(q))

def len(l: List<&2, String>) -> Nat:
  List.length(&2, String, l)

def PFE(l: List<&2, String>, +p: Nat) -> {RL13.pf(l, p) == Nat.add(Nat.double(len(l)), p) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.cong(Nat, Nat, x => 2n+x, RL13.pf(t, p), Nat.add(Nat.double(len(t)), p), PFE(t, p))

def PF2E(k: Nat, +p: Nat) -> {RL13.pf2(k, p) == Nat.add(Nat.double(k), p) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => 2n+x, RL13.pf2(q, p), Nat.add(Nat.double(q), p), PF2E(q, p))

def NPLE(l: List<&2, String>, +n: Nat) -> {RL13.npl(l, n) == Nat.add(len(l), n) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{c, +t}:
      Equal.trans(Nat, RL13.npl(t, 1n+n), Nat.add(len(t), 1n+n), 1n+Nat.add(len(t), n), NPLE(t, 1n+n), Arr.C4.Nat.add_succ(len(t), n))

def FCQE(k: Nat, +l: List<&2, String>) -> {RL70.fcq(k, l) == Nat.mul(k, Nat.double(len(l))) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(Nat, RL13.pf(l, RL70.fcq(j, l)), Nat.add(Nat.double(len(l)), RL70.fcq(j, l)), Nat.add(Nat.double(len(l)), Nat.mul(j, Nat.double(len(l)))),
        PFE(l, RL70.fcq(j, l)), Equal.cong(Nat, Nat, x => Nat.add(Nat.double(len(l)), x), RL70.fcq(j, l), Nat.mul(j, Nat.double(len(l))), FCQE(j, l)))

def MUL1(a: Nat) -> {Nat.mul(a, 1n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, MUL1(p))

def MCOM(a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, Arr.V.Mul.zero.r(b))
    case 1n+(+p):
      +e1 = Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, b), Nat.mul(b, p), MCOM(p, b))
      +e2 = Equal.sym(Nat, Nat.mul(b, Nat.add(1n, p)), Nat.add(Nat.mul(b, 1n), Nat.mul(b, p)), Arr.V.Mul.add.r(b, 1n, p))
      +e3 = Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(b, p)), b, Nat.mul(b, 1n), Equal.sym(Nat, Nat.mul(b, 1n), b, MUL1(b)))
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p), e1, Equal.trans(Nat, Nat.add(b, Nat.mul(b, p)), Nat.add(Nat.mul(b, 1n), Nat.mul(b, p)), Nat.mul(b, 1n+p), e3, e2))

# |no_dots l| <= |l|, |ini l| <= |l|
def SAPL(b: Bool, +c: String, +r: List<&2, String>) -> {Nat.is_lt(len(M.sapp(Bool.pick(List<&2, String>, b, [], [c]), r)), 2n+len(r)) == True{} : Bool}:
  match b:
    case True{}:
      Nt.le.trans(len(r), len(r), 1n+len(r), Nt.le.refl(len(r)), Nt.le.addl(1n, len(r)))
    case False{}:
      Nt.le.refl(1n+len(r))

def NDL(l: List<&2, String>) -> {Nat.is_lt(len(M.no_dots(l)), 1n+len(l)) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +R : List<&2, String> = M.no_dots(t)
      Nt.le.trans(len(M.sapp(Bool.pick(List<&2, String>, M.is_dot(c), [], [c]), R)), 1n+len(R), 1n+len(t), SAPL(M.is_dot(c), c, R), NDL(t))

def INIL(l: List<&2, String>) -> {Nat.is_lt(len(Tar.ini(l)), 1n+len(l)) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match t:
        case Nil{}:
          {==}
        case Con{+h2, +t2}:
          INIL(Con{h2, t2})

def LNL(l: List<&2, String>) -> {Tar.lnat(l) == len(l) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.cong(Nat, Nat, x => 1n+x, Tar.lnat(t), len(t), LNL(t))

# Powers
# ------

def LIFT(+x: Nat, +k: Nat, +k2: Nat, +Y: Nat, +h: {Nat.is_lt(x, 1n+U64.up(k, Y)) == True{} : Bool}, +hk: {Nat.is_lt(k, 1n+k2) == True{} : Bool})
    -> {Nat.is_lt(x, 1n+U64.up(k2, Y)) == True{} : Bool}:
  Nt.le.trans(x, U64.up(k, Y), U64.up(k2, Y), h, L27.UK(k, k2, Y, hk))

# Bd(14) <= U
def BDU(+U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}) -> {Nat.is_lt(Lk.Bd(14n), 1n+U) == True{} : Bool}:
  +a = Nt.le.rw(Lk.Bd(14n), U64.up(14n, 4n), U64.up(14n, U64.up(2n, 1n)), L27.BD4G(14n), L27.UPM(14n, 4n, U64.up(2n, 1n), {==}))
  +b = Nt.le.rwb(Lk.Bd(14n), U64.up(14n, U64.up(2n, 1n)), U64.up(Nat.add(14n, 2n), 1n), L27.UPA(14n, 2n, 1n), a)
  +c = Nt.le.trans(Lk.Bd(14n), U64.up(Nat.add(14n, 2n), 1n), U64.up(32n, 1n), b, L27.UK(Nat.add(14n, 2n), 32n, 1n, {==}))
  Nt.le.rwb(Lk.Bd(14n), U64.up(32n, 1n), U, eU2, c)

# 16 <= U
def U16(+U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}) -> {Nat.is_lt(16n, 1n+U) == True{} : Bool}:
  Nt.le.rwb(16n, U64.up(32n, 1n), U, eU2, Nt.le.rw(16n, U64.up(4n, 1n), U64.up(32n, 1n), {==}, L27.UK(4n, 32n, 1n, {==})))

# fcq(U, l) <= U(1 + k, nm) for |l| <= nm, U = up(k, 1) (k kept a variable)
def FCQG(+U: Nat, +k: Nat, +eU: {U64.up(k, 1n) == U : Nat}, +l: List<&2, String>, +nm: Nat, +h: {Nat.is_lt(len(l), 1n+nm) == True{} : Bool})
    -> {Nat.is_lt(RL70.fcq(U, l), 1n+U64.up(1n+k, nm)) == True{} : Bool}:
  +D : Nat = Nat.double(len(l))
  +N2 : Nat = Nat.double(nm)
  +a = Nt.MR(U, D, N2, Nt.DM(len(l), nm, h))
  +e1 = MCOM(U, N2)
  +e2 = Equal.cong(Nat, Nat, x => Nat.mul(N2, x), U, U64.up(k, 1n), Equal.sym(Nat, U64.up(k, 1n), U, eU))
  +e3 = L27.MULUP(N2, k)
  +e4 = L27.UPA(k, 1n, nm)
  +e5 = Equal.cong(Nat, Nat, x => U64.up(x, nm), Nat.add(k, 1n), 1n+k, Nt.add.comm(k, 1n))
  +R : Nat = U64.up(1n+k, nm)
  +E = Equal.trans(Nat, Nat.mul(U, N2), Nat.mul(N2, U), R, e1,
    Equal.trans(Nat, Nat.mul(N2, U), Nat.mul(N2, U64.up(k, 1n)), R, e2,
      Equal.trans(Nat, Nat.mul(N2, U64.up(k, 1n)), U64.up(k, U64.up(1n, nm)), R, e3,
        Equal.trans(Nat, U64.up(k, U64.up(1n, nm)), U64.up(Nat.add(k, 1n), nm), R, e4, e5))))
  Nt.le.rw(RL70.fcq(U, l), Nat.mul(U, D), R, FCQE(U, l), Nt.le.rwb(Nat.mul(U, D), Nat.mul(U, N2), R, E, a))

def FCQB(+U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +l: List<&2, String>, +nm: Nat, +h: {Nat.is_lt(len(l), 1n+nm) == True{} : Bool})
    -> {Nat.is_lt(RL70.fcq(U, l), 1n+U64.up(33n, nm)) == True{} : Bool}:
  FCQG(U, 32n, eU2, l, nm, h)

# The fs part of a member's cost
# ------------------------------

def QBN(+U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +path: String, +link: String, +hl: {RX0.short(link) == True{} : Bool},
    +nm: Nat, +enm: {1n+len(M.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""))) == nm : Nat})
    -> {Nat.is_lt(Nat.add(RL100.Fk49(U, path, link), Nat.add(3n, RL90.G53(U, Tar.comps(path)))), 1n+U64.up(42n, nm)) == True{} : Bool}:
  +p2 : String = Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")
  +n : Nat = len(M.comps(p2))
  +W : Nat = U64.up(32n, nm)
  +cs : List<&2, String> = Tar.comps(path)
  +P : List<&2, String> = Tar.ini(cs)
  +Li : List<&2, String> = Tar.ini(Tar.comps(link))
  +hnm = Nt.le.rwb(n, 1n+n, nm, enm, Nt.le.addl(1n, n))
  # atoms <= W
  +hU = Nt.le.rw(U, U64.up(32n, 1n), W, Equal.sym(Nat, U64.up(32n, 1n), U, eU2), L27.UPM(32n, 1n, nm, Nt.le.rwb(1n, 1n+n, nm, enm, {==})))
  +hnW = Nt.le.trans(n, nm, W, hnm, L27.UL(32n, nm))
  +ecs = Equal.trans(List<&2, String>, cs, Tar.comps(p2), M.no_dots(M.comps(p2)), Equal.sym(List<&2, String>, Tar.comps(p2), cs, RL93.HCC(path)), RL16.COMPS_EQ(p2))
  +hcs = Nt.le.rw(len(cs), len(M.no_dots(M.comps(p2))), n, Equal.cong(List<&2, String>, Nat, x => len(x), cs, M.no_dots(M.comps(p2)), ecs), NDL(M.comps(p2)))
  +hP = Nt.le.trans(len(P), len(cs), n, INIL(cs), hcs)
  +hLi = Nt.le.trans(len(Li), Lk.Bd(14n), U, Nt.le.rw(len(Li), Tar.lnat(Li), Lk.Bd(14n), Equal.sym(Nat, Tar.lnat(Li), len(Li), LNL(Li)), L27.PSH(link, hl)), BDU(U, eU2))
  +hLW = Nt.le.trans(len(Li), U, W, hLi, hU)
  +h16 = Nt.le.trans(16n, U, W, U16(U, eU2), hU)
  # doubles <= U(33, nm)
  +dU = Nt.DM(U, W, hU)
  +dP = Nt.DM(len(P), W, Nt.le.trans(len(P), n, W, hP, hnW))
  +dcs = Nt.DM(len(cs), W, Nt.le.trans(len(cs), n, W, hcs, hnW))
  +dL = Nt.DM(len(Li), W, hLW)
  +c33 = LIFT(16n, 32n, 33n, nm, h16, {==})
  +c4 = Nt.le.trans((4n + 0n : Nat), 16n, U64.up(33n, nm), {==}, c33)
  +c2 = Nt.le.trans(2n, 16n, U64.up(33n, nm), {==}, c33)
  +c3 = Nt.le.trans(3n, 16n, U64.up(33n, nm), {==}, c33)
  # Fk49
  +T1 : Nat = RL14.pt(RL14.tpush(Li, [], 0n), (4n + 0n : Nat))
  +eT1 = Equal.trans(Nat, T1, RL13.pf(Li, (4n + 0n : Nat)), Nat.add(Nat.double(len(Li)), (4n + 0n : Nat)), RL100.PTPF(Li, [], 0n, (4n + 0n : Nat)), PFE(Li, (4n + 0n : Nat)))
  +t1 = Nt.le.rw(T1, Nat.add(Nat.double(len(Li)), (4n + 0n : Nat)), U64.up(34n, nm), eT1, L27.ADDU(Nat.double(len(Li)), (4n + 0n : Nat), 33n, nm, dL, c4))
  +T2 : Nat = (2n + T1 : Nat)
  +t2 = L27.ADDU(2n, T1, 34n, nm, LIFT(2n, 33n, 34n, nm, c2, {==}), t1)
  +T3 : Nat = RL13.pf(Li, T2)
  +t3 = Nt.le.rw(T3, Nat.add(Nat.double(len(Li)), T2), U64.up(36n, nm), PFE(Li, T2), L27.ADDU(Nat.double(len(Li)), T2, 35n, nm, LIFT(Nat.double(len(Li)), 33n, 35n, nm, dL, {==}), t2))
  +L49 : Nat = RL100.L49(link)
  +t4 = L27.ADDU(2n, T3, 36n, nm, LIFT(2n, 33n, 36n, nm, c2, {==}), t3)
  +T5 = RL13.pf(P, L49)
  +t5 = Nt.le.rw(T5, Nat.add(Nat.double(len(P)), L49), U64.up(38n, nm), PFE(P, L49), L27.ADDU(Nat.double(len(P)), L49, 37n, nm, LIFT(Nat.double(len(P)), 33n, 37n, nm, dP, {==}), t4))
  +T6 = RL13.pf2(U, T5)
  +t6 = Nt.le.rw(T6, Nat.add(Nat.double(U), T5), U64.up(39n, nm), PF2E(U, T5), L27.ADDU(Nat.double(U), T5, 38n, nm, LIFT(Nat.double(U), 33n, 38n, nm, dU, {==}), t5))
  +t7 = L27.ADDU(2n, T6, 39n, nm, LIFT(2n, 33n, 39n, nm, c2, {==}), t6)
  +FK : Nat = RL100.Fk49(U, path, link)
  +t8 = L27.ADDU(2n, Nat.add(2n, T6), 40n, nm, LIFT(2n, 33n, 40n, nm, c2, {==}), t7)
  # G53
  +FP : Nat = RL70.fcq(U, P)
  +FC : Nat = RL70.fcq(U, cs)
  +fP = FCQB(U, eU2, P, nm, Nt.le.trans(len(P), n, nm, hP, hnm))
  +fC = FCQB(U, eU2, cs, nm, Nt.le.trans(len(cs), n, nm, hcs, hnm))
  +s1 = L27.ADDU(FP, FC, 33n, nm, fP, fC)
  +S2 : Nat = Nat.add((4n + 0n : Nat), Nat.add(FP, FC))
  +s2 = L27.ADDU((4n + 0n : Nat), Nat.add(FP, FC), 34n, nm, LIFT((4n + 0n : Nat), 33n, 34n, nm, c4, {==}), s1)
  +S3 : Nat = RL13.pf(cs, S2)
  +s3 = Nt.le.rw(S3, Nat.add(Nat.double(len(cs)), S2), U64.up(36n, nm), PFE(cs, S2), L27.ADDU(Nat.double(len(cs)), S2, 35n, nm, LIFT(Nat.double(len(cs)), 33n, 35n, nm, dcs, {==}), s2))
  +NP : Nat = RL13.npl(P, U)
  +hNP = Nt.le.rw(NP, Nat.add(len(P), U), U64.up(33n, nm), NPLE(P, U), L27.ADDU(len(P), U, 32n, nm, Nt.le.trans(len(P), n, W, hP, hnW), hU))
  +s4 = Nt.le.rw(RL90.G53(U, cs), Nat.add(Nat.double(NP), S3), U64.up(37n, nm), PF2E(NP, S3),
    L27.ADDU(Nat.double(NP), S3, 36n, nm, LIFT(Nat.double(NP), 34n, 36n, nm, Nt.DM(NP, U64.up(33n, nm), hNP), {==}), s3))
  +s5 = L27.ADDU(3n, RL90.G53(U, cs), 37n, nm, LIFT(3n, 33n, 37n, nm, c3, {==}), s4)
  +q = L27.ADDU(FK, Nat.add(3n, RL90.G53(U, cs)), 41n, nm, t8, LIFT(Nat.add(3n, RL90.G53(U, cs)), 38n, 41n, nm, s5, {==}))
  q
def QB(+U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +path: String, +link: String, +hl: {RX0.short(link) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RL100.Fk49(U, path, link), Nat.add(3n, RL90.G53(U, Tar.comps(path)))),
          1n+U64.up(42n, 1n+len(M.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""))))) == True{} : Bool}:
  QBN(U, eU2, path, link, hl, 1n+len(M.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""))), {==})


# A member's cost
# ---------------

def nmx(m: CE1.Mm) -> Nat:
  match m:
    case CE1.Mm{h, d}:
      match h:
        case Hd.Mh{+path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}:
          1n+len(M.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")))

def snm(ms: List<&2, CE1.Mm>) -> Nat:
  match ms:
    case Nil{}:
      0n
    case Con{m, t}:
      Nat.add(nmx(m), snm(t))

# the head and the tail: at most ls27's cost at B = 0
def HT(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>)
    -> {Nat.is_lt(Nat.add(4n+(3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), (2n + RL46.k5(RL58.kd(sz)) : Nat)),
          1n+L27.cm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, 0n)) == True{} : Bool}:
  +H : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
  +KK : Nat = RP7.kk(H)
  +KD : Nat = RL58.kd(sz)
  +A : Nat = 4n+(3n+RP7.pc(H))
  +A2 : Nat = 4n+(3n+(6n+L27.k5(KK)))
  +C : Nat = (2n + RL46.k5(KD) : Nat)
  +C2 : Nat = (2n + L27.k5(KD) : Nat)
  +G : Nat = L27.gbu(0n)
  +ea = Equal.cong(Nat, Nat, x => 4n+(3n+(6n+x)), RP6.k5(KK), L27.k5(KK), K5A(KK))
  +ec = Equal.cong(Nat, Nat, x => 2n+x, RL46.k5(KD), L27.k5(KD), K5B(KD))
  +e = Equal.trans(Nat, Nat.add(A, C), Nat.add(A2, C), Nat.add(A2, C2), Equal.cong(Nat, Nat, x => Nat.add(x, C), A, A2, ea), Equal.cong(Nat, Nat, x => Nat.add(A2, x), C, C2, ec))
  Nt.le.rw(Nat.add(A, C), Nat.add(A2, C2), Nat.add(A2, Nat.add(G, C2)), e, Nt.add.le.r(A2, C2, Nat.add(G, C2), Nt.le.addl(G, C2)))

def SHL(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool}) -> {RX0.short(link) == True{} : Bool}:
  +H : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
  +R : Bool = Bool.and(Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)), Bool.and(CE21.kok(k, sz), Bool.and(Bool.not(Tar.lnil(Tar.comps(path))), Bool.and(Bool.not(Tar.has_dd(Tar.comps(path))), Bool.and(M.str_ok(path), BL.bytes_ok(d))))))
  +mk = Arr.BP.and.l(RX0.mok(H), R, h)
  +a : Bool = Bool.and(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000)))
  +c : Bool = Bool.and(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)))
  +A : Bool = Bool.and(a, c)
  Arr.BP.and.r(RX0.short(path), RX0.short(link), Arr.BP.and.l(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)),
    Arr.BP.and.r(a, c, Arr.BP.and.l(A, U32.is_eq(U32.and(mode, 4095), mode), mk))))

# (a + q) + c == (a + c) + q
def SW3(+a: Nat, +q: Nat, +c: Nat) -> {Nat.add(Nat.add(a, q), c) == Nat.add(Nat.add(a, c), q) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, q), c), Nat.add(a, Nat.add(q, c)), Nat.add(Nat.add(a, c), q), L27.ASSOC(a, q, c),
    Equal.trans(Nat, Nat.add(a, Nat.add(q, c)), Nat.add(a, Nat.add(c, q)), Nat.add(Nat.add(a, c), q), Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(q, c), Nat.add(c, q), Nt.add.comm(q, c)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), q), Nat.add(a, Nat.add(c, q)), L27.ASSOC(a, c, q))))

# (a + b) + (c + d) == (a + c) + (b + d)
def SW4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), L27.ASSOC(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)),
      Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), RL53.SW(b, c, d)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), L27.ASSOC(a, c, Nat.add(b, d)))))

def T1(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>, +hm: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(4n+(3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), (2n + RL46.k5(RL58.kd(sz)) : Nat)), 1n+U64.up(15n, Pk.lenn(CE2.mmb(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d})))) == True{} : Bool}:
  Nt.le.trans(Nat.add(4n+(3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), (2n + RL46.k5(RL58.kd(sz)) : Nat)), L27.cm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, 0n), U64.up(15n, Pk.lenn(CE2.mmb(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}))), HT(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d),
    L27.PM(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, 0n, hm, L27.Z0(U64.up(Nat.add(7n, 7n), 4n))))

def T2(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>, +U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +hm: {CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(RL100.Fk49(U, path, link), Nat.add(3n, RL90.G53(U, Tar.comps(path)))), 1n+U64.up(42n, nmx(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}))) == True{} : Bool}:
  QBN(U, eU2, path, link, SHL(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hm), nmx(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), {==})

def MB.c(+x: Nat, +a: Nat, +c: Nat, +q: Nat, +X: Nat, +N: Nat, +e: {x == Nat.add(Nat.add(a, q), c) : Nat},
    +h1: {Nat.is_lt(Nat.add(a, c), 1n+X) == True{} : Bool}, +h2: {Nat.is_lt(q, 1n+N) == True{} : Bool}) -> {Nat.is_lt(x, 1n+Nat.add(X, N)) == True{} : Bool}:
  Nt.le.rw(x, Nat.add(Nat.add(a, c), q), Nat.add(X, N), Equal.trans(Nat, x, Nat.add(Nat.add(a, q), c), Nat.add(Nat.add(a, c), q), e, SW3(a, q, c)), Nt.add.le(Nat.add(a, c), q, X, N, h1, h2))

def MB(m: CE1.Mm, +U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +hm: {CE21.mokm(m) == True{} : Bool})
    -> {Nat.is_lt(RL95.cmx(m, U), 1n+Nat.add(U64.up(15n, Pk.lenn(CE2.mmb(m))), U64.up(42n, nmx(m)))) == True{} : Bool}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          MB.c(RL95.cmx(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, U),
            4n+(3n+RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), (2n + RL46.k5(RL58.kd(sz)) : Nat),
            Nat.add(RL100.Fk49(U, path, link), Nat.add(3n, RL90.G53(U, Tar.comps(path)))),
            U64.up(15n, Pk.lenn(CE2.mmb(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}))),
            U64.up(42n, nmx(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d})), {==},
            T1(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hm),
            T2(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, U, eU2, hm))

# nm m <= x_one(rd m), for any kind
def XOG(+p: String, +k: Fs.EKind, +u: String, +g: String) -> {Nat.is_lt(1n+len(M.comps(p)), 1n+SM.x_one(Fs.Xe{Fs.Ent{p, k}, u, g})) == True{} : Bool}:
  +n : Nat = len(M.comps(p))
  Nt.le.trans(1n+n, Nat.add(1n+n, SM.x_lk(k)), Nat.add(Nat.add(1n+n, SM.x_lk(k)), SM.x_dir(k, n)), Nt.le.addr(1n+n, SM.x_lk(k)), Nt.le.addr(Nat.add(1n+n, SM.x_lk(k)), SM.x_dir(k, n)))

def xp(x: Fs.Xe) -> String:
  match x:
    case Fs.Xe{e, u, g}:
      match e:
        case Fs.Ent{+p, k}:
          p

def XDO(x: Fs.Xe, +bs: List<&2, U32>) -> {Nat.is_lt(1n+len(M.comps(xp(x))), 1n+SM.x_one(Tar.xe_data(x, bs))) == True{} : Bool}:
  match x:
    case Fs.Xe{e, +u, +g}:
      match e:
        case Fs.Ent{+p, k}:
          match k:
            case Fs.EReg{+mt, +dd}:
              XOG(p, Fs.EReg{mt, List.append(&2, U32, dd, bs)}, u, g)
            case Fs.EDir{+mt}:
              XOG(p, Fs.EDir{mt}, u, g)
            case Fs.ESym{+mt, +tg}:
              XOG(p, Fs.ESym{mt, tg}, u, g)
            case Fs.EFifo{+mt}:
              XOG(p, Fs.EFifo{mt}, u, g)
            case Fs.EDev{+mt, +b, +x1, +y1}:
              XOG(p, Fs.EDev{mt, b, x1, y1}, u, g)
            case Fs.ELink{+tg}:
              XOG(p, Fs.ELink{tg}, u, g)

def NMX(m: CE1.Mm) -> {Nat.is_lt(nmx(m), 1n+SM.x_one(CE1.rd(m))) == True{} : Bool}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          XDO(Tar.xe_of(RX0.rdm(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, path, sz, k)), d)

def SNX(ms: List<&2, CE1.Mm>) -> {Nat.is_lt(snm(ms), 1n+SM.xfd_go(CE2.rdall(ms))) == True{} : Bool}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      Nt.add.le(nmx(m), snm(t), SM.x_one(CE1.rd(m)), SM.xfd_go(CE2.rdall(t)), NMX(m), SNX(t))

# The sum
# -------

def FSX(ms: List<&2, CE1.Mm>, +U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat}, +E: Nat, +hms: {CE21.msok(ms) == True{} : Bool})
    -> {Nat.is_lt(RL53.fs(RL95.csx(ms, U), E), 1n+Nat.add(Nat.add(U64.up(15n, Pk.lenn(CE2.tarb(ms))), U64.up(42n, snm(ms))), E)) == True{} : Bool}:
  match ms:
    case Nil{}:
      Nt.le.addl(Nat.add(U64.up(15n, Pk.lenn(CE2.tarb([]))), U64.up(42n, snm([]))), E)
    case Con{+m, +t}:
      +a : Nat = U64.up(15n, Pk.lenn(CE2.mmb(m)))
      +b : Nat = U64.up(42n, nmx(m))
      +c : Nat = U64.up(15n, Pk.lenn(CE2.tarb(t)))
      +dd : Nat = U64.up(42n, snm(t))
      +s1 = Nt.add.le(RL95.cmx(m, U), RL53.fs(RL95.csx(t, U), E), Nat.add(a, b), Nat.add(Nat.add(c, dd), E),
        MB(m, U, eU2, Arr.BP.and.l(CE21.mokm(m), CE21.msok(t), hms)), FSX(t, U, eU2, E, Arr.BP.and.r(CE21.mokm(m), CE21.msok(t), hms)))
      +L1 : Nat = U64.up(15n, Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))))
      +N1 : Nat = U64.up(42n, Nat.add(nmx(m), snm(t)))
      +e1 = Equal.trans(Nat, L1, U64.up(15n, Nat.add(Pk.lenn(CE2.mmb(m)), Pk.lenn(CE2.tarb(t)))), Nat.add(a, c),
        Equal.cong(Nat, Nat, x => U64.up(15n, x), Pk.lenn(BL.app(CE2.mmb(m), CE2.tarb(t))), Nat.add(Pk.lenn(CE2.mmb(m)), Pk.lenn(CE2.tarb(t))), L27.LAPP(CE2.mmb(m), CE2.tarb(t))),
        L27.UPADD(15n, Pk.lenn(CE2.mmb(m)), Pk.lenn(CE2.tarb(t))))
      +e2 = L27.UPADD(42n, nmx(m), snm(t))
      +f1 = Equal.trans(Nat, Nat.add(L1, N1), Nat.add(Nat.add(a, c), N1), Nat.add(Nat.add(a, c), Nat.add(b, dd)),
        Equal.cong(Nat, Nat, x => Nat.add(x, N1), L1, Nat.add(a, c), e1), Equal.cong(Nat, Nat, x => Nat.add(Nat.add(a, c), x), N1, Nat.add(b, dd), e2))
      +f2 = Equal.trans(Nat, Nat.add(L1, N1), Nat.add(Nat.add(a, c), Nat.add(b, dd)), Nat.add(Nat.add(a, b), Nat.add(c, dd)), f1, SW4(a, c, b, dd))
      +eR = Equal.trans(Nat, Nat.add(Nat.add(L1, N1), E), Nat.add(Nat.add(Nat.add(a, b), Nat.add(c, dd)), E), Nat.add(Nat.add(a, b), Nat.add(Nat.add(c, dd), E)),
        Equal.cong(Nat, Nat, x => Nat.add(x, E), Nat.add(L1, N1), Nat.add(Nat.add(a, b), Nat.add(c, dd)), f2), L27.ASSOC(Nat.add(a, b), Nat.add(c, dd), E))
      Nt.le.rwb(Nat.add(RL95.cmx(m, U), RL53.fs(RL95.csx(t, U), E)), Nat.add(Nat.add(a, b), Nat.add(Nat.add(c, dd), E)), Nat.add(Nat.add(L1, N1), E),
        Equal.sym(Nat, Nat.add(Nat.add(L1, N1), E), Nat.add(Nat.add(a, b), Nat.add(Nat.add(c, dd), E)), eR), s1)

# the members' fuel and the end's 8 fit the first look's budget
def CSUM(+ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +U: Nat, +eU2: {U64.up(32n, 1n) == U : Nat},
    +hx: {Nat.is_lt(SM.xfd_go(CE2.rdall(ms)), U) == True{} : Bool})
    -> {Nat.is_lt(RL53.fs(RL95.csx(ms, U), 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}:
  +L : Nat = Pk.lenn(CE2.tarb(ms))
  +S : Nat = snm(ms)
  +Y : Nat = U64.to_nat(o)
  +XI : Nat = Tar.xinner(o)
  +A : Nat = Nat.add(U64.up(15n, L), U64.up(42n, S))
  +f1 = FSX(ms, U, eU2, 8n, hms)
  +hLP = Nt.le.rwb(L, Nat.add(L, Pk.lenn(BL.zeros(z))), Pk.lenn(CE2.plain(ms, z)), Equal.sym(Nat, Pk.lenn(CE2.plain(ms, z)), Nat.add(L, Pk.lenn(BL.zeros(z))), L27.LAPP(CE2.tarb(ms), BL.zeros(z))),
    Nt.le.addr(L, Pk.lenn(BL.zeros(z))))
  +hLY = Nt.le.trans(L, U64.to_nat(T), Y, Nt.le.trans(L, Pk.lenn(CE2.plain(ms, z)), U64.to_nat(T), hLP, hT), L27.TLE(T, o, ho))
  +hS = Nt.le.lt(S, SM.xfd_go(CE2.rdall(ms)), U, SNX(ms), hx)
  +T2 : U64.U64 = U64.U64{U32.from_nat(S), 0}
  +eT = Equal.trans(Nat, Nat.add(U64.up(32n, U32.to_nat(U32.from_nat(S))), 0n), Nat.add(U64.up(32n, S), 0n), U64.up(32n, S),
    Equal.cong(Nat, Nat, x => Nat.add(U64.up(32n, x), 0n), U32.to_nat(U32.from_nat(S)), S, Wd.TNFN(S, U, eU2, hS)), L27.ADDZ(U64.up(32n, S)))
  +h32 = Nt.le.rw(U64.up(32n, S), U64.to_nat(T2), Y, Equal.sym(Nat, U64.to_nat(T2), U64.up(32n, S), eT), L27.TLE(T2, o, ho))
  +h42 = Nt.le.rw(U64.up(42n, S), U64.up(10n, U64.up(32n, S)), U64.up(10n, Y), Equal.sym(Nat, U64.up(10n, U64.up(32n, S)), U64.up(Nat.add(10n, 32n), S), L27.UPA(10n, 32n, S)),
    L27.UPM(10n, U64.up(32n, S), Y, h32))
  +hA = L27.ADDU(U64.up(15n, L), U64.up(42n, S), 15n, Y, L27.UPM(15n, L, Y, hLY), LIFT(U64.up(42n, S), 10n, 15n, Y, h42, {==}))
  +h20 = LIFT(A, 16n, 20n, Y, hA, {==})
  +hM = Nt.le.trans(A, U64.up(20n, Y), Nat.mul(Y, XI), h20,
    Nt.le.rw(U64.up(20n, Y), Nat.mul(Y, U64.up(20n, 1n)), Nat.mul(Y, XI), Equal.sym(Nat, Nat.mul(Y, U64.up(20n, 1n)), U64.up(20n, Y), L27.MULUP(Y, 20n)),
      Nt.MR(Y, U64.up(20n, 1n), XI, RL29.XGE(o, 20n, {==}))))
  +h8 = Nt.lt.le(U64.up(20n, 1n), 8n, XI, L27.E8(), RL29.XGE(o, 20n, {==}))
  +f4 = Nt.lt.add2(8n, XI, A, Nat.mul(Y, XI), h8, hM)
  Nt.le.lt(RL53.fs(RL95.csx(ms, U), 8n), Nat.add(A, 8n), RL29.lw(XI, o), f1,
    Nt.lt.sub(Nat.add(A, 8n), Nat.add(8n, A), RL29.lw(XI, o), Nt.add.comm(A, 8n), f4))
