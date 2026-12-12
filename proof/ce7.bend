# tar_entries, create half: the fill across a pread, a plain batch's
# start, and the end's zero blocks.
# RES: a fill suspended at CfNeed (ce5's R: the sink holds acc, the pread
# owes take(drop(d, at), n) first) resumes, once those bytes are written
# (core's SCRead -> cr_read True: wb_go of the pread's list onto the
# sink), with ce5's CFG on the sink of rev_onto(take.., acc) (AW.wb.ok);
# RESP: the same with the model's pread (M.pread == take(drop(data, at),
# n) on a descriptor open on NReg{m, data}: cr23's PRD).
# BNEW / BSTART: a plain batch starts at batch_new = snk(D, [], 0) (Pk.Zt)
# and its fill owes cb(src, d). ZEND: the end's fill (cf_zero) owes
# zeros(bx, pos) zero bytes; ZB: that count is 1024 + e (no wrap: r =
# total mod 10240 < 10240, Ldivr; 2^31 bounds kept off closed conversions).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./aw.bend as AW
import ./cr23.bend as C23
import ../../bend2-libs/ustar/proof/dig.bend as DG

# A + N <= L: N <= L - A
def ADLE(A: Nat, L: Nat, +N: Nat, h: {Nat.is_lt(Nat.add(A, N), 1n+L) == True{} : Bool}) -> {Nat.is_lt(N, 1n+Nat.sub(L, A)) == True{} : Bool}:
  match A L:
    case 0n 0n:
      h
    case 0n 1n+y:
      h
    case 1n+x 0n:
      Nt.lt0.no({Nat.is_lt(N, 1n+Nat.sub(0n, 1n+x)) == True{} : Bool}, Nat.add(x, N), h)
    case 1n+x 1n+y:
      ADLE(x, y, N, h)

# Resuming after the pread
# ------------------------

# ce4's RR, the tail erased (it is the stream position's: used once)
def RRe(xs: List<&2, U32>, +acc: List<&2, U32>, -out: List<&2, U32>) -> {Lk.rev_onto(Lk.rev_onto(xs, acc), out) == Lk.rev_onto(acc, BL.app(xs, out)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RRe(t, Con{h, acc}, out)

def RES(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(limit)), Lk.Bd(D)) == True{} : Bool},
    fuel: Nat, more: Bool, s: Tar.Cs, -fd: U32, +at: U64.U64, a: Array<U32>, +start: U32, +n: U32, +cap: U32, +pos: U32, -path: String,
    r: CE5.R(Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}, D, d, V, limit))
    -> CE5.R(Tar.cf_go(fuel, more, s, Words.Sink{Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, d, U64.to_nat(at)), U32.to_nat(n)), a, start), cap, pos}, limit), D, d, V, limit):
  match r:
    case (+acc, r1):
      match r1:
        case (+ha, r2):
          match r2:
            case (+hc, r3):
              match r3:
                case (+hS, r4):
                  match r4:
                    case (+hpos, r5):
                      match r5:
                        case (+hl, r6):
                          match r6:
                            case (+hat, r7):
                              match r7:
                                case (hs, +hV):
                                  -L = List<&2, U32>
                                  +A = U64.to_nat(at)
                                  +N = U32.to_nat(n)
                                  +Lim = U32.to_nat(limit)
                                  +bs = List.take(&2, U32, List.drop(&2, U32, d, A), N)
                                  +acc2 = Lk.rev_onto(bs, acc)
                                  +hN = C23.TDK(d, A, N, ADLE(A, Pk.lenn(d), N, hat))
                                  +eA = Equal.trans(Nat, Pk.lenn(acc2), Nat.add(Pk.lenn(bs), Pk.lenn(acc)), Nat.add(U32.to_nat(start), N), Lk.ro.len(bs, acc),
                                    CE5.ESW(N, U32.to_nat(start), Pk.lenn(bs), Pk.lenn(acc), Equal.sym(Nat, Pk.lenn(bs), N, hN), hS))
                                  +hP2 = Equal.trans(Nat, U32.to_nat(pos), Nat.add(U32.to_nat(start), N), Pk.lenn(acc2), hpos, Equal.sym(Nat, Pk.lenn(acc2), Nat.add(U32.to_nat(start), N), eA))
                                  +hLB = Nt.lt.k(16n, Lim, Lk.Bd(D), hB)
                                  +hb = Nt.le.lt(Pk.lenn(acc2), Lim, Lk.Bd(D), Nt.le.rw(Pk.lenn(acc2), U32.to_nat(pos), Lim, Equal.sym(Nat, U32.to_nat(pos), Pk.lenn(acc2), hP2), hl), hLB)
                                  +eW = AW.wb.ok(D, hd, h2, bs, acc, start, hS, hb)
                                  +hV2 = Equal.trans(L, Lk.rev_onto(acc2, CE4.cb(s, d)), Lk.rev_onto(acc, BL.app(bs, CE4.cb(s, d))), V, RRe(bs, acc, CE4.cb(s, d)), hV)
                                  %Equal.sym(Array<U32>, a, Arr.AR.toArr(Pk.packr(D, acc)), ha) : CE5.R(Tar.cf_go(fuel, more, s, Words.Sink{Tar.wb_go(bs, _, start), cap, pos}, limit), D, d, V, limit)
                                  %Equal.sym(U32, cap, U32.shln(1, D), hc) : CE5.R(Tar.cf_go(fuel, more, s, Words.Sink{Tar.wb_go(bs, Arr.AR.toArr(Pk.packr(D, acc)), start), _, pos}, limit), D, d, V, limit)
                                  %Equal.sym(Array<U32>, Tar.wb_go(bs, Arr.AR.toArr(Pk.packr(D, acc)), start), Arr.AR.toArr(Pk.packr(D, acc2)), eW) : CE5.R(Tar.cf_go(fuel, more, s, Words.Sink{_, U32.shln(1, D), pos}, limit), D, d, V, limit)
                                  CE5.CFG(D, d, V, limit, hd, h2, hB, fuel, more, s, acc2, pos, hP2, hl, hs, hV2)

# the same, the bytes being the model's pread on the member's file
def RESP(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(limit)), Lk.Bd(D)) == True{} : Bool},
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +m: Fs.Meta,
    fuel: Nat, more: Bool, s: Tar.Cs, +fd: U32, +at: U64.U64, a: Array<U32>, +start: U32, +n: U32, +cap: U32, +pos: U32, -path: String,
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, False{}, 0n} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, d} : Fs.Node},
    r: CE5.R(Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}, D, d, V, limit))
    -> CE5.R(Tar.cf_go(fuel, more, s, Words.Sink{Tar.wb_go(M.pread(M.Ps{w, fds}, U32.to_nat(fd), U64.to_nat(at), U32.to_nat(n)), a, start), cap, pos}, limit), D, d, V, limit):
  %Equal.sym(List<&2, U32>, M.pread(M.Ps{w, fds}, U32.to_nat(fd), U64.to_nat(at), U32.to_nat(n)), List.take(&2, U32, List.drop(&2, U32, d, U64.to_nat(at)), U32.to_nat(n)), C23.PRD(w, fds, U32.to_nat(fd), i, m, d, U64.to_nat(at), U32.to_nat(n), hf, hn)) : CE5.R(Tar.cf_go(fuel, more, s, Words.Sink{Tar.wb_go(_, a, start), cap, pos}, limit), D, d, V, limit)
  RES(D, d, V, limit, hd, h2, hB, fuel, more, s, fd, at, a, start, n, cap, pos, path, r)

# A plain batch's start
# ---------------------

def BNEW(+depth: U32, +cap: U32, +hc: {cap == U32.shln(1, U32.to_nat(depth)) : U32}) -> {Tar.batch_new(depth, cap) == CE4.snk(U32.to_nat(depth), [], 0) : Words.Sink}:
  +D = U32.to_nat(depth)
  %Equal.sym(U32, cap, U32.shln(1, D), hc) : {Tar.batch_new(depth, _) == CE4.snk(D, [], 0) : Words.Sink}
  Equal.cong(Array<U32>, Words.Sink, a => Words.Sink{a, U32.shln(1, D), 0}, Array.new(U32, D, 0), Arr.AR.toArr(Pk.Zt(D)), Pk.Zt.new(D))

def BSTART(+d: List<&2, U32>, +limit: U32, +depth: U32, +cap: U32, +hc: {cap == U32.shln(1, U32.to_nat(depth)) : U32},
    +hd: {Nat.is_lt(U32.to_nat(depth), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(depth), 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(limit)), Lk.Bd(U32.to_nat(depth))) == True{} : Bool},
    +V: List<&2, U32>, fuel: Nat, src: Tar.Cs, hs: CE4.srcok(src, d, limit), +hV: {CE4.cb(src, d) == V : List<&2, U32>})
    -> CE5.R(Tar.cf_go(fuel, True{}, src, Tar.batch_new(depth, cap), limit), U32.to_nat(depth), d, V, limit):
  +D = U32.to_nat(depth)
  %Equal.sym(Words.Sink, Tar.batch_new(depth, cap), CE4.snk(D, [], 0), BNEW(depth, cap, hc)) : CE5.R(Tar.cf_go(fuel, True{}, src, _, limit), D, d, V, limit)
  CE5.CFG(D, d, V, limit, hd, h2, hB, fuel, True{}, src, [], 0, {==}, {==}, hs, hV)

# The end's zero blocks
# ---------------------

def ZEND(+D: Nat, +d: List<&2, U32>, +bx: Tar.Bx,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(Tar.bx_limit(bx))), Lk.Bd(D)) == True{} : Bool},
    fuel: Nat, +acc: List<&2, U32>, +pp: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(Tar.bx_limit(bx))) == True{} : Bool})
    -> CE5.R(Tar.cf_zero(fuel, CE4.snk(D, acc, pp), bx), D, d, Lk.rev_onto(acc, BL.zeros(U32.to_nat(Tar.zeros(bx, pp)))), Tar.bx_limit(bx)):
  CE5.CFG(D, d, Lk.rev_onto(acc, BL.zeros(U32.to_nat(Tar.zeros(bx, pp)))), Tar.bx_limit(bx), hd, h2, hB, fuel, True{}, Tar.CsZero{Tar.zeros(bx, pp)}, acc, pp, hP, hl, Unit{}, {==})

# the end's zero bytes are at least two blocks: zeros(bx, pos) = 1024 +
# (blocking: 10240 - r with r = the total mod 10240, or 0), no wrap
def SUBLE(a: Nat, b: Nat) -> {Nat.is_lt(Nat.sub(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+(+x) 0n:
      Nt.le.refl(x)
    case 1n+(+x) 1n+(+y):
      Nt.lt.succ(Nat.sub(x, y), 1n+x, SUBLE(x, y))

# 1024 < 2^31 (closed only on words: cl4's PH1 form)
def H1024() -> {Nat.is_lt(U32.to_nat(1024), Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +P = Arr.AR.A.pow(31n)
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(1024), U32.to_nat(P)), U32.is_lt(1024, P), True{}, Equal.sym(Bool, U32.is_lt(1024, P), Nat.is_lt(U32.to_nat(1024), U32.to_nat(P)), Arr.AR.u32.lt(1024, P)), {==})
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(1024), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(1024), U32.to_nat(P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(1024), z), Arr.AR.P2(31n), U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h)

# 10240 <= 2^31 (closed only on words: cl4's PH1 form)
def H10240() -> {Nat.is_lt(U32.to_nat(10240), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +P = Arr.AR.A.pow(31n)
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(10240), U32.to_nat(P)), U32.is_lt(10240, P), True{}, Equal.sym(Bool, U32.is_lt(10240, P), Nat.is_lt(U32.to_nat(10240), U32.to_nat(P)), Arr.AR.u32.lt(10240, P)), {==})
  Arr.V.Lt.succ(U32.to_nat(10240), Arr.AR.P2(31n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(10240), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(10240), U32.to_nat(P)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(10240), z), Arr.AR.P2(31n), U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

# K < X, E <= X: K + E < 2X (X a variable: a closed 2^31 is never added)
def ADDLT(+K: Nat, +E: Nat, +X: Nat, h1: {Nat.is_lt(K, X) == True{} : Bool}, h2: {Nat.is_lt(E, 1n+X) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, E), Nat.double(X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(K, E), Nat.double(X)), Nat.is_lt(Nat.add(K, E), Nat.add(X, X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(K, E), z), Nat.double(X), Nat.add(X, X), Nt.dbl.add(X)), Nt.lt.add2(K, X, E, X, h1, h2))

# the same below 2^(k + 1) (k, k1 parameters: no closed 2^32 in a conversion, rl41's P2LT lesson)
def ADDUP(+K: Nat, +E: Nat, +k: Nat, -k1: Nat, ek: {k1 == 1n+k : Nat}, h1: {Nat.is_lt(K, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, h2: {Nat.is_lt(E, 1n+Arr.C4.Nat.up(k, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(K, E), Arr.C4.Nat.up(k1, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, k1, 1n+k, ek) : {Nat.is_lt(Nat.add(K, E), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}
  ADDLT(K, E, Arr.C4.Nat.up(k, 1n), h1, h2)

# 10240 - r <= 10240 (r <= 10240)
def ZTE(+r: U32, +hr: {Nat.is_lt(U32.to_nat(r), U32.to_nat(10240)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((10240 - r : U32)), 1n+U32.to_nat(10240)) == True{} : Bool}:
  Nt.le.rw(U32.to_nat((10240 - r : U32)), Nat.sub(U32.to_nat(10240), U32.to_nat(r)), U32.to_nat(10240), Arr.BP.U.sub(10240, r, Nt.le.flip(U32.to_nat(r), U32.to_nat(10240), Nt.lt.succ(U32.to_nat(r), U32.to_nat(10240), hr))), SUBLE(U32.to_nat(10240), U32.to_nat(r)))

# 1024 + (10240 - r) does not wrap (no let: its type would hold 2^31)
def ZTU(+r: U32, +hr: {Nat.is_lt(U32.to_nat(r), U32.to_nat(10240)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat(1024), U32.to_nat((10240 - r : U32))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  ADDUP(U32.to_nat(1024), U32.to_nat((10240 - r : U32)), 31n, 32n, {==}, H1024(), Nt.le.trans(U32.to_nat((10240 - r : U32)), U32.to_nat(10240), Arr.C4.Nat.up(31n, 1n), ZTE(r, hr), H10240()))

# the zeros' count is 1024 + e (e: the blocking)
def ZF(+z: U32) -> Type:
  Sigma<&1, &1, Nat, e => {U32.to_nat(z) == Nat.add(U32.to_nat(1024), e) : Nat}>

def ZBc(c: Bool, +r: U32, +hr: {Nat.is_lt(U32.to_nat(r), U32.to_nat(10240)) == True{} : Bool}) -> ZF((1024 + Tar.pick(c, (10240 - r : U32), 0) : U32)):
  match c:
    case False{}:
      +K = U32.to_nat(1024)
      +e0 = Arr.BP.U.add(1024, 0, Nt.le.lt(Nat.add(K, U32.to_nat(0)), Nat.add(K, U32.to_nat(0)), Arr.C4.Nat.up(32n, 1n), Nt.le.refl(Nat.add(K, U32.to_nat(0))), Nt.u.val((1024 + 0 : U32))))
      (U32.to_nat(0), e0)
    case True{}:
      (U32.to_nat((10240 - r : U32)), Arr.BP.U.add(1024, (10240 - r : U32), ZTU(r, hr)))

def ZB(+dict: U32, +crc: U32, +total: U32, +base: U64.U64, +bad: Bool, +cfg: Tar.Cfg, +pos: U32)
    -> ZF(Tar.zeros(Tar.Bx{dict, crc, total, base, bad, cfg}, pos)):
  +tot = U64.add_u32(U64.add_u32(base, (pos - dict : U32)), 1024)
  +r = Ustar.divr(tot, 10240)
  ZBc(String.eq(Tar.cfg_out(cfg), "/dev/stdout") && Bool.not(Tar.cfg_gz(cfg)) && Bool.not(U32.is_eq(r, 0)), r, DG.Ldivr(tot, 10240, {==}, H10240()))
