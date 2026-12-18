# tar x of a gzip'd archive FILE (bridge-xfile 5), part 1: the start has
# gzip-frame's invariant. The libs law source_complete_any speaks of the
# stdin schedule (sched.bend's Reach: the size unknown until a read comes
# back short); a file's reader is told the size up front (core x_gz's
# gz_start(a, k, size, 1048576)), so its states are not Reach states. But
# the libs' invariant J (gq2, gq1's JS) only asks the size to be at least
# |z| (hsz) and eof to come at z's end (hE), and its steps (gq7's JW2, JY2,
# JF2) are stated for any state. So the file's run carries J from this
# start, and each step reuses the libs' step lemmas (xf17).
#   fst(z, k, sz, cin, d, lim): the reader after a first fill of k bytes
#     of a file of sz bytes (core's gz_start's state: ga(fst) is gz_start).
#   JSTS: gq2's JST for any first read and size: given the read's facts
#     (k <= |z|, eof only at z's end, size >= |z|, 16 + k <= cin, eof or
#     k > 1056), the state has JS.
#   FJ0: the file's start (sz = |z|) has J (eof's fact from sz = |z|).
#   GZS: core's gz_start over z's first k bytes is ga(fst(..)).
import Base
import ../core.bend as Tar
import ./gzr1.bend as GZR1
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/drive.bend as Dr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/gzip-frame/proof/gs4.bend as R4
import ../../bend2-libs/gzip-frame/proof/gd1.bend as Gq
import ../../bend2-libs/gzip-frame/proof/gds.bend as Gs
import ../../bend2-libs/gzip-frame/proof/gq1.bend as Gq1
import ../../bend2-libs/gzip-frame/proof/gq2.bend as Gq2
import ../../bend2-libs/gzip-frame/proof/gp1.bend as Gp
import ../../bend2-libs/deflate/proof/spec.bend as S
import ../../bend2-libs/deflate/proof/wtop.bend as Wt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# the reader after the first fill of k bytes of a file of sz bytes
def fst(+z: List<&2, U32>, +k: U32, +sz: U64.U64, +cin: U32, d: Nat, +lim: U32) -> Sc.Sv:
  Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, U64.eq(U64.from_u32(k), sz), 18n), lim), Rr.Gi{U64.zero(), sz, cin}}

# Exported: JST for any first read of k = N bytes, eof flag eof0, size
def JSTS(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +lim: U32, +k: U32, +eof0: Bool, +size: U64.U64, +cin: U32, +d: Nat,
    +h28: {Nat.is_lt(d, 28n) == True{} : Bool},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hE: {Bool.or(Bool.not(eof0), Nat.is_eq(U32.to_nat(k), Pk.lenn(z))) == True{} : Bool},
    +hsz: {Nat.is_lt(U64.to_nat(size), Pk.lenn(z)) == False{} : Bool},
    +hN: {Nat.is_lt(Nat.add(16n, U32.to_nat(k)), 1n+Lk.Bd(d)) == True{} : Bool},
    +hB: {Bool.or(eof0, Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> Gq1.JS(K, Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, eof0, 18n), lim), Rr.Gi{U64.zero(), size, cin}}, z, out, d, cin, lim, S.p2(15n), U64.zero(), 0n):
  +N = U32.to_nat(k)
  +hd29 = Nt.lt.succ(d, 28n, h28)
  +hd = Wt.LT29(d, hd29)
  +h2 = Wt.LT29b(d, hd29)
  +hNB = Nt.lelt(N, Nat.add(15n, N), Lk.Bd(d), Nt.le.addl(15n, N), hN)
  +hr = Gq2.HQM(z, d, hd, h2, k, hNB, eof0, lim)
  (Nat.add(N, 8n), (Gq.XB{0, [], 0, 0, 0, 0, 0, Gq.KF{}, eof0}, (Nat.add(3n, Nat.sub(N, 0n)), (0n, (N, (k, (eof0, (U64.zero(), (size, ([], (hr, ({==}, (({==}, ({==}, (0n, (0, ([], (0, ([], (z, (out, ({==}, ({==}, ({==}, (Nt.lt0(N), (({==}, ({==}, {==})), ({==}, ({==}, (Wt.DROP0(z), (ch, {==})))))))))))))))))), (Gs.M38(N), ({==}, ({==}, (hzI, (hE, (hsz, (hN, (hB, Gp.PS(out, 0n, N, eof0, ho))))))))))))))))))))))

# or(not b, b)
def ONB(b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the file's eof flag: k == sz exactly when N == |z|
def EQK(+k: U32, +sz: U64.U64, +z: List<&2, U32>, +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat})
    -> {U64.eq(U64.from_u32(k), sz) == Nat.is_eq(U32.to_nat(k), Pk.lenn(z)) : Bool}:
  +e1 = UP.EQ(U64.from_u32(k), sz)
  +e2 = Equal.cong(Nat, Bool, y => Nat.is_eq(y, U64.to_nat(sz)), U64.to_nat(U64.from_u32(k)), U32.to_nat(k), {==})
  +e3 = Equal.cong(Nat, Bool, y => Nat.is_eq(U32.to_nat(k), y), U64.to_nat(sz), Pk.lenn(z), hS)
  Equal.trans(Bool, U64.eq(U64.from_u32(k), sz), Nat.is_eq(U64.to_nat(U64.from_u32(k)), U64.to_nat(sz)), Nat.is_eq(U32.to_nat(k), Pk.lenn(z)), e1,
    Equal.trans(Bool, Nat.is_eq(U64.to_nat(U64.from_u32(k)), U64.to_nat(sz)), Nat.is_eq(U32.to_nat(k), U64.to_nat(sz)), Nat.is_eq(U32.to_nat(k), Pk.lenn(z)), e2, e3))

# Exported: the file's start has J (sz = |z|, its first k bytes read)
def FJ0(+K: R4.Km, +z: List<&2, U32>, +out: List<&2, U32>, +ch: R4.CH(K, True{}, z, out), +lim: U32, +k: U32, +sz: U64.U64, +cin: U32, +d: Nat,
    +h9: {Nat.is_lt(9n, d) == True{} : Bool}, +h28: {Nat.is_lt(d, 28n) == True{} : Bool}, +hC: {U32.to_nat(cin) == Lk.Bd(d) : Nat},
    +hS: {U64.to_nat(sz) == Pk.lenn(z) : Nat},
    +hzI: {Nat.is_lt(Pk.lenn(z), U32.to_nat(k)) == False{} : Bool},
    +hN: {Nat.is_lt(Nat.add(16n, U32.to_nat(k)), 1n+Lk.Bd(d)) == True{} : Bool},
    +hB: {Bool.or(U64.eq(U64.from_u32(k), sz), Nat.is_lt(1056n, U32.to_nat(k))) == True{} : Bool},
    +ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool})
    -> Gq2.J(K, z, out, lim, Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, d, 0), 0), k, U64.eq(U64.from_u32(k), sz), 18n), lim), Rr.Gi{U64.zero(), sz, cin}}, U64.zero(), 0n):
  +eq = EQK(k, sz, z, hS)
  +hE = Equal.trans(Bool, Bool.or(Bool.not(U64.eq(U64.from_u32(k), sz)), Nat.is_eq(U32.to_nat(k), Pk.lenn(z))), Bool.or(Bool.not(Nat.is_eq(U32.to_nat(k), Pk.lenn(z))), Nat.is_eq(U32.to_nat(k), Pk.lenn(z))), True{},
    Equal.cong(Bool, Bool, b => Bool.or(Bool.not(b), Nat.is_eq(U32.to_nat(k), Pk.lenn(z))), U64.eq(U64.from_u32(k), sz), Nat.is_eq(U32.to_nat(k), Pk.lenn(z)), eq), ONB(Nat.is_eq(U32.to_nat(k), Pk.lenn(z))))
  +hsz = Equal.trans(Bool, Nat.is_lt(U64.to_nat(sz), Pk.lenn(z)), Nat.is_lt(Pk.lenn(z), Pk.lenn(z)), False{}, Equal.cong(Nat, Bool, y => Nat.is_lt(y, Pk.lenn(z)), U64.to_nat(sz), Pk.lenn(z), hS), Pk.lt.irrefl(Pk.lenn(z)))
  (d, (cin, (h9, (h28, (hC, JSTS(K, z, out, ch, lim, k, U64.eq(U64.from_u32(k), sz), sz, cin, d, h28, hzI, hE, hsz, hN, hB, ho))))))

# Exported: core's start over the file's first k bytes is the request for
# the file's start state (fst, written out: a fst(..) in a type makes the
# checker expand the reader; over any window a, then at the file's)
def GZS.a(-a: Array<U32>, +k: U32, +sz: U64.U64, +cin: U32)
    -> {Tar.gz_start(a, k, sz, cin) == GZR1.ga(Sc.Sv{Rr.more(Rr.start(a, k, U64.eq(U64.from_u32(k), sz), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), sz, cin}}) : Rr.Gq}:
  {==}

def GZS(+z: List<&2, U32>, +k: U32, +sz: U64.U64, +cin: U32)
    -> {Tar.gz_start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, cin) == GZR1.ga(Sc.Sv{Rr.more(Rr.start(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, U64.eq(U64.from_u32(k), sz), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), sz, cin}}) : Rr.Gq}:
  GZS.a(Dr.put_bytes(List.take(&2, U32, z, U32.to_nat(k)), Array.new(U32, 18n, 0), 0), k, sz, cin)
