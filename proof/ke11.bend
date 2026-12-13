# tar_entries, create half, KEmit part 11 (bridge-emit 4): TIE's growth at
# an emission (ke2 KCK/KEMIT; ce9's TIE keeps msok(ms) and |tarb ms| <= tot).
#   CQ / COKD   ke0's cok(p) (fsm's split of p, '.' dropped, is safe and not
#               none) gives Tar.comps(p) not nil and without ".." / NUL
#               (rl16 CLEAN_CS, rl22 CS_LNIL/CS_HASDD); a directory's
#               p ++ "/" splits as p (SPS).
#   MOKM        ce21's mokm of a member from rx0's mok (ke5 MOK), its data
#               length, kok, CQ, str_ok of its path and its data's bytes.
#   TNX         room(tot_next(T, sz, cost)): the unsaturated branch, T and
#               sz at most arch_cap (ce13 GT's split).
#   CST / MBL   the cost mcost(..) as a Nat sum and below 1 + (2^62 + 511)
#               (ce13's word facts); |mmb mm| <= cost (cr26 HMAXS for the
#               head, padding < 512).
#   LG          |tarb(ms ++ [mm])| <= tot_next(tot, SZ, cost) (ce22 TGROW).
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/proof/br2.bend as BR2
import ../../bend2-libs/ustar/proof/head.bend as UH
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce13.bend as CE13
import ./ce21.bend as CE21
import ./ce22.bend as CE22
import ./cr26.bend as C26
import ./rl16.bend as RL16
import ./rl22.bend as RL22
import ./rx0.bend as RX0
import ./ke0.bend as KE0
import ./ke3.bend as KE3
import ./ke5.bend as KE5

def AND_TT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

def NOTF(+b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def EQR(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      EQR(p)

def EQB(+a: Nat, +b: Nat, +h: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %h : {Nat.is_eq(a, _) == True{} : Bool}
  EQR(a)

# Paths
# -----

# fsm's split over a trailing '/': the same
def SPS(a: String, +cur: String, +acc: List<&2, String>) -> {M.sp(String.append(a, "/"), cur, acc) == M.sp(a, cur, acc) : List<&2, String>}:
  match a:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      SPS(t, M.sp_cur(U32.is_eq(x, 47), x, cur), M.sp_acc(U32.is_eq(x, 47), cur, acc))

def COKD(+p: String, +h: {KE0.cok(p) == True{} : Bool}) -> {KE0.cok(String.append(p, "/")) == True{} : Bool}:
  Equal.trans(Bool, KE0.cok(String.append(p, "/")), KE0.cok(p), True{},
    Equal.cong(List<&2, String>, Bool, z => M.cs_ok(M.no_dots(z)), M.comps(String.append(p, "/")), M.comps(p), SPS(p, "", [])), h)

# Tar's components of a path: not none, none unsafe
def cq(+p: String) -> Bool:
  Bool.and(Bool.not(Tar.lnil(Tar.comps(p))), Bool.not(Tar.has_dd(Tar.comps(p))))

def CQ(+p: String, +h: {KE0.cok(p) == True{} : Bool}) -> {cq(p) == True{} : Bool}:
  +L = M.no_dots(M.comps(p))
  +hc = Equal.cong(Bool, Maybe<&2, List<&2, String>>, b => M.clean_go(b, L), M.cs_ok(L), True{}, h)
  +e = RL16.CLEAN_CS(p, L, hc)
  +h1 = RL22.CS_LNIL(p, L, hc)
  +h2 = RL22.CS_HASDD(p, L, hc)
  %Equal.sym(List<&2, String>, Tar.comps(p), L, e) : {Bool.and(Bool.not(Tar.lnil(_)), Bool.not(Tar.has_dd(_))) == True{} : Bool}
  AND_TT(Bool.not(Tar.lnil(L)), Bool.not(Tar.has_dd(L)), NOTF(Tar.lnil(L), h1), NOTF(Tar.has_dd(L), h2))

# ce21's mokm of a member
def MOKM(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +hm: {RX0.mok(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hl: {Pk.lenn(d) == U64.to_nat(size) : Nat}, +hk: {CE21.kok(kind, size) == True{} : Bool}, +hc: {cq(path) == True{} : Bool},
    +hsp: {M.str_ok(path) == True{} : Bool}, +hbd: {BL.bytes_ok(d) == True{} : Bool})
    -> {CE21.mokm(CE1.Mm{Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}) == True{} : Bool}:
  +NL = Bool.not(Tar.lnil(Tar.comps(path)))
  +ND = Bool.not(Tar.has_dd(Tar.comps(path)))
  +SB = Bool.and(M.str_ok(path), BL.bytes_ok(d))
  +C2 = Bool.and(ND, SB)
  +C = Bool.and(NL, C2)
  +K = Bool.and(CE21.kok(kind, size), C)
  +E = Bool.and(Nat.is_eq(Pk.lenn(d), U64.to_nat(size)), K)
  +hC = AND_TT(NL, C2, Arr.BP.and.l(NL, ND, hc), AND_TT(ND, SB, Arr.BP.and.r(NL, ND, hc), AND_TT(M.str_ok(path), BL.bytes_ok(d), hsp, hbd)))
  AND_TT(RX0.mok(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), E, hm,
    AND_TT(Nat.is_eq(Pk.lenn(d), U64.to_nat(size)), K, EQB(Pk.lenn(d), U64.to_nat(size), hl), AND_TT(CE21.kok(kind, size), C, hk, hC)))

# The bound after a member
# ------------------------

# room after tot_next: its unsaturated branch
def TNX(c: Bool, +T: U64.U64, +sz: U64.U64, +cost: U64.U64, +ec: {Bool.or(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz)) == c : Bool},
    +hr: {Tar.room(Bool.pick(U64.U64, c, U64.add_u32(Tar.arch_cap(), 1), U64.add(T, cost))) == True{} : Bool})
    -> Sigma<&1, &1, {Bool.pick(U64.U64, c, U64.add_u32(Tar.arch_cap(), 1), U64.add(T, cost)) == U64.add(T, cost) : U64.U64}, _ =>
       Sigma<&1, &1, {U64.lt(Tar.arch_cap(), T) == False{} : Bool}, _ => {U64.lt(Tar.arch_cap(), sz) == False{} : Bool}>>:
  match c:
    case True{}:
      Nt.clash.ft(Sigma<&1, &1, {U64.add_u32(Tar.arch_cap(), 1) == U64.add(T, cost) : U64.U64}, _ =>
          Sigma<&1, &1, {U64.lt(Tar.arch_cap(), T) == False{} : Bool}, _ => {U64.lt(Tar.arch_cap(), sz) == False{} : Bool}>>,
        Equal.trans(Bool, False{}, Tar.room(U64.add_u32(Tar.arch_cap(), 1)), True{}, Equal.sym(Bool, Tar.room(U64.add_u32(Tar.arch_cap(), 1)), False{}, CE13.RZ()), hr))
    case False{}:
      ({==}, (Nt.ORL(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz), ec), Nt.ORR(U64.lt(Tar.arch_cap(), T), U64.lt(Tar.arch_cap(), sz), ec)))

# the cost c32 + (sz + 511) as a Nat sum, and at most 1 + (2^62 + 511)
def CSE(+sz: U64.U64, +c32: U32, +hs: {U64.lt(Tar.arch_cap(), sz) == False{} : Bool})
    -> {U64.to_nat(U64.add(U64.from_u32(c32), U64.add_u32(sz, 511))) == Nat.add(U64.to_nat(U64.from_u32(c32)), Nat.add(U64.to_nat(sz), U64.to_nat(U64.from_u32(511)))) : Nat}:
  +C = Tar.arch_cap()
  +f511 = U64.from_u32(511)
  +A1 = U64.add(C, f511)
  +one = CE13.ONE()
  +fc = U64.from_u32(c32)
  +s = U64.add(sz, f511)
  +hsC = CE13.NLE(sz, C, hs)
  +h511 = Nt.le.refl(U64.to_nat(f511))
  +Ns = CE13.NWE(sz, f511, C, f511, hsC, h511, CE13.HC1())
  +Bs = CE13.NWB(sz, f511, C, f511, hsC, h511, CE13.HC1())
  +hf0 = Equal.trans(Bool, Nat.is_lt(U64.to_nat(fc), U64.to_nat(one)), U64.lt(fc, one), True{}, Equal.sym(Bool, U64.lt(fc, one), Nat.is_lt(U64.to_nat(fc), U64.to_nat(one)), UP.LT(fc, one)), CE13.HF(c32))
  +hf = Nt.lt.le1(U64.to_nat(fc), U64.to_nat(one), hf0)
  +Nc = CE13.NWE(fc, s, one, A1, hf, Bs, CE13.HC2())
  %Equal.sym(U64.U64, U64.add_u32(sz, 511), s, UP.ADDU32(sz, 511)) : {U64.to_nat(U64.add(fc, _)) == Nat.add(U64.to_nat(fc), Nat.add(U64.to_nat(sz), U64.to_nat(f511))) : Nat}
  Equal.trans(Nat, U64.to_nat(U64.add(fc, s)), Nat.add(U64.to_nat(fc), U64.to_nat(s)), Nat.add(U64.to_nat(fc), Nat.add(U64.to_nat(sz), U64.to_nat(f511))), Nc,
    Equal.cong(Nat, Nat, k => Nat.add(U64.to_nat(fc), k), U64.to_nat(s), Nat.add(U64.to_nat(sz), U64.to_nat(f511)), Ns))

# mcost as a word sum (no closed bound in sight: the conversion unfolds mcost here only)
def MCE(+lp: U32, +ll: U32, +lu: U32, +lg: U32, +sz: U64.U64)
    -> {Tar.mcost(lp, ll, lu, lg, sz) == U64.add(U64.from_u32((4096 + lp + ll + lu + lg : U32)), U64.add(sz, U64.from_u32(511))) : U64.U64}:
  %UP.ADDU32(sz, 511) : {Tar.mcost(lp, ll, lu, lg, sz) == U64.add(U64.from_u32((4096 + lp + ll + lu + lg : U32)), _) : U64.U64}
  {==}

def CSB(+lp: U32, +ll: U32, +lu: U32, +lg: U32, +sz: U64.U64, +hs: {U64.lt(Tar.arch_cap(), sz) == False{} : Bool})
    -> {Nat.is_lt(U64.to_nat(Tar.mcost(lp, ll, lu, lg, sz)), 1n+U64.to_nat(U64.add(CE13.ONE(), U64.add(Tar.arch_cap(), U64.from_u32(511))))) == True{} : Bool}:
  +C = Tar.arch_cap()
  +f511 = U64.from_u32(511)
  +A1 = U64.add(C, f511)
  +one = CE13.ONE()
  +c32 = (4096 + lp + ll + lu + lg : U32)
  +fc = U64.from_u32(c32)
  +s = U64.add(sz, f511)
  +hsC = CE13.NLE(sz, C, hs)
  +h511 = Nt.le.refl(U64.to_nat(f511))
  +Bs = CE13.NWB(sz, f511, C, f511, hsC, h511, CE13.HC1())
  +hf0 = Equal.trans(Bool, Nat.is_lt(U64.to_nat(fc), U64.to_nat(one)), U64.lt(fc, one), True{}, Equal.sym(Bool, U64.lt(fc, one), Nat.is_lt(U64.to_nat(fc), U64.to_nat(one)), UP.LT(fc, one)), CE13.HF(c32))
  +hf = Nt.lt.le1(U64.to_nat(fc), U64.to_nat(one), hf0)
  Nt.le.rw(U64.to_nat(Tar.mcost(lp, ll, lu, lg, sz)), U64.to_nat(U64.add(fc, s)), U64.to_nat(U64.add(one, A1)),
    Equal.cong(U64.U64, Nat, z => U64.to_nat(z), Tar.mcost(lp, ll, lu, lg, sz), U64.add(fc, s), MCE(lp, ll, lu, lg, sz)),
    CE13.NWB(fc, s, one, A1, hf, Bs, CE13.HC2()))

# a member's bytes within its cost: |head| <= c32 (cr26 HMAXS), |data| =
# size, padding < 512
def MBL(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +SZ: U64.U64, +mtime: U64.U64, +ns: U32, +un: String, +gn: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>, +mm: CE1.Mm,
    +hcb: {CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min})), fd, SZ, path}, d) == CE2.mmb(mm) : List<&2, U32>},
    +hdz: {Pk.lenn(d) == U64.to_nat(SZ) : Nat},
    +h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool},
    +hs: {U64.lt(Tar.arch_cap(), SZ) == False{} : Bool})
    -> {Nat.is_lt(Pk.lenn(CE2.mmb(mm)), 1n+U64.to_nat(Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ))) == True{} : Bool}:
  +H = Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min})
  +c32 = (4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(un) + Hd.slen(gn) : U32)
  +SB = BL.str_bytes(H)
  +pad = U32.to_nat(Ustar.padding(SZ))
  +PD = BL.app(d, BL.zeros(pad))
  +A = U64.to_nat(U64.from_u32(c32))
  +S5 = Nat.add(U64.to_nat(SZ), U64.to_nat(U64.from_u32(511)))
  +a = Pk.lenn(SB)
  +b = Pk.lenn(PD)
  # the member's bytes: SB ++ PD
  +e0 = Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), CE2.mmb(mm), CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, SZ, path}, d), Equal.sym(List<&2, U32>, CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, SZ, path}, d), CE2.mmb(mm), hcb))
  +e1 = Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(BL.app(SB, z)), CE4.dz(U64.is_zero(SZ), SZ, d), PD, KE3.DZ(U64.is_zero(SZ), SZ, d, {==}, hdz))
  +e2 = CE22.LAPP(SB, PD)
  +eM = Equal.trans(Nat, Pk.lenn(CE2.mmb(mm)), Pk.lenn(BL.app(SB, CE4.dz(U64.is_zero(SZ), SZ, d))), Nat.add(a, b), e0, Equal.trans(Nat, Pk.lenn(BL.app(SB, CE4.dz(U64.is_zero(SZ), SZ, d))), Pk.lenn(BL.app(SB, PD)), Nat.add(a, b), e1, e2))
  # the head: a == to_nat(slen H) <= c32
  +esl = BR2.SL(17n, {==}, H, KE5.HL17(path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, h4))
  +eSB = Equal.trans(Nat, a, String.length(H), U32.to_nat(Hd.slen(H)), Lk.lenn.sb(H), Equal.sym(Nat, U32.to_nat(Hd.slen(H)), String.length(H), esl))
  +hH = C26.HMAXS(path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, h4)
  +ha = Nt.le.rwb(a, U32.to_nat(c32), A, Equal.sym(Nat, A, U32.to_nat(c32), CE22.FU(c32)), Nt.le.rw(a, U32.to_nat(Hd.slen(H)), U32.to_nat(c32), eSB, hH))
  # the data and padding: b == |d| + pad <= SZ + 511
  +e3 = Equal.trans(Nat, b, Nat.add(Pk.lenn(d), Pk.lenn(BL.zeros(pad))), Nat.add(U64.to_nat(SZ), pad), CE22.LAPP(d, BL.zeros(pad)),
    Equal.trans(Nat, Nat.add(Pk.lenn(d), Pk.lenn(BL.zeros(pad))), Nat.add(U64.to_nat(SZ), Pk.lenn(BL.zeros(pad))), Nat.add(U64.to_nat(SZ), pad),
      Equal.cong(Nat, Nat, k => Nat.add(k, Pk.lenn(BL.zeros(pad))), Pk.lenn(d), U64.to_nat(SZ), hdz),
      Equal.cong(Nat, Nat, k => Nat.add(U64.to_nat(SZ), k), Pk.lenn(BL.zeros(pad)), pad, CE22.LZ(pad))))
  +hp = Nt.le.rwb(pad, U32.to_nat(511), U64.to_nat(U64.from_u32(511)), Equal.sym(Nat, U64.to_nat(U64.from_u32(511)), U32.to_nat(511), CE22.FU(511)), UH.PADL(SZ))
  +hb = Nt.le.rw(b, Nat.add(U64.to_nat(SZ), pad), S5, e3, Nt.add.le.r(U64.to_nat(SZ), pad, U64.to_nat(U64.from_u32(511)), hp))
  +hab = Nt.add.le(a, b, A, S5, ha, hb)
  +E = CSE(SZ, c32, hs)
  Nt.le.rw(Pk.lenn(CE2.mmb(mm)), Nat.add(a, b), U64.to_nat(Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)), eM,
    Nt.le.rwb(Nat.add(a, b), Nat.add(A, S5), U64.to_nat(Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)),
      Equal.sym(Nat, U64.to_nat(Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)), Nat.add(A, S5), E), hab))

# TIE's length fact after the member: |tarb(ms ++ [mm])| <= tot_next(..)
def LG2(+ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +tot: U64.U64,
    +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +SZ: U64.U64, +mtime: U64.U64, +ns: U32, +un: String, +gn: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>,
    +hl0: {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min})), fd, SZ, path}, d) == CE2.mmb(mm) : List<&2, U32>},
    +hdz: {Pk.lenn(d) == U64.to_nat(SZ) : Nat},
    +h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool},
    t: Sigma<&1, &1, {Tar.tot_next(tot, SZ, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)) == U64.add(tot, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)) : U64.U64}, _ =>
       Sigma<&1, &1, {U64.lt(Tar.arch_cap(), tot) == False{} : Bool}, _ => {U64.lt(Tar.arch_cap(), SZ) == False{} : Bool}>>)
    -> {Nat.is_lt(Pk.lenn(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}}))), 1n+U64.to_nat(Tar.tot_next(tot, SZ, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)))) == True{} : Bool}:
  match t:
    case (+eT, t1):
      match t1:
        case (+hT, +hS):
          +COST = Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)
          +c32 = (4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(un) + Hd.slen(gn) : U32)
          +hm = MBL(path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, fd, d, mm, hcb, hdz, h4, hS)
          +ha = CE13.NWE(tot, COST, Tar.arch_cap(), U64.add(CE13.ONE(), U64.add(Tar.arch_cap(), U64.from_u32(511))), CE13.NLE(tot, Tar.arch_cap(), hT), CSB(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ, hS), CE13.HC3())
          %Equal.sym(U64.U64, Tar.tot_next(tot, SZ, COST), U64.add(tot, COST), eT) : {Nat.is_lt(Pk.lenn(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}}))), 1n+U64.to_nat(_)) == True{} : Bool}
          CE22.TGROW(ms, mm, tot, COST, hl0, hm, ha)

def LG(+ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +tot: U64.U64,
    +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +SZ: U64.U64, +mtime: U64.U64, +ns: U32, +un: String, +gn: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +d: List<&2, U32>,
    +hl0: {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min})), fd, SZ, path}, d) == CE2.mmb(mm) : List<&2, U32>},
    +hdz: {Pk.lenn(d) == U64.to_nat(SZ) : Nat},
    +h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool},
    +hr: {Tar.room(Tar.tot_next(tot, SZ, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ))) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}}))), 1n+U64.to_nat(Tar.tot_next(tot, SZ, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)))) == True{} : Bool}:
  LG2(ms, mm, tot, path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, fd, d, hl0, hcb, hdz, h4,
    TNX(Bool.or(U64.lt(Tar.arch_cap(), tot), U64.lt(Tar.arch_cap(), SZ)), tot, SZ, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ), {==}, hr))
