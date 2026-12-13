# tar_entries, create half: the fill's bytes (core's cf_go), part 2.
# CFG: a batch fill started on a sink snk(D, acc, pp) (ce4) whose bytes so
# far are acc (last first) and whose stream position src still owes
# cb(src, d) of the member in flight (data d) keeps rev_onto(acc, cb(src,
# d)) == V (bytes written ++ bytes owed) at every result:
#   CfFull{s, ob, _} / CfScan{_, ob} (s = CsNext): ob is snk(D, acc', pp')
#     for some acc' with pp' = |acc'| <= limit, srcok(s), and
#     rev_onto(acc', cb(s, d)) == V;
#   CfNeed{.., s, fd, at, a, start, n, cap, pos, _}: a and cap are the
#     sink's (acc'), start = |acc'|, pos = start + n <= limit, at + n <=
#     |d|, srcok(s), and rev_onto(acc', take(drop(d, at), n) ++ cb(s, d))
#     == V: the pread owes exactly the data's [at, at + n).
# Hypotheses: D < 32, 2 + D < 32, 16 + limit < Bd(D) (the sink's room).
# Steps: CsPad/CsZero (ZSTEP_P/ZSTEP_Z: zeros are not written, AW.zr),
# CsHead (HSTEPc: put_str, AW2.ps.ok, Lk.posn.ok), CsData (DSTEP: the
# clamp, the next at, take/drop).
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ./ce4.bend as CE4
import ./aw.bend as AW
import ./aw2.bend as AW2

# The result
# ----------

# a sink holding acc' at pp', owing cb(s, d), conserving V
def FS(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, -s: Tar.Cs, -ob: Words.Sink) -> Type:
  Sigma<&1, &1, List<&2, U32>, acc =>
  Sigma<&1, &1, U32, pp =>
  Sigma<&1, &1, {ob == CE4.snk(D, acc, pp) : Words.Sink}, _ =>
  Sigma<&1, &1, {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, _ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}, _ =>
  Sigma<&1, &1, CE4.srcok(s, d, limit), _ =>
  {Lk.rev_onto(acc, CE4.cb(s, d)) == V : List<&2, U32>}>>>>>>

def R(cf: Tar.Cf, +D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32) -> Type:
  match cf:
    case Tar.CfFull{s, ob, done}:
      FS(D, d, V, limit, s, ob)
    case Tar.CfScan{fuel, ob}:
      FS(D, d, V, limit, Tar.CsNext{}, ob)
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      Sigma<&1, &1, List<&2, U32>, acc =>
      Sigma<&1, &1, {a == Arr.AR.toArr(Pk.packr(D, acc)) : Array<U32>}, _ =>
      Sigma<&1, &1, {cap == U32.shln(1, D) : U32}, _ =>
      Sigma<&1, &1, {U32.to_nat(start) == Pk.lenn(acc) : Nat}, _ =>
      Sigma<&1, &1, {U32.to_nat(pos) == Nat.add(U32.to_nat(start), U32.to_nat(n)) : Nat}, _ =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(limit)) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Nat.is_lt(Nat.add(U64.to_nat(at), U32.to_nat(n)), 1n+Pk.lenn(d)) == True{} : Bool}, _ =>
      Sigma<&1, &1, CE4.srcok(s, d, limit), _ =>
      {Lk.rev_onto(acc, BL.app(List.take(&2, U32, List.drop(&2, U32, d, U64.to_nat(at)), U32.to_nat(n)), CE4.cb(s, d))) == V : List<&2, U32>}>>>>>>>>

# the fill on from any position (the induction hypothesis, at fuel p)
def IH(+p: Nat, +D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32) -> Type:
  @m: Bool -> @s: Tar.Cs -> @acc: List<&2, U32> -> @pp: U32 ->
  @hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat} ->
  @hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool} ->
  @hs: CE4.srcok(s, d, limit) ->
  @hV: {Lk.rev_onto(acc, CE4.cb(s, d)) == V : List<&2, U32>} ->
  R(Tar.cf_go(p, m, s, CE4.snk(D, acc, pp), limit), D, d, V, limit)

# Nats and lists
# --------------

def MINL(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINL(x, y)

def MINR(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+b) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      MINR(x, y)

# T <= Lim - P and P <= Lim: P + T <= Lim
def ASLE(P: Nat, Lim: Nat, +T: Nat, h: {Nat.is_lt(T, 1n+Nat.sub(Lim, P)) == True{} : Bool}, hp: {Nat.is_lt(P, 1n+Lim) == True{} : Bool}) -> {Nat.is_lt(Nat.add(P, T), 1n+Lim) == True{} : Bool}:
  match P Lim:
    case 0n 0n:
      h
    case 0n 1n+y:
      h
    case 1n+x 0n:
      Nt.lt0.no({Nat.is_lt(Nat.add(1n+x, T), 1n) == True{} : Bool}, x, hp)
    case 1n+x 1n+y:
      ASLE(x, y, T, h, hp)

def NEQ(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, h)
    case 1n+x 0n:
      Arr.C1.Bool.clash.ft({1n+x == 0n : Nat}, h)
    case 1n+x 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, x, y, NEQ(x, y, h))

# a + b == y + x from x == a, y == b
def ESW(+X: Nat, +Y: Nat, +A: Nat, +B: Nat, ea: {X == A : Nat}, eb: {Y == B : Nat}) -> {Nat.add(A, B) == Nat.add(Y, X) : Nat}:
  %ea : {Nat.add(_, B) == Nat.add(Y, X) : Nat}
  %eb : {Nat.add(X, _) == Nat.add(Y, X) : Nat}
  Nt.add.comm(X, Y)

def Z64() -> {U64.to_nat(U64.zero()) == 0n : Nat}:
  {==}

def DROP0(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, 0n) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      {==}

def DROPN(xs: List<&2, U32>) -> {List.drop(&2, U32, xs, Pk.lenn(xs)) == [] : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      DROPN(t)

def DD(xs: List<&2, U32>, A: Nat, +T: Nat) -> {List.drop(&2, U32, List.drop(&2, U32, xs, A), T) == List.drop(&2, U32, xs, Nat.add(A, T)) : List<&2, U32>}:
  match xs A:
    case Nil{} a:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{h, t} 1n+p:
      DD(t, p, T)

def TDZ(xs: List<&2, U32>, n: Nat, +Z: List<&2, U32>) -> {BL.app(List.take(&2, U32, xs, n), BL.app(List.drop(&2, U32, xs, n), Z)) == BL.app(xs, Z) : List<&2, U32>}:
  match xs n:
    case Nil{} k:
      {==}
    case Con{h, t} 0n:
      {==}
    case Con{+h, t} 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{h, z}, BL.app(List.take(&2, U32, t, p), BL.app(List.drop(&2, U32, t, p), Z)), BL.app(t, Z), TDZ(t, p, Z))

def CLAMP(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# Zeros steps (CsPad / CsZero)
# ----------------------------

def ZE(+nl: U32, +hc: {U32.is_eq(nl, 0) == True{} : Bool}) -> {[] == BL.zeros(U32.to_nat(nl)) : List<&2, U32>}:
  %Equal.sym(Nat, U32.to_nat(nl), 0n, CE4.EQZ(nl, hc)) : {[] == BL.zeros(_) : List<&2, U32>}
  {==}

def ZNT_P(c: Bool, +nl: U32, +d: List<&2, U32>, +limit: U32) -> Type:
  Sigma<&1, &1, CE4.srcok(Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsPad{nl}), d, limit), _ => {CE4.cb(Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsPad{nl}), d) == BL.zeros(U32.to_nat(nl)) : List<&2, U32>}>

def ZN_P(c: Bool, +nl: U32, +d: List<&2, U32>, +limit: U32, +hc: {U32.is_eq(nl, 0) == c : Bool}) -> ZNT_P(c, nl, d, limit):
  match c:
    case True{}:
      (Unit{}, ZE(nl, hc))
    case False{}:
      (Unit{}, {==})

def ZNT_Z(c: Bool, +nl: U32, +d: List<&2, U32>, +limit: U32) -> Type:
  Sigma<&1, &1, CE4.srcok(Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{nl}), d, limit), _ => {CE4.cb(Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{nl}), d) == BL.zeros(U32.to_nat(nl)) : List<&2, U32>}>

def ZN_Z(c: Bool, +nl: U32, +d: List<&2, U32>, +limit: U32, +hc: {U32.is_eq(nl, 0) == c : Bool}) -> ZNT_Z(c, nl, d, limit):
  match c:
    case True{}:
      (Unit{}, ZE(nl, hc))
    case False{}:
      (Unit{}, {==})

def ZR2(+acc: List<&2, U32>, +TN: Nat, +L: Nat, +V: List<&2, U32>, +e2: {Nat.is_lt(TN, 1n+L) == True{} : Bool}, +hV: {Lk.rev_onto(acc, BL.zeros(L)) == V : List<&2, U32>}) -> {Lk.rev_onto(acc, BL.app(BL.zeros(TN), BL.zeros(Nat.sub(L, TN)))) == V : List<&2, U32>}:
  %CE4.ZSP(TN, L, e2) : {Lk.rev_onto(acc, _) == V : List<&2, U32>}
  hV

def ZREST(+acc: List<&2, U32>, +TN: Nat, +L: Nat, +NL: Nat, +V: List<&2, U32>, +e1: {NL == Nat.sub(L, TN) : Nat}, +e2: {Nat.is_lt(TN, 1n+L) == True{} : Bool}, +hV: {Lk.rev_onto(acc, BL.zeros(L)) == V : List<&2, U32>}) -> {Lk.rev_onto(Lk.rev_onto(BL.zeros(TN), acc), BL.zeros(NL)) == V : List<&2, U32>}:
  %Equal.sym(Nat, NL, Nat.sub(L, TN), e1) : {Lk.rev_onto(Lk.rev_onto(BL.zeros(TN), acc), BL.zeros(_)) == V : List<&2, U32>}
  Equal.trans(List<&2, U32>, Lk.rev_onto(Lk.rev_onto(BL.zeros(TN), acc), BL.zeros(Nat.sub(L, TN))), Lk.rev_onto(acc, BL.app(BL.zeros(TN), BL.zeros(Nat.sub(L, TN)))), V, CE4.RR(BL.zeros(TN), acc, BL.zeros(Nat.sub(L, TN))), ZR2(acc, TN, L, V, e2, hV))

# the bytes so far after T zeros: |acc| + T
def ZP(+acc: List<&2, U32>, +pp: U32, +np: U32, +TN: Nat, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +e3: {U32.to_nat(np) == Nat.add(U32.to_nat(pp), TN) : Nat}) -> {U32.to_nat(np) == Pk.lenn(Lk.rev_onto(BL.zeros(TN), acc)) : Nat}:
  +P = U32.to_nat(pp)
  +acc2 = Lk.rev_onto(BL.zeros(TN), acc)
  Equal.trans(Nat, U32.to_nat(np), Nat.add(P, TN), Pk.lenn(acc2), e3, Equal.sym(Nat, Pk.lenn(acc2), Nat.add(P, TN), Equal.trans(Nat, Pk.lenn(acc2), Nat.add(Pk.lenn(BL.zeros(TN)), Pk.lenn(acc)), Nat.add(P, TN), Lk.ro.len(BL.zeros(TN), acc), ESW(TN, P, Pk.lenn(BL.zeros(TN)), Pk.lenn(acc), Equal.sym(Nat, Pk.lenn(BL.zeros(TN)), TN, CE4.LZ(TN)), hP))))

def ZS2_P(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, +p: Nat, ih: IH(p, D, d, V, limit), +acc: List<&2, U32>, +pp: U32, +left: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}, +hV: {Lk.rev_onto(acc, BL.zeros(U32.to_nat(left))) == V : List<&2, U32>},
    pt: CE4.PTF(left, pp, limit, CE4.ptk(left, pp, limit)), zn: ZNT_P(U32.is_eq((left - CE4.ptk(left, pp, limit) : U32), 0), (left - CE4.ptk(left, pp, limit) : U32), d, limit))
    -> R(Tar.cf_go(1n+p, True{}, Tar.CsPad{left}, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  match pt:
    case (+e1, r1):
      match r1:
        case (+e2, r2):
          match r2:
            case (+e3, +e4):
              match zn:
                case (hs2, +ec):
                  +T = CE4.ptk(left, pp, limit)
                  +TN = U32.to_nat(T)
                  +nl = (left - T : U32)
                  +np = (pp + T : U32)
                  +acc2 = Lk.rev_onto(BL.zeros(TN), acc)
                  +hP2 = ZP(acc, pp, np, TN, hP, e3)
                  +hl2 = Nt.le.rw(U32.to_nat(np), Nat.add(U32.to_nat(pp), TN), U32.to_nat(limit), e3, e4)
                  +hV2 = Equal.trans(List<&2, U32>, Lk.rev_onto(acc2, CE4.cb(Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsNext{}, Tar.CsPad{nl}), d)), Lk.rev_onto(acc2, BL.zeros(U32.to_nat(nl))), V,
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(acc2, z), CE4.cb(Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsNext{}, Tar.CsPad{nl}), d), BL.zeros(U32.to_nat(nl)), ec),
                    ZREST(acc, TN, U32.to_nat(left), U32.to_nat(nl), V, e1, e2, hV))
                  %AW.zr(D, TN, acc) : R(Tar.cf_go(p, U32.is_lt(np, limit), Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsNext{}, Tar.CsPad{nl}), Words.Sink{Arr.AR.toArr(_), U32.shln(1, D), np}, limit), D, d, V, limit)
                  ih(U32.is_lt(np, limit), Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsNext{}, Tar.CsPad{nl}), acc2, np, hP2, hl2, hs2, hV2)

def ZSTEP_P(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, +p: Nat, ih: IH(p, D, d, V, limit), +acc: List<&2, U32>, +pp: U32, +left: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}, +hV: {Lk.rev_onto(acc, BL.zeros(U32.to_nat(left))) == V : List<&2, U32>})
    -> R(Tar.cf_go(1n+p, True{}, Tar.CsPad{left}, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  ZS2_P(D, d, V, limit, p, ih, acc, pp, left, hP, hl, hV, CE4.PT(left, pp, limit, hl), ZN_P(U32.is_eq((left - CE4.ptk(left, pp, limit) : U32), 0), (left - CE4.ptk(left, pp, limit) : U32), d, limit, {==}))

def ZS2_Z(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, +p: Nat, ih: IH(p, D, d, V, limit), +acc: List<&2, U32>, +pp: U32, +left: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}, +hV: {Lk.rev_onto(acc, BL.zeros(U32.to_nat(left))) == V : List<&2, U32>},
    pt: CE4.PTF(left, pp, limit, CE4.ptk(left, pp, limit)), zn: ZNT_Z(U32.is_eq((left - CE4.ptk(left, pp, limit) : U32), 0), (left - CE4.ptk(left, pp, limit) : U32), d, limit))
    -> R(Tar.cf_go(1n+p, True{}, Tar.CsZero{left}, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  match pt:
    case (+e1, r1):
      match r1:
        case (+e2, r2):
          match r2:
            case (+e3, +e4):
              match zn:
                case (hs2, +ec):
                  +T = CE4.ptk(left, pp, limit)
                  +TN = U32.to_nat(T)
                  +nl = (left - T : U32)
                  +np = (pp + T : U32)
                  +acc2 = Lk.rev_onto(BL.zeros(TN), acc)
                  +hP2 = ZP(acc, pp, np, TN, hP, e3)
                  +hl2 = Nt.le.rw(U32.to_nat(np), Nat.add(U32.to_nat(pp), TN), U32.to_nat(limit), e3, e4)
                  +hV2 = Equal.trans(List<&2, U32>, Lk.rev_onto(acc2, CE4.cb(Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsDone{}, Tar.CsZero{nl}), d)), Lk.rev_onto(acc2, BL.zeros(U32.to_nat(nl))), V,
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(acc2, z), CE4.cb(Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsDone{}, Tar.CsZero{nl}), d), BL.zeros(U32.to_nat(nl)), ec),
                    ZREST(acc, TN, U32.to_nat(left), U32.to_nat(nl), V, e1, e2, hV))
                  %AW.zr(D, TN, acc) : R(Tar.cf_go(p, U32.is_lt(np, limit), Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsDone{}, Tar.CsZero{nl}), Words.Sink{Arr.AR.toArr(_), U32.shln(1, D), np}, limit), D, d, V, limit)
                  ih(U32.is_lt(np, limit), Bool.pick(Tar.Cs, U32.is_eq(nl, 0), Tar.CsDone{}, Tar.CsZero{nl}), acc2, np, hP2, hl2, hs2, hV2)

def ZSTEP_Z(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, +p: Nat, ih: IH(p, D, d, V, limit), +acc: List<&2, U32>, +pp: U32, +left: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool}, +hV: {Lk.rev_onto(acc, BL.zeros(U32.to_nat(left))) == V : List<&2, U32>})
    -> R(Tar.cf_go(1n+p, True{}, Tar.CsZero{left}, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  ZS2_Z(D, d, V, limit, p, ih, acc, pp, left, hP, hl, hV, CE4.PT(left, pp, limit, hl), ZN_Z(U32.is_eq((left - CE4.ptk(left, pp, limit) : U32), 0), (left - CE4.ptk(left, pp, limit) : U32), d, limit, {==}))

# A head (CsHead)
# ---------------

# the position after a head that went in: nothing more (size 0) or its
# data from 0, and what it owes
def HN0(+size: U64.U64) -> {Nat.is_lt(U64.to_nat(U64.zero()), 1n+U64.to_nat(size)) == True{} : Bool}:
  %Equal.sym(Nat, U64.to_nat(U64.zero()), 0n, Z64()) : {Nat.is_lt(_, 1n+U64.to_nat(size)) == True{} : Bool}
  {==}

def HN1(+size: U64.U64, +d: List<&2, U32>) -> {BL.app(List.drop(&2, U32, d, U64.to_nat(U64.zero())), BL.zeros(U32.to_nat(Ustar.padding(size)))) == BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(size)))) : List<&2, U32>}:
  +Z = BL.zeros(U32.to_nat(Ustar.padding(size)))
  %Equal.sym(Nat, U64.to_nat(U64.zero()), 0n, Z64()) : {BL.app(List.drop(&2, U32, d, _), Z) == BL.app(d, Z) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>, x => BL.app(x, Z), List.drop(&2, U32, d, 0n), d, DROP0(d))

def HNT(z: Bool, +fd: U32, +size: U64.U64, +path: String, +d: List<&2, U32>, +limit: U32) -> Type:
  Sigma<&1, &1, CE4.srcok(Bool.pick(Tar.Cs, z, Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), d, limit), _ => {CE4.cb(Bool.pick(Tar.Cs, z, Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), d) == CE4.dz(z, size, d) : List<&2, U32>}>

def HN(z: Bool, +fd: U32, +size: U64.U64, +path: String, +d: List<&2, U32>, +limit: U32, +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat}) -> HNT(z, fd, size, path, d, limit):
  match z:
    case True{}:
      (Unit{}, {==})
    case False{}:
      ((hdl, HN0(size)), HN1(size, d))

def HT(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(limit)), Lk.Bd(D)) == True{} : Bool},
    +p: Nat, ih: IH(p, D, d, V, limit), +acc: List<&2, U32>, +pp: U32,
    +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool},
    +hV: {Lk.rev_onto(acc, CE4.cb(Tar.CsHead{h, len, fd, size, path}, d)) == V : List<&2, U32>},
    +hc: {U32.is_le((pp + len : U32), limit) == True{} : Bool},
    +hlen: {U32.to_nat(len) == Pk.lenn(BL.str_bytes(h)) : Nat},
    +hbs: {BL.bytes(BL.str_bytes(h)) == BL.str_bytes(h) : List<&2, U32>},
    +hlim: {Nat.is_lt(Nat.add(U32.to_nat(limit), U32.to_nat(len)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool},
    hn: HNT(U64.is_zero(size), fd, size, path, d, limit))
    -> R(Tar.cf_go(p, U32.is_lt((pp + len : U32), limit), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), Words.put_str(h, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp}), limit), D, d, V, limit):
  match hn:
    case (hs2, +ec):
      +Ln = U32.to_nat(len)
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(limit)
      +sb = BL.str_bytes(h)
      +nx = (pp + len : U32)
      +acc2 = Lk.rev_onto(sb, acc)
      +S = Pk.lenn(acc2)
      +hPL = Nt.le.lt(Nat.add(P, Ln), Nat.add(Lim, Ln), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(P, Lim, Ln, hl), hlim)
      +eNx = Arr.BP.U.add(pp, len, hPL)
      +hf2 = Nt.not.t(Nat.is_lt(Lim, U32.to_nat(nx)), Equal.trans(Bool, True{}, U32.is_le(nx, limit), Bool.not(Nat.is_lt(Lim, U32.to_nat(nx))), Equal.sym(Bool, U32.is_le(nx, limit), True{}, hc), Arr.BP.U.le(nx, limit)))
      +hfit = Nt.le.rw(Nat.add(P, Ln), U32.to_nat(nx), Lim, Equal.sym(Nat, U32.to_nat(nx), Nat.add(P, Ln), eNx), Nt.nlt.le(U32.to_nat(nx), Lim, hf2))
      +eS = Equal.trans(Nat, S, Nat.add(Pk.lenn(sb), Pk.lenn(acc)), Nat.add(P, Ln), Lk.ro.len(sb, acc), ESW(Ln, P, Pk.lenn(sb), Pk.lenn(acc), hlen, hP))
      +h16 = Nt.le.lt(Nat.add(16n, Nat.add(P, Ln)), Nat.add(16n, Lim), Lk.Bd(D), Nt.add.le.r(16n, Nat.add(P, Ln), Lim, hfit), hB)
      +hb16 = Nt.lt.rw(Nat.add(16n, S), Nat.add(16n, Nat.add(P, Ln)), Lk.Bd(D), Equal.cong(Nat, Nat, z => Nat.add(16n, z), S, Nat.add(P, Ln), eS), h16)
      +hbS = Nt.lt.k(16n, S, Lk.Bd(D), hb16)
      +eW = AW2.ps.ok(D, hd, h2, h, acc, pp, hP, hbs, hb16)
      +hP2 = Lk.posn.ok(D, h2, sb, acc, pp, hP, hbS)
      +hl2 = Nt.le.rw(U32.to_nat(Lk.posn(sb, pp)), S, Lim, hP2, Nt.le.rw(S, Nat.add(P, Ln), Lim, eS, hfit))
      +hV2 = Equal.trans(List<&2, U32>, Lk.rev_onto(acc2, CE4.cb(Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), d)), Lk.rev_onto(acc2, CE4.dz(U64.is_zero(size), size, d)), V,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(acc2, z), CE4.cb(Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), d), CE4.dz(U64.is_zero(size), size, d), ec),
        Equal.trans(List<&2, U32>, Lk.rev_onto(acc2, CE4.dz(U64.is_zero(size), size, d)), Lk.rev_onto(acc, BL.app(sb, CE4.dz(U64.is_zero(size), size, d))), V, CE4.RR(sb, acc, CE4.dz(U64.is_zero(size), size, d)), hV))
      %Equal.sym(Words.Sink, Words.put_str(h, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp}), Words.Sink{Arr.AR.toArr(Pk.packr(D, acc2)), U32.shln(1, D), Lk.posn(sb, pp)}, eW) : R(Tar.cf_go(p, U32.is_lt(nx, limit), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), _, limit), D, d, V, limit)
      ih(U32.is_lt(nx, limit), Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), acc2, Lk.posn(sb, pp), hP2, hl2, hs2, hV2)

def HSTEPc(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(limit)), Lk.Bd(D)) == True{} : Bool},
    +p: Nat, ih: IH(p, D, d, V, limit), +acc: List<&2, U32>, +pp: U32,
    +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool},
    c: Bool, +hc: {U32.is_le((pp + len : U32), limit) == c : Bool},
    hs: CE4.srcok(Tar.CsHead{h, len, fd, size, path}, d, limit),
    +hV: {Lk.rev_onto(acc, CE4.cb(Tar.CsHead{h, len, fd, size, path}, d)) == V : List<&2, U32>})
    -> R(Tar.cf_go(p, Bool.and(c, U32.is_lt((pp + len : U32), limit)), Tar.cs_after(c, h, len, fd, size, path), Tar.cs_put(c, h, Words.Sink{Arr.AR.toArr(Pk.packr(D, acc)), U32.shln(1, D), pp}), limit), D, d, V, limit):
  match c:
    case False{}:
      ih(False{}, Tar.CsHead{h, len, fd, size, path}, acc, pp, hP, hl, hs, hV)
    case True{}:
      match hs:
        case (+hlen, r1):
          match r1:
            case (+hbs, r2):
              match r2:
                case (+hlim, +hdl):
                  HT(D, d, V, limit, hd, h2, hB, p, ih, acc, pp, h, len, fd, size, path, hP, hl, hV, hc, hlen, hbs, hlim, HN(U64.is_zero(size), fd, size, path, d, limit, hdl))

# A data step (CsData)
# --------------------

def DE1(+d: List<&2, U32>, +S: Nat, +AT: Nat, +Z: List<&2, U32>, +eAS: {AT == S : Nat}, +hdl: {Pk.lenn(d) == S : Nat}) -> {Z == BL.app(List.drop(&2, U32, d, AT), Z) : List<&2, U32>}:
  %Equal.sym(Nat, AT, S, eAS) : {Z == BL.app(List.drop(&2, U32, d, _), Z) : List<&2, U32>}
  %hdl : {Z == BL.app(List.drop(&2, U32, d, _), Z) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, List.drop(&2, U32, d, Pk.lenn(d)), [], DROPN(d)) : {Z == BL.app(_, Z) : List<&2, U32>}
  {==}

# the position after a pread of take: the padding (at + take is the size)
# or more data
def DNT(c: Bool, +fd: U32, +size: U64.U64, +nat: U64.U64, +path: String, +d: List<&2, U32>, +limit: U32, +AT: Nat) -> Type:
  Sigma<&1, &1, CE4.srcok(Bool.pick(Tar.Cs, c, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, nat, path}), d, limit), _ => {CE4.cb(Bool.pick(Tar.Cs, c, Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, nat, path}), d) == BL.app(List.drop(&2, U32, d, AT), BL.zeros(U32.to_nat(Ustar.padding(size)))) : List<&2, U32>}>

def DN(c: Bool, +fd: U32, +size: U64.U64, +nat: U64.U64, +path: String, +d: List<&2, U32>, +limit: U32, +AT: Nat,
    +hc: {U64.eq(nat, size) == c : Bool}, +eNat: {U64.to_nat(nat) == AT : Nat}, +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat}, +hAT: {Nat.is_lt(AT, 1n+U64.to_nat(size)) == True{} : Bool})
    -> DNT(c, fd, size, nat, path, d, limit, AT):
  match c:
    case True{}:
      +S = U64.to_nat(size)
      +eq = NEQ(U64.to_nat(nat), S, Equal.trans(Bool, Nat.is_eq(U64.to_nat(nat), S), U64.eq(nat, size), True{}, Equal.sym(Bool, U64.eq(nat, size), Nat.is_eq(U64.to_nat(nat), S), UP.EQ(nat, size)), hc))
      +eAS = Equal.trans(Nat, AT, U64.to_nat(nat), S, Equal.sym(Nat, U64.to_nat(nat), AT, eNat), eq)
      (Unit{}, DE1(d, S, AT, BL.zeros(U32.to_nat(Ustar.padding(size))), eAS, hdl))
    case False{}:
      +Z = BL.zeros(U32.to_nat(Ustar.padding(size)))
      ((hdl, Nt.le.rw(U64.to_nat(nat), AT, U64.to_nat(size), eNat, hAT)), Equal.cong(Nat, List<&2, U32>, x => BL.app(List.drop(&2, U32, d, x), Z), U64.to_nat(nat), AT, eNat))

def DV(+acc: List<&2, U32>, +d: List<&2, U32>, +A: Nat, +TN: Nat, +Z: List<&2, U32>, +V: List<&2, U32>, +hV: {Lk.rev_onto(acc, BL.app(List.drop(&2, U32, d, A), Z)) == V : List<&2, U32>})
    -> {Lk.rev_onto(acc, BL.app(List.take(&2, U32, List.drop(&2, U32, d, A), TN), BL.app(List.drop(&2, U32, d, Nat.add(A, TN)), Z))) == V : List<&2, U32>}:
  +X = List.drop(&2, U32, d, A)
  %DD(d, A, TN) : {Lk.rev_onto(acc, BL.app(List.take(&2, U32, X, TN), BL.app(_, Z))) == V : List<&2, U32>}
  Equal.trans(List<&2, U32>, Lk.rev_onto(acc, BL.app(List.take(&2, U32, X, TN), BL.app(List.drop(&2, U32, X, TN), Z))), Lk.rev_onto(acc, BL.app(X, Z)), V,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(acc, z), BL.app(List.take(&2, U32, X, TN), BL.app(List.drop(&2, U32, X, TN), Z)), BL.app(X, Z), TDZ(X, TN, Z)), hV)

def DT(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, +p: Nat, +acc: List<&2, U32>, +pp: U32,
    +fd: U32, +size: U64.U64, +at: U64.U64, +path: String,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool},
    +hV: {Lk.rev_onto(acc, CE4.cb(Tar.CsData{fd, size, at, path}, d)) == V : List<&2, U32>},
    +eNp: {U32.to_nat((pp + U64.clamp(U64.sub(size, at), (limit - pp : U32)) : U32)) == Nat.add(U32.to_nat(pp), U32.to_nat(U64.clamp(U64.sub(size, at), (limit - pp : U32)))) : Nat},
    +hPT: {Nat.is_lt(Nat.add(U32.to_nat(pp), U32.to_nat(U64.clamp(U64.sub(size, at), (limit - pp : U32)))), 1n+U32.to_nat(limit)) == True{} : Bool},
    +hAT: {Nat.is_lt(Nat.add(U64.to_nat(at), U32.to_nat(U64.clamp(U64.sub(size, at), (limit - pp : U32)))), 1n+U64.to_nat(size)) == True{} : Bool},
    +hdl: {Pk.lenn(d) == U64.to_nat(size) : Nat},
    dn: DNT(U64.eq(U64.add_u32(at, U64.clamp(U64.sub(size, at), (limit - pp : U32))), size), fd, size, U64.add_u32(at, U64.clamp(U64.sub(size, at), (limit - pp : U32))), path, d, limit, Nat.add(U64.to_nat(at), U32.to_nat(U64.clamp(U64.sub(size, at), (limit - pp : U32))))))
    -> R(Tar.cf_go(1n+p, True{}, Tar.CsData{fd, size, at, path}, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  match dn:
    case (hs2, +ec):
      +A = U64.to_nat(at)
      +S = U64.to_nat(size)
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(limit)
      +sub = U64.sub(size, at)
      +room = (limit - pp : U32)
      +take = U64.clamp(sub, room)
      +TN = U32.to_nat(take)
      +nat = U64.add_u32(at, take)
      +np = (pp + take : U32)
      +Z = BL.zeros(U32.to_nat(Ustar.padding(size)))
      +hV2 = Equal.trans(List<&2, U32>,
        Lk.rev_onto(acc, BL.app(List.take(&2, U32, List.drop(&2, U32, d, A), TN), CE4.cb(Bool.pick(Tar.Cs, U64.eq(nat, size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, nat, path}), d))),
        Lk.rev_onto(acc, BL.app(List.take(&2, U32, List.drop(&2, U32, d, A), TN), BL.app(List.drop(&2, U32, d, Nat.add(A, TN)), Z))), V,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.rev_onto(acc, BL.app(List.take(&2, U32, List.drop(&2, U32, d, A), TN), z)), CE4.cb(Bool.pick(Tar.Cs, U64.eq(nat, size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, nat, path}), d), BL.app(List.drop(&2, U32, d, Nat.add(A, TN)), Z), ec),
        DV(acc, d, A, TN, Z, V, hV))
      (acc, ({==}, ({==}, (hP, (eNp, (Nt.le.rw(U32.to_nat(np), Nat.add(P, TN), Lim, eNp, hPT), (Nt.le.rwb(Nat.add(A, TN), S, Pk.lenn(d), Equal.sym(Nat, Pk.lenn(d), S, hdl), hAT), (hs2, hV2))))))))

def DSTEP(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32, +p: Nat, +acc: List<&2, U32>, +pp: U32,
    +fd: U32, +size: U64.U64, +at: U64.U64, +path: String,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool},
    hs: CE4.srcok(Tar.CsData{fd, size, at, path}, d, limit),
    +hV: {Lk.rev_onto(acc, CE4.cb(Tar.CsData{fd, size, at, path}, d)) == V : List<&2, U32>})
    -> R(Tar.cf_go(1n+p, True{}, Tar.CsData{fd, size, at, path}, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  match hs:
    case (+hdl, +ha):
      +A = U64.to_nat(at)
      +S = U64.to_nat(size)
      +P = U32.to_nat(pp)
      +Lim = U32.to_nat(limit)
      +sub = U64.sub(size, at)
      +room = (limit - pp : U32)
      +take = U64.clamp(sub, room)
      +TN = U32.to_nat(take)
      +nat = U64.add_u32(at, take)
      +np = (pp + take : U32)
      +Z = BL.zeros(U32.to_nat(Ustar.padding(size)))
      +eSub = UP.SUB(size, at, Nt.le.flip(A, S, ha))
      +eR = Arr.BP.U.sub(limit, pp, Nt.le.flip(P, Lim, hl))
      +eT = CLAMP(sub, room)
      +hT1 = Nt.le.rwb(TN, U64.to_nat(sub), Nat.sub(S, A), eSub, Nt.le.rw(TN, Nat.min(U64.to_nat(sub), U32.to_nat(room)), U64.to_nat(sub), eT, MINL(U64.to_nat(sub), U32.to_nat(room))))
      +hT2 = Nt.le.rwb(TN, U32.to_nat(room), Nat.sub(Lim, P), eR, Nt.le.rw(TN, Nat.min(U64.to_nat(sub), U32.to_nat(room)), U32.to_nat(room), eT, MINR(U64.to_nat(sub), U32.to_nat(room))))
      +hAT = ASLE(A, S, TN, hT1, ha)
      +hPT = ASLE(P, Lim, TN, hT2, hl)
      +eNp = Arr.BP.U.add(pp, take, Nt.le.lt(Nat.add(P, TN), Lim, Arr.C4.Nat.up(32n, 1n), hPT, Nt.u.val(limit)))
      +eNat = UP.ADDU32FIT(at, take, Nt.le.lt(Nat.add(A, TN), S, U64.up(64n, 1n), hAT, UP.VAL(size)))
      DT(D, d, V, limit, p, acc, pp, fd, size, at, path, hP, hl, hV, eNp, hPT, hAT, hdl, DN(U64.eq(nat, size), fd, size, nat, path, d, limit, Nat.add(A, TN), {==}, eNat, hdl, hAT))

# The fill
# --------

def CFG(+D: Nat, +d: List<&2, U32>, +V: List<&2, U32>, +limit: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool},
    +hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(limit)), Lk.Bd(D)) == True{} : Bool},
    fuel: Nat, more: Bool, src: Tar.Cs, +acc: List<&2, U32>, +pp: U32,
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(limit)) == True{} : Bool},
    hs: CE4.srcok(src, d, limit), +hV: {Lk.rev_onto(acc, CE4.cb(src, d)) == V : List<&2, U32>})
    -> R(Tar.cf_go(fuel, more, src, CE4.snk(D, acc, pp), limit), D, d, V, limit):
  match fuel more src:
    case 0n False{} Tar.CsNext{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n False{} Tar.CsHead{h, len, fd, size, path}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n False{} Tar.CsData{fd, size, at, path}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n False{} Tar.CsPad{left}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n False{} Tar.CsZero{left}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n False{} Tar.CsDone{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n True{} Tar.CsNext{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n True{} Tar.CsHead{h, len, fd, size, path}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n True{} Tar.CsData{fd, size, at, path}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n True{} Tar.CsPad{left}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n True{} Tar.CsZero{left}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 0n True{} Tar.CsDone{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p False{} Tar.CsNext{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p False{} Tar.CsHead{h, len, fd, size, path}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p False{} Tar.CsData{fd, size, at, path}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p False{} Tar.CsPad{left}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p False{} Tar.CsZero{left}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p False{} Tar.CsDone{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p True{} Tar.CsNext{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+p True{} Tar.CsDone{}:
      (acc, (pp, ({==}, (hP, (hl, (hs, hV))))))
    case 1n+(+p) True{} Tar.CsHead{+h, +len, +fd, +size, +path}:
      HSTEPc(D, d, V, limit, hd, h2, hB, p, m => s => a2 => q2 => hP2 => hl2 => hs2 => hV2 => CFG(D, d, V, limit, hd, h2, hB, p, m, s, a2, q2, hP2, hl2, hs2, hV2), acc, pp, h, len, fd, size, path, hP, hl, U32.is_le((pp + len : U32), limit), {==}, hs, hV)
    case 1n+(+p) True{} Tar.CsData{+fd, +size, +at, +path}:
      DSTEP(D, d, V, limit, p, acc, pp, fd, size, at, path, hP, hl, hs, hV)
    case 1n+(+p) True{} Tar.CsPad{+left}:
      ZSTEP_P(D, d, V, limit, p, m => s => a2 => q2 => hP2 => hl2 => hs2 => hV2 => CFG(D, d, V, limit, hd, h2, hB, p, m, s, a2, q2, hP2, hl2, hs2, hV2), acc, pp, left, hP, hl, hV)
    case 1n+(+p) True{} Tar.CsZero{+left}:
      ZSTEP_Z(D, d, V, limit, p, m => s => a2 => q2 => hP2 => hl2 => hs2 => hV2 => CFG(D, d, V, limit, hd, h2, hB, p, m, s, a2, q2, hP2, hl2, hs2, hV2), acc, pp, left, hP, hl, hV)
