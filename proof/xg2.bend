# bridge-xgz, layer 2: reached reader states as Data traces. gzip-frame's
# Sc.Reach<z, lim, v> is a Type (it holds states), and the library laws
# (source_complete_any, gzr1's AW/AF steps) CONSUME the state and its
# proof: a walk that needs the law at a state AND the state to go on
# cannot hold both (gzr1's CP2 rebuilds one copy; two proofs never close).
# A trace (Tr, Data: the start's k0/cin/d, then each window drop s, yield,
# feed) is copyable; run(z, lim, t) recomputes its state, valid(z, lim, t)
# checks each step's status, and RCH builds a fresh Reach proof of
# run(z, lim, t) as often as wanted. tmoves/tbase are the trace's moves and
# base: MVE/BSE, sched's moves/base of RCH's proof.
import Base
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

type Tr is Data:
  TStart{k0: U32, cin: U32, d: Nat}
  TWin{t: Tr, s: U32}
  TYield{t: Tr}
  TFeed{t: Tr}

def run(+z: List<&2, U32>, +lim: U32, t: Tr) -> Sc.Sv:
  match t:
    case TStart{+k0, +cin, +d}:
      Sc.start(z, k0, cin, d, lim)
    case TWin{+u, +s}:
      Sc.win(run(z, lim, u), s, lim)
    case TYield{+u}:
      Sc.yield(run(z, lim, u), lim)
    case TFeed{+u}:
      Sc.feed(run(z, lim, u), z, lim)

def isfull(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RFull{}:
      True{}
    case _:
      False{}

def isgo(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case _:
      False{}

def isin(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RIn{}:
      True{}
    case _:
      False{}

def FU(st: Rr.Rs, +h: {isfull(st) == True{} : Bool}) -> {st == Rr.RFull{} : Rr.Rs}:
  match st:
    case Rr.RFull{}:
      {==}
    case Rr.RGo{}:
      Arr.C1.Bool.clash.ft({Rr.RGo{} == Rr.RFull{} : Rr.Rs}, h)
    case Rr.RIn{}:
      Arr.C1.Bool.clash.ft({Rr.RIn{} == Rr.RFull{} : Rr.Rs}, h)
    case Rr.RDone{}:
      Arr.C1.Bool.clash.ft({Rr.RDone{} == Rr.RFull{} : Rr.Rs}, h)
    case Rr.RBadCrc{}:
      Arr.C1.Bool.clash.ft({Rr.RBadCrc{} == Rr.RFull{} : Rr.Rs}, h)
    case Rr.RBadSize{}:
      Arr.C1.Bool.clash.ft({Rr.RBadSize{} == Rr.RFull{} : Rr.Rs}, h)
    case Rr.RBadData{}:
      Arr.C1.Bool.clash.ft({Rr.RBadData{} == Rr.RFull{} : Rr.Rs}, h)

def GO(st: Rr.Rs, +h: {isgo(st) == True{} : Bool}) -> {st == Rr.RGo{} : Rr.Rs}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      Arr.C1.Bool.clash.ft({Rr.RFull{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RIn{}:
      Arr.C1.Bool.clash.ft({Rr.RIn{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RDone{}:
      Arr.C1.Bool.clash.ft({Rr.RDone{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RBadCrc{}:
      Arr.C1.Bool.clash.ft({Rr.RBadCrc{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RBadSize{}:
      Arr.C1.Bool.clash.ft({Rr.RBadSize{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RBadData{}:
      Arr.C1.Bool.clash.ft({Rr.RBadData{} == Rr.RGo{} : Rr.Rs}, h)

def IN(st: Rr.Rs, +h: {isin(st) == True{} : Bool}) -> {st == Rr.RIn{} : Rr.Rs}:
  match st:
    case Rr.RIn{}:
      {==}
    case Rr.RFull{}:
      Arr.C1.Bool.clash.ft({Rr.RFull{} == Rr.RIn{} : Rr.Rs}, h)
    case Rr.RGo{}:
      Arr.C1.Bool.clash.ft({Rr.RGo{} == Rr.RIn{} : Rr.Rs}, h)
    case Rr.RDone{}:
      Arr.C1.Bool.clash.ft({Rr.RDone{} == Rr.RIn{} : Rr.Rs}, h)
    case Rr.RBadCrc{}:
      Arr.C1.Bool.clash.ft({Rr.RBadCrc{} == Rr.RIn{} : Rr.Rs}, h)
    case Rr.RBadSize{}:
      Arr.C1.Bool.clash.ft({Rr.RBadSize{} == Rr.RIn{} : Rr.Rs}, h)
    case Rr.RBadData{}:
      Arr.C1.Bool.clash.ft({Rr.RBadData{} == Rr.RIn{} : Rr.Rs}, h)

# the start's side conditions (sched's RStart)
def sok(+k0: U32, +cin: U32, +d: Nat) -> Bool:
  Bool.and(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), Bool.and(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0)))))

# each step taken from a state of the status it needs
def valid(+z: List<&2, U32>, +lim: U32, t: Tr) -> Bool:
  match t:
    case TStart{+k0, +cin, +d}:
      sok(k0, cin, d)
    case TWin{+u, +s}:
      Bool.and(valid(z, lim, u), isfull(Sc.status(run(z, lim, u))))
    case TYield{+u}:
      Bool.and(valid(z, lim, u), isgo(Sc.status(run(z, lim, u))))
    case TFeed{+u}:
      Bool.and(valid(z, lim, u), isin(Sc.status(run(z, lim, u))))

# a fresh proof that run(z, lim, t) is reached
def RCH(+z: List<&2, U32>, +lim: U32, t: Tr, +ok: {valid(z, lim, t) == True{} : Bool}) -> Sc.Reach<z, lim, run(z, lim, t)>:
  match t:
    case TStart{+k0, +cin, +d}:
      +a1 = Arr.BP.and.l(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), Bool.and(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0)))), ok)
      +r1 = Arr.BP.and.r(Nat.is_lt(9n, d), Bool.and(Nat.is_lt(d, 28n), Bool.and(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0)))), ok)
      +a2 = Arr.BP.and.l(Nat.is_lt(d, 28n), Bool.and(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0))), r1)
      +r2 = Arr.BP.and.r(Nat.is_lt(d, 28n), Bool.and(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0))), r1)
      +a3 = Arr.BP.and.l(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0)), r2)
      +r3 = Arr.BP.and.r(U32.is_eq(cin, U32.shln(4, d)), Bool.and(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0)), r2)
      +a4 = Arr.BP.and.l(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0), r3)
      +a5 = Arr.BP.and.r(U32.is_le(k0, (cin - 16 : U32)), U32.is_lt(1056, k0), r3)
      Sc.RStart{k0, cin, d, a1, a2, a3, a4, a5, {==}}
    case TWin{+u, +s}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isfull(Sc.status(run(z, lim, u))), ok)
      +o2 = Arr.BP.and.r(valid(z, lim, u), isfull(Sc.status(run(z, lim, u))), ok)
      Sc.RWin{run(z, lim, u), RCH(z, lim, u, o1), s, FU(Sc.status(run(z, lim, u)), o2), {==}}
    case TYield{+u}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isgo(Sc.status(run(z, lim, u))), ok)
      +o2 = Arr.BP.and.r(valid(z, lim, u), isgo(Sc.status(run(z, lim, u))), ok)
      Sc.RYield{run(z, lim, u), RCH(z, lim, u, o1), GO(Sc.status(run(z, lim, u)), o2), {==}}
    case TFeed{+u}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isin(Sc.status(run(z, lim, u))), ok)
      +o2 = Arr.BP.and.r(valid(z, lim, u), isin(Sc.status(run(z, lim, u))), ok)
      Sc.RFeed{run(z, lim, u), RCH(z, lim, u, o1), IN(Sc.status(run(z, lim, u)), o2), {==}}

# the trace's moves and base
def tmoves(+z: List<&2, U32>, +lim: U32, t: Tr) -> Nat:
  match t:
    case TStart{+k0, +cin, +d}:
      0n
    case TWin{+u, +s}:
      Nat.add(tmoves(z, lim, u), Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(run(z, lim, u)), s), 0)))
    case TYield{+u}:
      1n+tmoves(z, lim, u)
    case TFeed{+u}:
      1n+tmoves(z, lim, u)

def tbase(+z: List<&2, U32>, +lim: U32, t: Tr) -> U64.U64:
  match t:
    case TStart{+k0, +cin, +d}:
      U64.zero()
    case TWin{+u, +s}:
      U64.add_u32(tbase(z, lim, u), Rr.drop_for(Sc.wpos(run(z, lim, u)), s))
    case TYield{+u}:
      tbase(z, lim, u)
    case TFeed{+u}:
      tbase(z, lim, u)

def MVE(+z: List<&2, U32>, +lim: U32, t: Tr, +ok: {valid(z, lim, t) == True{} : Bool}) -> {Sc.moves(z, lim, run(z, lim, t), RCH(z, lim, t, ok)) == tmoves(z, lim, t) : Nat}:
  match t:
    case TStart{+k0, +cin, +d}:
      {==}
    case TWin{+u, +s}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isfull(Sc.status(run(z, lim, u))), ok)
      Equal.cong(Nat, Nat, k => Nat.add(k, Sc.moved(U32.is_eq(Rr.drop_for(Sc.wpos(run(z, lim, u)), s), 0))), Sc.moves(z, lim, run(z, lim, u), RCH(z, lim, u, o1)), tmoves(z, lim, u), MVE(z, lim, u, o1))
    case TYield{+u}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isgo(Sc.status(run(z, lim, u))), ok)
      Equal.cong(Nat, Nat, k => 1n+k, Sc.moves(z, lim, run(z, lim, u), RCH(z, lim, u, o1)), tmoves(z, lim, u), MVE(z, lim, u, o1))
    case TFeed{+u}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isin(Sc.status(run(z, lim, u))), ok)
      Equal.cong(Nat, Nat, k => 1n+k, Sc.moves(z, lim, run(z, lim, u), RCH(z, lim, u, o1)), tmoves(z, lim, u), MVE(z, lim, u, o1))

def BSE(+z: List<&2, U32>, +lim: U32, t: Tr, +ok: {valid(z, lim, t) == True{} : Bool}) -> {Sc.base(z, lim, run(z, lim, t), RCH(z, lim, t, ok)) == tbase(z, lim, t) : U64.U64}:
  match t:
    case TStart{+k0, +cin, +d}:
      {==}
    case TWin{+u, +s}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isfull(Sc.status(run(z, lim, u))), ok)
      Equal.cong(U64.U64, U64.U64, k => U64.add_u32(k, Rr.drop_for(Sc.wpos(run(z, lim, u)), s)), Sc.base(z, lim, run(z, lim, u), RCH(z, lim, u, o1)), tbase(z, lim, u), BSE(z, lim, u, o1))
    case TYield{+u}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isgo(Sc.status(run(z, lim, u))), ok)
      BSE(z, lim, u, o1)
    case TFeed{+u}:
      +o1 = Arr.BP.and.l(valid(z, lim, u), isin(Sc.status(run(z, lim, u))), ok)
      BSE(z, lim, u, o1)
