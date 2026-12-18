# walk kit, the source kit: the plain archive's window sources (the
# standard input CIn, the archive file CFile) as one closed Data sum Sr (as
# wk0's sink: a function-typed kit is linear), read by
#   ssrc / seof / sbase / snext: the source term, its eof flag (the file's:
#     xf4 eof(sz, base, n)), its base, the source after a refill;
#   SWJ(r, T, t, n, inp, S): the window invariant at either source: rl45 WJ
#     / xf7 WJF are one common prefix (perfect T, window ++ unread bytes ==
#     S, t <= n <= wcap) and a per-source tail STL that a write of the
#     window (t moving) keeps; SWJ at SrI{..} is WJ, at SrF{..} WJF over
#     the bytes inp, by computation;
#   SF(r, inp): the source's fact on the input (stdin: |inp| < 2^64; the
#     file: fsize == |inp|);
#   SKW: a size-0 skip is the look at the next head, at ANY source (gzip
#     too: hw is the source's window) and verbose flag (rl56, rl143, xf29,
#     xf44, xg31, xg41, wk8);
# and ls9's fuel and measure arithmetic (MINL, RM, FL0-FL2, MK).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ./sk1.bend as SK1
import ./rl37.bend as RL37
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./ls8.bend as L8
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# The sources
# -----------

# the window source: stdin (CIn) or the archive file (CFile)
type Sr is Data:
  SrI{base: U64.U64, eof: Bool, ip: String}
  SrF{base: U64.U64, sz: U64.U64, ip: U32}

def ssrc(+r: Sr, +n: U32) -> Tar.Src:
  match r:
    case SrI{base, eof, ip}:
      Tar.CIn{n, base, eof, ip}
    case SrF{base, sz, ip}:
      Tar.CFile{n, base, sz, ip}

def seof(+r: Sr, +n: U32) -> Bool:
  match r:
    case SrI{base, eof, ip}:
      eof
    case SrF{base, sz, ip}:
      XF4.eof(sz, base, n)

def sbase(+r: Sr) -> U64.U64:
  match r:
    case SrI{base, eof, ip}:
      base
    case SrF{base, sz, ip}:
      base

# the source after a refill to base2 (stdin: its eof flag eof2)
def snext(+r: Sr, +base2: U64.U64, +eof2: Bool) -> Sr:
  match r:
    case SrI{base, eof, ip}:
      SrI{base2, eof2, ip}
    case SrF{base, sz, ip}:
      SrF{base2, sz, ip}

# The window invariant
# --------------------

# the per-source tail (rl45 WJ's hB, eofok; xf7 WJF's hfw, hl, hbs)
def STL(+r: Sr, +T: Arr.D.BT, +n: U32, +inp: List<&2, U32>) -> Type:
  match r:
    case SrI{base, eof, ip}:
      Sigma<&1, &1, {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool}, hB =>
      RL45.eofok(eof, RL43.bin(inp, base, n))>
    case SrF{base, sz, ip}:
      Sigma<&1, &1, {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, inp, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>}, hfw =>
      Sigma<&1, &1, {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(n)) == False{} : Bool}, hl =>
      {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool}>>

def SWJ(+r: Sr, +T: Arr.D.BT, +t: U32, +n: U32, +inp: List<&2, U32>, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, {Arr.AR.perf(18n, T) == True{} : Bool}, hp =>
  Sigma<&1, &1, {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, sbase(r), n)) == S : List<&2, U32>}, hJ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool}, htn =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}, hN =>
  STL(r, T, n, inp)>>>>

# The window invariant at either source, by parts (a whole-type conversion
# between WJ / WJF and SWJ overflows the stock checker's stack)
# ---------------------------------------------------------------------

def IWJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +inp: List<&2, U32>, +S: List<&2, U32>, w: RL45.WJ(T, t, n, base, eof, inp, S))
    -> SWJ(SrI{base, eof, ip}, T, t, n, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      (hp, (hJ, (htn, (hN, (hB, he)))))

def FWJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +inp: List<&2, U32>, +S: List<&2, U32>, w: XF7.WJF(T, t, n, base, sz, inp, S))
    -> SWJ(SrF{base, sz, ip}, T, t, n, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hfw, w5):
                      match w5:
                        case (+hl, +hbs):
                          (hp, (hJ, (htn, (hN, (hfw, (hl, hbs))))))

def SWJI(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +inp: List<&2, U32>, +S: List<&2, U32>, w: SWJ(SrI{base, eof, ip}, T, t, n, inp, S))
    -> RL45.WJ(T, t, n, base, eof, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, tl):
                  match tl:
                    case (+hB, he):
                      RL45.MKWJ(T, t, n, base, eof, inp, S, hp, hJ, htn, hN, hB, he)

def SWJF(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +inp: List<&2, U32>, +S: List<&2, U32>, w: SWJ(SrF{base, sz, ip}, T, t, n, inp, S))
    -> XF7.WJF(T, t, n, base, sz, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, tl):
                  match tl:
                    case (+hfw, t1):
                      match t1:
                        case (+hl, +hbs):
                          XF7.MKWJF(T, t, n, base, sz, inp, S, hp, hJ, htn, hN, hfw, hl, hbs)

# the same at a refilled source snext(r, base, eof) (a conversion between
# SWJ(snext(..)) and SWJ(Sr{..}) overflows the stock checker's stack too)
def IWJN(+b0: U64.U64, +e0: Bool, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +inp: List<&2, U32>, +S: List<&2, U32>, w: RL45.WJ(T, t, n, base, eof, inp, S))
    -> SWJ(snext(SrI{b0, e0, ip}, base, eof), T, t, n, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hB, he):
                      (hp, (hJ, (htn, (hN, (hB, he)))))


def FWJN(+b0: U64.U64, +e0: Bool, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +inp: List<&2, U32>, +S: List<&2, U32>, w: XF7.WJF(T, t, n, base, sz, inp, S))
    -> SWJ(snext(SrF{b0, sz, ip}, base, e0), T, t, n, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, w4):
                  match w4:
                    case (+hfw, w5):
                      match w5:
                        case (+hl, +hbs):
                          (hp, (hJ, (htn, (hN, (hfw, (hl, hbs))))))


def SWJIN(+b0: U64.U64, +e0: Bool, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +inp: List<&2, U32>, +S: List<&2, U32>, w: SWJ(snext(SrI{b0, e0, ip}, base, eof), T, t, n, inp, S))
    -> RL45.WJ(T, t, n, base, eof, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, tl):
                  match tl:
                    case (+hB, he):
                      RL45.MKWJ(T, t, n, base, eof, inp, S, hp, hJ, htn, hN, hB, he)

def SWJFN(+b0: U64.U64, +e0: Bool, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +inp: List<&2, U32>, +S: List<&2, U32>, w: SWJ(snext(SrF{b0, sz, ip}, base, e0), T, t, n, inp, S))
    -> XF7.WJF(T, t, n, base, sz, inp, S):
  match w:
    case (+hp, w1):
      match w1:
        case (+hJ, w2):
          match w2:
            case (+htn, w3):
              match w3:
                case (+hN, tl):
                  match tl:
                    case (+hfw, t1):
                      match t1:
                        case (+hl, +hbs):
                          XF7.MKWJF(T, t, n, base, sz, inp, S, hp, hJ, htn, hN, hfw, hl, hbs)

# the source's fact on the input: the file's size (stdin's bound len(inp) <
# 2^64 is a separate hypothesis hI of wk9: a 2^64 in a type reached by
# unfolding a definition makes the stock checker overflow its stack)
def SF(+r: Sr, +inp: List<&2, U32>) -> Type:
  match r:
    case SrI{base, eof, ip}:
      Unit
    case SrF{base, sz, ip}:
      {U64.to_nat(sz) == List.length(&2, U32, inp) : Nat}

# The skip of nothing
# -------------------

# a size-0 skip at ANY source (stdin, file, gzip; hw: its window) and
# verbose flag v
def SKW(+v: Bool, +f2: Nat, +o2: U64.U64, +size: U64.U64, +s0: U32, +T: Arr.D.BT, -src: Tar.Src, +n: U32, +eof: Bool, +x: Tar.Xs, -mw: Tar.Mw,
    +hw: {Tar.src_win(src) == (src, n, eof) : Tar.Src & U32 & Bool},
    +hz: {U64.is_zero(size) == True{} : Bool})
    -> {Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), src}, x, v), mw)
        == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), src}, x, v), mw) : Tar.Mt}:
  %Equal.sym(Tar.Src & U32 & Bool, Tar.src_win(src), (src, n, eof), hw) : {Tar.m_turn(Tar.pl_go(f2, o2, Tar.win_go(_, Tar.WSkip{size, s0, Ustar.padding(size)}, Arr.AR.toArr(T), f2, o2, x, v), x, v), mw) == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), src}, x, v), mw) : Tar.Mt}
  %Equal.sym(Bool, U64.is_zero(size), True{}, hz) : {Tar.m_turn(Tar.pl_go(f2, o2, Tar.sk_go(_, U32.is_eq(U64.clamp(size, Tar.room_at(s0, n)), 0), eof, size, U64.clamp(size, Tar.room_at(s0, n)), s0, Ustar.padding(size), Arr.AR.toArr(T), src, f2, o2, x, v), x, v), mw) == Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{Tar.WHead{(s0 + Ustar.padding(size) : U32)}, Arr.AR.toArr(T), src}, x, v), mw) : Tar.Mt}
  {==}

# the window of either source
def SRW(+r: Sr, +n: U32) -> {Tar.src_win(ssrc(r, n)) == (ssrc(r, n), n, seof(r, n)) : Tar.Src & U32 & Bool}:
  match r:
    case SrI{base, eof, ip}:
      {==}
    case SrF{base, sz, ip}:
      {==}

# Fuel and measure (ls9's)
# -------------------------

def MINL(a: Nat, b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a b:
    case 0n y:
      {==}
    case 1n+q 0n:
      {==}
    case 1n+q 1n+y:
      MINL(q, y)

def NB2(b: Bool) -> {Nat.is_lt(L8.nb(b), 2n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the room is at most n - t (0 past the window's end)
def RM.b(b: Bool, +t: U32, +n: U32, +h: {U32.is_lt(t, n) == b : Bool}) -> {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(t))) == True{} : Bool}:
  match b:
    case True{}:
      Nt.le.rw(U32.to_nat(Tar.room_at(t, n)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), RL45.ROOMN(t, n, h), Nt.le.refl(Nat.sub(U32.to_nat(n), U32.to_nat(t))))
    case False{}:
      %Equal.sym(Bool, U32.is_lt(t, n), False{}, h) : {Nat.is_lt(U32.to_nat(Tar.pick(_, (n - t : U32), 0)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(t))) == True{} : Bool}
      {==}

def RM(+t: U32, +n: U32) -> {Nat.is_lt(U32.to_nat(Tar.room_at(t, n)), 1n+Nat.sub(U32.to_nat(n), U32.to_nat(t))) == True{} : Bool}:
  RM.b(U32.is_lt(t, n), t, n, {==})

# fuel: what the fs layer leaves is enough for the data loop, and the total
def FL1(+Gn: Nat, +X: Nat, +L: Nat, +c: Nat, +Y: Nat, +hL: {Nat.is_lt(Nat.add(Gn, X), L) == True{} : Bool}, +hc: {Nat.is_lt(c, 1n+Gn) == True{} : Bool},
    +hw: {Nat.is_lt(L, 1n+Nat.add(c, Y)) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  +h1 = Nt.lt.le(L, Nat.add(Gn, X), Nat.add(c, Y), hL, hw)
  +h2 = Nt.le.lt(Nat.add(c, X), Nat.add(Gn, X), Nat.add(c, Y), Nt.add.le.l(c, Gn, X, hc), h1)
  Nt.lt.addl.inv(c, X, Y, h2)

def FL0(+Gn: Nat, +X: Nat, +L: Nat, +c: Nat, +hL: {Nat.is_lt(Nat.add(Gn, X), L) == True{} : Bool}, +hc: {Nat.is_lt(c, 1n+Gn) == True{} : Bool})
    -> {Nat.is_lt(c, 1n+L) == True{} : Bool}:
  +h1 = Nt.le.trans(c, Gn, Nat.add(Gn, X), hc, Nt.le.addr(Gn, X))
  Nt.lt.le1(c, L, Nt.le.lt(c, Nat.add(Gn, X), L, h1, hL))

def FL2(+Gn: Nat, +L: Nat, +c: Nat, +Y: Nat, +Zn: Nat, +hc: {Nat.is_lt(c, 1n+Gn) == True{} : Bool},
    +hw: {Nat.is_lt(L, 1n+Nat.add(c, Y)) == True{} : Bool}, +hd: {Nat.is_lt(Y, Zn) == True{} : Bool}) -> {Nat.is_lt(L, Nat.add(Gn, Zn)) == True{} : Bool}:
  +h1 = Nt.le.lt(L, Nat.add(c, Y), Nat.add(c, Zn), hw, Nt.lt.addl(c, Y, Zn, hd))
  Nt.lt.le(Nat.add(c, Zn), L, Nat.add(Gn, Zn), h1, Nt.add.le.l(c, Gn, Zn, hc))

# the measure at the loop's start
def MK(+b: Bool, +l: Nat, +s: Nat, +h: {Nat.is_lt(l, 1n+s) == True{} : Bool}) -> {Nat.is_lt(Nat.add(L8.nb(b), Nat.double(l)), Nat.add(2n, Nat.double(s))) == True{} : Bool}:
  Nt.lt.add2(L8.nb(b), 2n, Nat.double(l), Nat.double(s), NB2(b), Nt.DM(l, s, h))
