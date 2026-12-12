# tar_dies phase 3 (bridge-create 14): the definitions of the run's
# termination. im(st): the machine's own invariant (a Bool, next to C8.Q):
# the batch's settings (checked, payload between 4 and 60 chunks of
# 253952 bytes, dictionary at most 32768 bytes), and per state the fill's
# facts (a scan point: fuel >= 2, position below the limit; a read: the
# position at most the limit, more == position below it, the source a pad
# with fuel >= 4 or data with more False; a pending head: sinv). jf(st, a):
# the answer facts the step needs from J (bridge-jfact's JFACT, given
# create_ok): a scan request answered well (no stat / open / readlink
# error, no socket, not the archive itself). phi(C, st): the potential
# (C = 2^62): 3 (C - tot) + [a member descriptor open] + [no warning yet]
# + frames + per state: the batch's position + rz (2 rem + the zero
# blocks' reserve), Kb = 72 (a
# batch's writes, cr25 PARTS), Z = 22528 (the end's zero blocks, until
# the stream is in them) and a stage constant.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ./cr27.bend as C27
import ./cr28.bend as C28

# a head's bytes at most (cr26 HMAXS + S4OK: 4096 + 4 * 65536)
def HM() -> Nat:
  266240n

def bnat(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# a == b, as a Bool
def beq(a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

# The invariant
# -------------

# the batch's settings: checked, 1015808 <= payload <= 15237120, dict <= 32768
def ibx(+bx: Tar.Bx) -> Bool:
  match bx:
    case Tar.Bx{dict, crc, total, base, bad, cfg}:
      match cfg:
        case Tar.Cfg{gz, verbose, out, level, depth, cap, +payload, chk}:
          Bool.and(chk, Bool.and(Nat.is_lt(U32.to_nat(dict), 32769n), Bool.and(Nat.is_lt(1015807n, U32.to_nat(payload)), Nat.is_lt(U32.to_nat(payload), 15237121n))))

# a pending head (verbose: its line said first) is a good source
def ik(k: Tar.Sk) -> Bool:
  match k:
    case Tar.KEmit{+h, fd, size, path}:
      C28.sinv(Tar.CsHead{h, Hd.slen(h), fd, size, path}, HM())
    case _:
      True{}

# a read's source: a pad (fuel >= 4), or data not at its end with more False
def irs(+fuel: Nat, +more: Bool, src: Tar.Cs) -> Bool:
  match src:
    case Tar.CsPad{left}:
      Nat.is_lt(3n, fuel)
    case Tar.CsData{fd, +size, +at, path}:
      Bool.and(Bool.not(more), Nat.is_lt(U64.to_nat(at), U64.to_nat(size)))
    case _:
      False{}

# a read's facts against the limit L
def ird(+fuel: Nat, +more: Bool, src: Tar.Cs, +pos: U32, +L: Nat) -> Bool:
  Bool.and(Nat.is_lt(U32.to_nat(pos), 1n+L), Bool.and(beq(more, Nat.is_lt(U32.to_nat(pos), L)), irs(fuel, more, src)))

def ika(k: Tar.Ka) -> Bool:
  match k:
    case Tar.KaNext{src, dw}:
      C28.sinv(src, HM())
    case Tar.KaTrailer{}:
      True{}

def im(st: Tar.St) -> Bool:
  match st:
    case Tar.SCrHead{sc, +bx}:
      ibx(bx)
    case Tar.SScan{k, sc, fuel, ob, +bx}:
      Bool.and(ibx(bx), Bool.and(Nat.is_lt(1n, fuel), Bool.and(Nat.is_lt(U32.to_nat(C27.spos(ob)), U32.to_nat(Tar.bx_limit(bx))), ik(k))))
    case Tar.SCRead{+fuel, +more, src, cap, +pos, n, path, sc, +bx}:
      Bool.and(ibx(bx), ird(fuel, more, src, pos, U32.to_nat(Tar.bx_limit(bx))))
    case Tar.SCRd{+fuel, +more, src, a, cap, +pos, sc, +bx}:
      Bool.and(ibx(bx), ird(fuel, more, src, pos, U32.to_nat(Tar.bx_limit(bx))))
    case Tar.SCPlain{src, done, sc, +bx}:
      Bool.and(ibx(bx), C28.sinv(src, HM()))
    case Tar.SCParts{parts, k, sc, +bx}:
      Bool.and(ibx(bx), ika(k))
    case _:
      True{}

# The answer facts (from J, given create_ok)
# ----------------

def jfk(k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc) -> Bool:
  match k, a:
    case Tar.KStat{d, name, path}, Tar.AStat{k2, v, ws}:
      Bool.and(U32.is_eq(k2, 0), Bool.not(U32.is_eq(Tar.stt_t(Tar.stt_of(ws)), 7)))
    case Tar.KOpenF{path}, Tar.AKv{k2, v}:
      U32.is_eq(k2, 0)
    case Tar.KFstat{fd, path}, Tar.AStat{k2, v, ws}:
      Bool.and(U32.is_eq(k2, 0), Bool.not(Tar.sc_self(sc, Tar.stt_of(ws))))
    case Tar.KOpenD{st, path}, Tar.AKv{k2, v}:
      U32.is_eq(k2, 0)
    case Tar.KLink{st, path}, Tar.AStr{e, s}:
      U32.is_eq(e, 0)
    case k2, a2:
      True{}

def jf(st: Tar.St, a: Tar.Ans) -> Bool:
  match st:
    case Tar.SScan{k, +sc, fuel, ob, bx}:
      jfk(k, a, sc)
    case _:
      True{}

# The potential
# -------------

def KB() -> Nat:
  72n

def ZB() -> Nat:
  22528n

# the scan's part: 3 (C - tot), the member's descriptor, the warning, frames
def wsc(+C: Nat, +sc: Tar.Sc) -> Nat:
  match sc:
    case Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}:
      Nat.add(Nat.add(Nat.sub(C, U64.to_nat(tot)), Nat.double(Nat.sub(C, U64.to_nat(tot)))), Nat.add(bnat(Bool.not(U32.is_eq(open, Tar.no_fd()))), Nat.add(bnat(Bool.not(warned)), List.length(&2, Tar.Fr, frames))))

# a scan request's stage
def ks(k: Tar.Sk) -> Nat:
  match k:
    case Tar.KGo{}:
      9n
    case Tar.KErr{line}:
      10n
    case Tar.KStat{d, name, path}:
      7n
    case Tar.KOpenD{st, path}:
      6n
    case Tar.KOpenF{path}:
      5n
    case Tar.KReadD{st, fd, path}:
      5n
    case Tar.KFstat{fd, path}:
      4n
    case Tar.KLink{st, path}:
      4n
    case Tar.KUser{pm}:
      3n
    case Tar.KGroup{pm, un}:
      2n
    case Tar.KEmit{+h, fd, size, path}:
      Nat.add(10n, Nat.double(C27.rem(Tar.CsHead{h, Hd.slen(h), fd, size, path})))

# 2 rem(src) + the zero blocks' reserve (one match: a source is linear)
def rz(src: Tar.Cs) -> Nat:
  match src:
    case Tar.CsNext{}:
      ZB()
    case Tar.CsHead{h, len, fd, size, path}:
      Nat.add(Nat.double(C27.rem(Tar.CsHead{h, len, fd, size, path})), ZB())
    case Tar.CsData{fd, size, at, path}:
      Nat.add(Nat.double(C27.rem(Tar.CsData{fd, size, at, path})), ZB())
    case Tar.CsPad{left}:
      Nat.add(Nat.double(C27.rem(Tar.CsPad{left})), ZB())
    case Tar.CsZero{left}:
      Nat.double(C27.rem(Tar.CsZero{left}))
    case Tar.CsDone{}:
      0n

# a batch to come from src: its start (position 32768 at most), Kb, stage
def nb(src: Tar.Cs) -> Nat:
  Nat.add(32768n, Nat.add(rz(src), Nat.add(KB(), 10n)))

def kb(k: Tar.Ka) -> Nat:
  match k:
    case Tar.KaTrailer{}:
      1n
    case Tar.KaNext{src, dw}:
      nb(src)

def phi(+C: Nat, st: Tar.St) -> Nat:
  match st:
    case Tar.SCrHead{+sc, bx}:
      Nat.add(wsc(C, sc), Nat.add(32768n, Nat.add(KB(), Nat.add(ZB(), 10n))))
    case Tar.SScan{k, +sc, fuel, ob, bx}:
      Nat.add(wsc(C, sc), Nat.add(U32.to_nat(C27.spos(ob)), Nat.add(KB(), Nat.add(ZB(), ks(k)))))
    case Tar.SCRead{fuel, more, src, cap, +pos, n, path, +sc, bx}:
      Nat.add(wsc(C, sc), Nat.add(U32.to_nat(pos), Nat.add(rz(src), Nat.add(KB(), 11n))))
    case Tar.SCRd{fuel, more, src, a, cap, +pos, +sc, bx}:
      Nat.add(wsc(C, sc), Nat.add(U32.to_nat(pos), Nat.add(rz(src), Nat.add(KB(), 10n))))
    case Tar.SCPlain{src, done, +sc, bx}:
      Nat.add(wsc(C, sc), Bool.pick(Nat, done, 0n, nb(src)))
    case Tar.SCParts{parts, k, +sc, bx}:
      Nat.add(wsc(C, sc), Nat.add(List.length(&1, Words.Sink, parts), kb(k)))
    case _:
      0n
