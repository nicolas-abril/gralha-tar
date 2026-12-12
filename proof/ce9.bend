# tar_entries, create half: the output conjunct O (plain mode), its
# definitions, and the fill's data facts.
#
# O is a product next to cr8's J (J only a hypothesis of each step): per
# create state with its answer and the model's Mw, the members written so
# far ms (oldest first, ce1's Mm) and the model's entries for them xs
# (newest first) tied by TIE: xs is a suffix of the model walk's whole
# list F, rdall(ms) == reverse(xs), and the scan's bound tot == rtot(xs)
# (cr7: J's CMT has tot == rtot(xs_J) for J's own xs_J; two suffixes of F
# with the same rfit'd rtot are one list, so O's xs is J's at every
# emission and at the end); and the stream: the output so far (out, last
# first) ++ what the batch and the member in flight still owe is
# plain(ms, z), z the end's zero bytes (0 until the end's fill: zk).
#   SScan (a scan point, the batch sink snk(D, acc, pp) holds acc);
#   SCRead with its answer ARead{arr, ..}: the fill resumed on the
#     pread's array is ce5's R, and its src's data facts hold (dd, zk);
#   SCPlain (after the batch's append): the member in flight owes
#     cb(src, d) (ce4), its data d the file's (dd);
#   every other state (gzip's, a short read's): Empty (unreachable in
#     plain mode, or ruled out by J's answer kinds).
# A stopped run: at SEnd the output is plain(ms, z), z = 1024 + e, and
# rdall(ms) is the model's entries.
# The fill keeps the data facts: CFDK (pd: descriptor fd is open on node i
# whose data is d; a fill started at src with dd(src) gives rf(cf): a
# pread's descriptor has pd, the next src dd, the zero count's form zk,
# and a fill that finished (fin) is at CsDone).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./cr7.bend as C7

def imp(a: Bool, +b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

# The data facts
# --------------

# descriptor fd is open (read-only, offset 0) on node i, a regular file
# whose data is d
def pd(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m =>
  Sigma<&1, &1, {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, False{}, 0n} : M.Fd}, _ =>
  {M.nget(Fs.nodes(w), i) == Fs.NReg{m, d} : Fs.Node}>>>

def PDUP(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>, p: pd(w, fds, fd, d)) -> Sigma<&1, &1, pd(w, fds, fd, d), _ => pd(w, fds, fd, d)>:
  match p:
    case (+i, p1):
      match p1:
        case (+m, p2):
          match p2:
            case (+e1, +e2):
              ((i, (m, (e1, e2))), (i, (m, (e1, e2))))

# the member in flight's data is d: a head with data, or data, reads it
def dd(+w: Fs.World, +fds: List<&2, M.Fd>, src: Tar.Cs, +d: List<&2, U32>) -> Type:
  match src:
    case Tar.CsHead{h, len, +fd, +size, path}:
      Either<&1, &1, {U64.is_zero(size) == True{} : Bool}, pd(w, fds, fd, d)>
    case Tar.CsData{+fd, size, at, path}:
      pd(w, fds, fd, d)
    case _:
      Unit

# the end's zero bytes: z = 1024 + e once the stream is in them, else 0
def zk(src: Tar.Cs, +z: Nat) -> Type:
  match src:
    case Tar.CsZero{left}:
      Sigma<&1, &1, Nat, e => {z == Nat.add(U32.to_nat(1024), e) : Nat}>
    case Tar.CsDone{}:
      Sigma<&1, &1, Nat, e => {z == Nat.add(U32.to_nat(1024), e) : Nat}>
    case _:
      {z == 0n : Nat}

def isdone(src: Tar.Cs) -> Bool:
  match src:
    case Tar.CsDone{}:
      True{}
    case _:
      False{}

# what a fill's result keeps
def rf(cf: Tar.Cf, +w: Fs.World, +fds: List<&2, M.Fd>, +d: List<&2, U32>, +z: Nat) -> Type:
  match cf:
    case Tar.CfNeed{fuel, more, s, +fd, at, a, start, n, cap, pos, path}:
      Sigma<&1, &1, pd(w, fds, fd, d), _ => Sigma<&1, &1, dd(w, fds, s, d), _ => zk(s, z)>>
    case Tar.CfScan{fuel, ob}:
      {z == 0n : Nat}
    case Tar.CfFull{s, ob, fin}:
      Sigma<&1, &1, dd(w, fds, s, d), _ => Sigma<&1, &1, zk(s, z), _ => {imp(fin, isdone(s)) == True{} : Bool}>>

# the next positions' facts
def DPK(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, +d: List<&2, U32>, p: pd(w, fds, fd, d))
    -> dd(w, fds, Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsData{fd, size, at, path}), d):
  match c:
    case True{}:
      Unit{}
    case False{}:
      p

def DCA2(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +path: String, +d: List<&2, U32>, hd: Either<&1, &1, {U64.is_zero(size) == True{} : Bool}, pd(w, fds, fd, d)>)
    -> dd(w, fds, Bool.pick(Tar.Cs, U64.is_zero(size), Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), d):
  match hd:
    case Inl{e}:
      %Equal.sym(Bool, U64.is_zero(size), True{}, e) : dd(w, fds, Bool.pick(Tar.Cs, _, Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), d)
      Unit{}
    case Inr{p}:
      DPK(U64.is_zero(size), w, fds, fd, size, U64.zero(), path, d, p)

def DCA(fits: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String, +d: List<&2, U32>,
    hd: Either<&1, &1, {U64.is_zero(size) == True{} : Bool}, pd(w, fds, fd, d)>)
    -> dd(w, fds, Tar.cs_after(fits, h, len, fd, size, path), d):
  match fits:
    case False{}:
      hd
    case True{}:
      DCA2(w, fds, fd, size, path, d, hd)

def ZNX(c: Bool, +fd: U32, +size: U64.U64, +path: String, +z: Nat, +hz: {z == 0n : Nat}) -> zk(Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path}), z):
  match c:
    case True{}:
      hz
    case False{}:
      hz

def ZCA(fits: Bool, +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String, +z: Nat, +hz: {z == 0n : Nat}) -> zk(Tar.cs_after(fits, h, len, fd, size, path), z):
  match fits:
    case False{}:
      hz
    case True{}:
      ZNX(U64.is_zero(size), fd, size, path, z, hz)

def DPD(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +x: U32, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, +d: List<&2, U32>, p: pd(w, fds, fd, d))
    -> dd(w, fds, Bool.pick(Tar.Cs, c, Tar.CsPad{x}, Tar.CsData{fd, size, at, path}), d):
  match c:
    case True{}:
      Unit{}
    case False{}:
      p

def ZPD(c: Bool, +x: U32, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, +z: Nat, +hz: {z == 0n : Nat}) -> zk(Bool.pick(Tar.Cs, c, Tar.CsPad{x}, Tar.CsData{fd, size, at, path}), z):
  match c:
    case True{}:
      hz
    case False{}:
      hz

# a pread's descriptor and the next position's facts
def NEEDF(+c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +x: U32, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, +d: List<&2, U32>, +z: Nat, +hz: {z == 0n : Nat},
    pp: Sigma<&1, &1, pd(w, fds, fd, d), _ => pd(w, fds, fd, d)>)
    -> Sigma<&1, &1, pd(w, fds, fd, d), _ => Sigma<&1, &1, dd(w, fds, Bool.pick(Tar.Cs, c, Tar.CsPad{x}, Tar.CsData{fd, size, at, path}), d), _ => zk(Bool.pick(Tar.Cs, c, Tar.CsPad{x}, Tar.CsData{fd, size, at, path}), z)>>:
  match pp:
    case (p1, p2):
      (p1, (DPD(c, w, fds, x, fd, size, at, path, d, p2), ZPD(c, x, fd, size, at, path, z, hz)))

def DNP(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +x: U32, +d: List<&2, U32>) -> dd(w, fds, Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsPad{x}), d):
  match c:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ZNP(c: Bool, +x: U32, +z: Nat, +hz: {z == 0n : Nat}) -> zk(Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsPad{x}), z):
  match c:
    case True{}:
      hz
    case False{}:
      hz

def DDZ(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +x: U32, +d: List<&2, U32>) -> dd(w, fds, Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{x}), d):
  match c:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ZDZ(c: Bool, +x: U32, +z: Nat, hz: Sigma<&1, &1, Nat, e => {z == Nat.add(U32.to_nat(1024), e) : Nat}>) -> zk(Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{x}), z):
  match c:
    case True{}:
      hz
    case False{}:
      hz

# the fill keeps the data facts (continuation style: k gets the result
# as built, so src and ob are used once)
def CFDK(fuel: Nat, more: Bool, src: Tar.Cs, ob: Words.Sink, +limit: U32, +w: Fs.World, +fds: List<&2, M.Fd>, +d: List<&2, U32>, +z: Nat,
    -P: Tar.Cf -> Type, k: @cf: Tar.Cf -> @f: rf(cf, w, fds, d, z) -> P(cf),
    hd: dd(w, fds, src, d), hz: zk(src, z)) -> P(Tar.cf_go(fuel, more, src, ob, limit)):
  match fuel more src:
    case 0n False{} Tar.CsDone{}:
      k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hd, (hz, {==})))
    case 0n False{} Tar.CsNext{}:
      k(Tar.CfFull{Tar.CsNext{}, ob, False{}}, (hd, (hz, {==})))
    case 0n False{} Tar.CsHead{h, len, fd, size, path}:
      k(Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, ob, False{}}, (hd, (hz, {==})))
    case 0n False{} Tar.CsData{fd, size, at, path}:
      k(Tar.CfFull{Tar.CsData{fd, size, at, path}, ob, False{}}, (hd, (hz, {==})))
    case 0n False{} Tar.CsPad{left}:
      k(Tar.CfFull{Tar.CsPad{left}, ob, False{}}, (hd, (hz, {==})))
    case 0n False{} Tar.CsZero{left}:
      k(Tar.CfFull{Tar.CsZero{left}, ob, False{}}, (hd, (hz, {==})))
    case 0n True{} Tar.CsDone{}:
      k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hd, (hz, {==})))
    case 0n True{} Tar.CsNext{}:
      k(Tar.CfFull{Tar.CsNext{}, ob, False{}}, (hd, (hz, {==})))
    case 0n True{} Tar.CsHead{h, len, fd, size, path}:
      k(Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, ob, False{}}, (hd, (hz, {==})))
    case 0n True{} Tar.CsData{fd, size, at, path}:
      k(Tar.CfFull{Tar.CsData{fd, size, at, path}, ob, False{}}, (hd, (hz, {==})))
    case 0n True{} Tar.CsPad{left}:
      k(Tar.CfFull{Tar.CsPad{left}, ob, False{}}, (hd, (hz, {==})))
    case 0n True{} Tar.CsZero{left}:
      k(Tar.CfFull{Tar.CsZero{left}, ob, False{}}, (hd, (hz, {==})))
    case 1n+p False{} Tar.CsDone{}:
      k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hd, (hz, {==})))
    case 1n+p False{} Tar.CsNext{}:
      k(Tar.CfFull{Tar.CsNext{}, ob, False{}}, (hd, (hz, {==})))
    case 1n+p False{} Tar.CsHead{h, len, fd, size, path}:
      k(Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, ob, False{}}, (hd, (hz, {==})))
    case 1n+p False{} Tar.CsData{fd, size, at, path}:
      k(Tar.CfFull{Tar.CsData{fd, size, at, path}, ob, False{}}, (hd, (hz, {==})))
    case 1n+p False{} Tar.CsPad{left}:
      k(Tar.CfFull{Tar.CsPad{left}, ob, False{}}, (hd, (hz, {==})))
    case 1n+p False{} Tar.CsZero{left}:
      k(Tar.CfFull{Tar.CsZero{left}, ob, False{}}, (hd, (hz, {==})))
    case 1n+p True{} Tar.CsDone{}:
      k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hd, (hz, {==})))
    case 1n+p True{} Tar.CsNext{}:
      k(Tar.CfScan{p, ob}, hz)
    case 1n+p True{} Tar.CsHead{+h, +len, +fd, +size, +path}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          +next = (pos + len : U32)
          +fits = U32.is_le(next, limit)
          CFDK(p, Bool.and(fits, U32.is_lt(next, limit)), Tar.cs_after(fits, h, len, fd, size, path), Tar.cs_put(fits, h, Words.Sink{a, cap, pos}), limit, w, fds, d, z, P, k,
            DCA(fits, w, fds, h, len, fd, size, path, d, hd), ZCA(fits, h, len, fd, size, path, z, hz))
    case 1n+p True{} Tar.CsData{+fd, +size, +at, +path}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          +take = U64.clamp(U64.sub(size, at), (limit - pos : U32))
          +next_at = U64.add_u32(at, take)
          +next_pos = (pos + take : U32)
          k(Tar.CfNeed{p, U32.is_lt(next_pos, limit), Bool.pick(Tar.Cs, U64.eq(next_at, size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, next_at, path}), fd, at, a, pos, take, cap, next_pos, path},
            NEEDF(U64.eq(next_at, size), w, fds, Ustar.padding(size), fd, size, next_at, path, d, z, hz, PDUP(w, fds, fd, d, hd)))
    case 1n+p True{} Tar.CsPad{+left}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
          +next_left = (left - take : U32)
          +next_pos = (pos + take : U32)
          CFDK(p, U32.is_lt(next_pos, limit), Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsNext{}, Tar.CsPad{next_left}), Words.Sink{a, cap, next_pos}, limit, w, fds, d, z, P, k,
            DNP(U32.is_eq(next_left, 0), w, fds, next_left, d), ZNP(U32.is_eq(next_left, 0), next_left, z, hz))
    case 1n+p True{} Tar.CsZero{+left}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
          +next_left = (left - take : U32)
          +next_pos = (pos + take : U32)
          CFDK(p, U32.is_lt(next_pos, limit), Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsDone{}, Tar.CsZero{next_left}), Words.Sink{a, cap, next_pos}, limit, w, fds, d, z, P, k,
            DDZ(U32.is_eq(next_left, 0), w, fds, next_left, d), ZDZ(U32.is_eq(next_left, 0), next_left, z, hz))

# O
# -

# the model walk's whole list (newest first)
def F(+w: Fs.World, +roots0: List<&2, String>) -> List<&2, Fs.Xe>:
  M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []}))

# the members so far and their model entries
def TIE(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +tot: U64.U64) -> Type:
  Sigma<&1, &1, List<&2, Fs.Xe>, pre =>
  Sigma<&1, &1, {F(w, roots0) == List.append(&2, Fs.Xe, pre, xs) : List<&2, Fs.Xe>}, _ =>
  Sigma<&1, &1, {CE2.rdall(ms) == List.reverse(&2, Fs.Xe, xs) : List<&2, Fs.Xe>}, _ =>
  Sigma<&1, &1, {tot == C7.rtot(xs) : U64.U64}, _ =>
  {C7.rfit(xs) == True{} : Bool}>>>>

# the batch context: the run's settings C, the fill's limit L
def BXK(+C: Tar.Cfg, +L: U32, +bx: Tar.Bx) -> Type:
  Sigma<&1, &1, {Tar.bx_cfg(bx) == C : Tar.Cfg}, _ => {Tar.bx_limit(bx) == L : U32}>

# per state, the output so far out (last first), descriptors fds
def OS(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, st: Tar.St, a: Tar.Ans, +out: List<&2, U32>, +fds: List<&2, M.Fd>) -> Type:
  match st:
    case Tar.SScan{k, +sc, fuel, ob, +bx}:
      Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, U32>, acc => Sigma<&1, &1, U32, pp =>
      Sigma<&1, &1, TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
      Sigma<&1, &1, BXK(C, L, bx), _ =>
      Sigma<&1, &1, {ob == CE4.snk(D, acc, pp) : Words.Sink}, _ =>
      Sigma<&1, &1, {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, _ =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, _ =>
      Sigma<&1, &1, {BL.bytes_ok(acc) == True{} : Bool}, _ =>
      {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>}>>>>>>>>>>
    case Tar.SCRead{fuel, more, src, cap, pos, n, path, +sc, +bx}:
      match a:
        case Tar.ARead{arr, err, got}:
          Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, U32>, d => Sigma<&1, &1, List<&2, U32>, V => Sigma<&1, &1, Nat, z =>
          Sigma<&1, &1, TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
          Sigma<&1, &1, BXK(C, L, bx), _ =>
          Sigma<&1, &1, {BL.bytes_ok(V) == True{} : Bool}, _ =>
          Sigma<&1, &1, {Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>}, _ =>
          Sigma<&1, &1, CE5.R(Tar.cf_go(fuel, more, src, Words.Sink{arr, cap, pos}, L), D, d, V, L), _ =>
          Sigma<&1, &1, dd(w, fds, src, d), _ =>
          zk(src, z)>>>>>>>>>>>
        case _:
          Unit
    case Tar.SCPlain{src, done, +sc, +bx}:
      Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, U32>, d => Sigma<&1, &1, Nat, z =>
      Sigma<&1, &1, TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
      Sigma<&1, &1, BXK(C, L, bx), _ =>
      Sigma<&1, &1, {BL.bytes_ok(CE4.cb(src, d)) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Lk.rev_onto(out, CE4.cb(src, d)) == CE2.plain(ms, z) : List<&2, U32>}, _ =>
      Sigma<&1, &1, CE4.srcok(src, d, L), _ =>
      Sigma<&1, &1, dd(w, fds, src, d), _ =>
      Sigma<&1, &1, zk(src, z), _ =>
      {imp(done, isdone(src)) == True{} : Bool}>>>>>>>>>>>
    case _:
      Empty

def O(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, st: Tar.St, a: Tar.Ans, mw: Tar.Mw) -> Type:
  match mw:
    case Tar.Mw{os, ps, inp, +out, th, tr, mu, log}:
      Sigma<&1, &1, List<&2, M.Fd>, fds => Sigma<&1, &1, {ps == M.Ps{w, fds} : M.Ps}, _ => OS(w, roots0, C, D, L, st, a, out, fds)>>

# a run stopped at its end: the output is the members and the end's zeros,
# and they list as the model's entries
def FINO(+w: Fs.World, +roots0: List<&2, String>, st: Tar.St, mw: Tar.Mw) -> Type:
  match st:
    case Tar.SEnd{}:
      match mw:
        case Tar.Mw{os, ps, inp, +out, th, tr, mu, log}:
          Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, Nat, z =>
          Sigma<&1, &1, {List.reverse(&2, U32, out) == CE2.plain(ms, z) : List<&2, U32>}, _ =>
          Sigma<&1, &1, {CE2.rdall(ms) == M.entries(w, roots0) : List<&2, Fs.Xe>}, _ =>
          Sigma<&1, &1, Nat, e => {z == Nat.add(U32.to_nat(1024), e) : Nat}>>>>>
    case _:
      Unit

def OM(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, t: Tar.Mt) -> Type:
  match t:
    case Tar.Mt{st, r}:
      match r:
        case Tar.Mr{a, mw, s}:
          match s:
            case True{}:
              FINO(w, roots0, st, mw)
            case False{}:
              O(w, roots0, C, D, L, st, a, mw)
