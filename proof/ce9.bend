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
# emission and at the end), the members are ms_ok (ce21 msok) and their
# bytes fit in tot (|tarb(ms)| <= tot); and the stream: the output so far (out, last
# first) ++ what the batch and the member in flight still owe is
# plain(ms, z), z the end's zero bytes (0 until the end's fill: zk).
#   SScan (a scan point, the batch sink snk(D, acc, pp) holds acc: OSCN;
#     at KUser{pm} / KGroup{pm, un}, also KXP: pm is the Pm of the model's
#     next entry, its node's kind, meta and data);
#   SCRead with its answer ARead{arr, ..}: the fill resumed on the
#     pread's array is ce5's R, and its src's data facts hold (dd, zk);
#   SCPlain (after the batch's append): the member in flight owes
#     cb(src, d) (ce4), its data d the file's (dd);
#   every other state (gzip's, a short read's): Empty (unreachable in
#     plain mode, or ruled out by J's answer kinds).
# A stopped run: at SEnd the output is plain(ms, z), z = 1024 + e,
# rdall(ms) is the model's entries, msok(ms), and |plain(ms, z)| < 2^64.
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
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./cr7.bend as C7
import ./ce6.bend as CE6
import ./ce7.bend as CE7
import ../hdr.bend as Hs
import ../fst.bend as Ft
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./ke0.bend as KE0
import ./ce21.bend as CE21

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

# z = 1024 + e (e: the blocking), z a U32 word's value (so z < 2^32; no
# closed bound in the type: the stock checker expands closed literals in
# types it normalizes)
def ZE(+z: Nat) -> Type:
  Sigma<&1, &1, Nat, e => Sigma<&1, &1, {z == Nat.add(U32.to_nat(1024), e) : Nat}, _ => Sigma<&1, &1, U32, zw => {z == U32.to_nat(zw) : Nat}>>>

# ZE at the end's zero count (ce7 ZB's ZF, the word itself)
def ZEW(+zw: U32, zf: CE7.ZF(zw)) -> ZE(U32.to_nat(zw)):
  match zf:
    case (+e, +h):
      (e, (h, (zw, {==})))

# the end's zero bytes: z = 1024 + e once the stream is in them, else 0
def zk(src: Tar.Cs, +z: Nat) -> Type:
  match src:
    case Tar.CsZero{left}:
      ZE(z)
    case Tar.CsDone{}:
      ZE(z)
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

def ZDZ(c: Bool, +x: U32, +z: Nat, hz: ZE(z)) -> zk(Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{x}), z):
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
  Sigma<&1, &1, {C7.rfit(xs) == True{} : Bool}, _ =>
  Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
  {Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{} : Bool}>>>>>>

# The member at a name lookup (KX, for KUser{pm} / KGroup{pm, un})
# ----------------------------------------------------------------

# the scan's Pm for an entry p of kind k, node meta m (ke4's shapes): the
# stat's t, dev, ino, nlink any; size any but a regular file's (its data's
# length); maj/min a device's, any for a hard link (a, b), else 0
def kpm(+p: String, k: Fs.EKind, m: Fs.Meta, +t: U32, +size: U64.U64, +dev: U64.U64, +ino: U64.U64, +nlink: U32, +a: U32, +b: U32, +fd: U32) -> Tar.Pm:
  match k, m:
    case Fs.EReg{m2, +d}, Fs.Meta{+md, +tm, +x, +u, +g}:
      Tar.Pm{Tar.Stt{t, md, u, g, U64.from_nat(List.length(&2, U32, d)), tm, x, dev, ino, nlink, 0, 0}, p, "", 48, fd}
    case Fs.EDir{m2}, Fs.Meta{+md, +tm, +x, +u, +g}:
      Tar.Pm{Tar.Stt{t, md, u, g, size, tm, x, dev, ino, nlink, 0, 0}, String.append(p, "/"), "", 53, fd}
    case Fs.ESym{m2, +tg}, Fs.Meta{+md, +tm, +x, +u, +g}:
      Tar.Pm{Tar.Stt{t, md, u, g, size, tm, x, dev, ino, nlink, 0, 0}, p, tg, 50, fd}
    case Fs.EFifo{m2}, Fs.Meta{+md, +tm, +x, +u, +g}:
      Tar.Pm{Tar.Stt{t, md, u, g, size, tm, x, dev, ino, nlink, 0, 0}, p, "", 54, fd}
    case Fs.EDev{m2, +bk, +xx, +yy}, Fs.Meta{+md, +tm, +x, +u, +g}:
      Tar.Pm{Tar.Stt{t, md, u, g, size, tm, x, dev, ino, nlink, xx, yy}, p, "", Hd.pick(bk, 52, 51), fd}
    case Fs.ELink{+q}, Fs.Meta{+md, +tm, +x, +u, +g}:
      Tar.Pm{Tar.Stt{t, md, u, g, size, tm, x, dev, ino, nlink, a, b}, p, q, 49, fd}

# a regular file's data: empty, or descriptor fd open on it (ke4's dds)
def kdd(+w: Fs.World, +fds: List<&2, M.Fd>, k: Fs.EKind, +fd: U32) -> Type:
  match k:
    case Fs.EReg{m2, +d}:
      Either<&1, &1, {U64.is_zero(U64.from_nat(List.length(&2, U32, d))) == True{} : Bool}, pd(w, fds, fd, d)>
    case _:
      Unit

# pm is the Pm of the model's next entry after xs (O's), xe(w, p, ksx(k, m), m)
# (ke0's ksx: a symlink listed ESym{m_sym m, tg}), with ke0's base facts KB
def KX(+w: Fs.World, +roots0: List<&2, String>, +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, pm: Tar.Pm) -> Type:
  Sigma<&1, &1, String, p => Sigma<&1, &1, Fs.EKind, k => Sigma<&1, &1, Fs.Meta, m =>
  Sigma<&1, &1, U32, t => Sigma<&1, &1, U64.U64, size => Sigma<&1, &1, U64.U64, dev => Sigma<&1, &1, U64.U64, ino =>
  Sigma<&1, &1, U32, nlink => Sigma<&1, &1, U32, a => Sigma<&1, &1, U32, b => Sigma<&1, &1, U32, fd =>
  Sigma<&1, &1, {pm == kpm(p, k, m, t, size, dev, ino, nlink, a, b, fd) : Tar.Pm}, _ =>
  Sigma<&1, &1, kdd(w, fds, k, fd), _ =>
  Sigma<&1, &1, KE0.KB(w, p, k, m), _ =>
  Sigma<&1, &1, List<&2, Fs.Xe>, pre =>
  {F(w, roots0) == List.append(&2, Fs.Xe, pre, Con{M.xe(w, p, KE0.ksx(k, m), m), xs}) : List<&2, Fs.Xe>}>>>>>>>>>>>>>>>

# KX for some xs' with the scan's bound tot == rtot(xs'), rfit(xs') (by
# ce13's XSEQ, xs' is O's own xs wherever O's TIE has the same tot)
def KXP(+w: Fs.World, +roots0: List<&2, String>, +fds: List<&2, M.Fd>, +tot: U64.U64, pm: Tar.Pm) -> Type:
  Sigma<&1, &1, List<&2, Fs.Xe>, xs =>
  Sigma<&1, &1, KX(w, roots0, fds, xs, pm), _ =>
  Sigma<&1, &1, {tot == C7.rtot(xs) : U64.U64}, _ =>
  {C7.rfit(xs) == True{} : Bool}>>>

# KXP at a name lookup's Sk, Unit at the others
def KXS(+w: Fs.World, +roots0: List<&2, String>, +fds: List<&2, M.Fd>, +tot: U64.U64, k: Tar.Sk) -> Type:
  match k:
    case Tar.KUser{pm}:
      KXP(w, roots0, fds, tot, pm)
    case Tar.KGroup{pm, un}:
      KXP(w, roots0, fds, tot, pm)
    case _:
      Unit

# the batch context: the run's settings C, the fill's limit L
def BXK(+C: Tar.Cfg, +L: U32, +bx: Tar.Bx) -> Type:
  Sigma<&1, &1, {Tar.bx_cfg(bx) == C : Tar.Cfg}, _ => {Tar.bx_limit(bx) == L : U32}>

# per state, the output so far out (last first), descriptors fds
def OS(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, st: Tar.St, a: Tar.Ans, +out: List<&2, U32>, +fds: List<&2, M.Fd>) -> Type:
  match st:
    case Tar.SScan{k, +sc, fuel, ob, +bx}:
      Sigma<&1, &1, OSCN(w, roots0, C, D, L, sc, ob, bx, out), _ => KXS(w, roots0, fds, Tar.sc_tot(sc), k)>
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
          Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
          Sigma<&1, &1, U64.U64, T => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, _ =>
          Sigma<&1, &1, Nat, e => {z == Nat.add(U32.to_nat(1024), e) : Nat}>>>>>>>>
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

# Lists
# -----

def RAPP(acc: List<&2, U32>, -out: List<&2, U32>, -Y: List<&2, U32>) -> {Lk.rev_onto(List.append(&2, U32, acc, out), Y) == Lk.rev_onto(out, Lk.rev_onto(acc, Y)) : List<&2, U32>}:
  match acc:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RAPP(t, out, Con{h, Y})

def ROA(xs: List<&2, U32>, +Y: List<&2, U32>, +Z: List<&2, U32>) -> {Lk.rev_onto(xs, BL.app(Y, Z)) == BL.app(Lk.rev_onto(xs, Y), Z) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      ROA(t, Con{h, Y}, Z)

def BZ(k: Nat) -> {BL.bytes_ok(BL.zeros(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      BZ(p)

def BRO(xs: List<&2, U32>, +y: List<&2, U32>, +hx: {BL.bytes_ok(xs) == True{} : Bool}, +hy: {BL.bytes_ok(y) == True{} : Bool}) -> {BL.bytes_ok(Lk.rev_onto(xs, y)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+b, +t}:
      BRO(t, Con{b, y}, CE6.ANDR(U32.is_lt(b, 256), BL.bytes_ok(t), hx), CE6.BYC(b, y, CE6.ANDL(U32.is_lt(b, 256), BL.bytes_ok(t), hx), hy))

# the stream into the end's zeros: out ++ acc was the members; with k
# zeros owed after acc it is plain(ms, k)
def PZ(+out: List<&2, U32>, +acc: List<&2, U32>, +ms: List<&2, CE1.Mm>, +k: Nat, +h: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>})
    -> {Lk.rev_onto(out, Lk.rev_onto(acc, BL.zeros(k))) == CE2.plain(ms, k) : List<&2, U32>}:
  -L = List<&2, U32>
  +Zs = BL.zeros(k)
  +e1 = Equal.cong(L, L, y => Lk.rev_onto(out, y), Lk.rev_onto(acc, BL.app([], Zs)), BL.app(Lk.rev_onto(acc, []), Zs), ROA(acc, [], Zs))
  +e2 = ROA(out, Lk.rev_onto(acc, []), Zs)
  +e3 = Equal.cong(L, L, y => BL.app(y, Zs), Lk.rev_onto(out, Lk.rev_onto(acc, [])), CE2.plain(ms, 0n), h)
  +e4 = Equal.cong(L, L, y => BL.app(y, Zs), BL.app(CE2.tarb(ms), []), CE2.tarb(ms), CE6.APPN(CE2.tarb(ms)))
  Equal.trans(L, Lk.rev_onto(out, Lk.rev_onto(acc, Zs)), BL.app(Lk.rev_onto(out, Lk.rev_onto(acc, [])), Zs), CE2.plain(ms, k),
    Equal.trans(L, Lk.rev_onto(out, Lk.rev_onto(acc, Zs)), Lk.rev_onto(out, BL.app(Lk.rev_onto(acc, []), Zs)), BL.app(Lk.rev_onto(out, Lk.rev_onto(acc, [])), Zs), e1, e2),
    Equal.trans(L, BL.app(Lk.rev_onto(out, Lk.rev_onto(acc, [])), Zs), BL.app(BL.app(CE2.tarb(ms), []), Zs), BL.app(CE2.tarb(ms), Zs), e3, e4))

# ce6's ANDR / BYS / BYR with the right half erased
def ANDR2(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Arr.C1.Bool.clash.ft({b == True{} : Bool}, h)
    case True{}:
      h

def BYS2(+b: U32, +t: List<&2, U32>, -y: List<&2, U32>, r: Sigma<&1, &1, {BL.bytes_ok(t) == True{} : Bool}, _ => {BL.bytes_ok(Con{b, y}) == True{} : Bool}>)
    -> Sigma<&1, &1, {BL.bytes_ok(Con{b, t}) == True{} : Bool}, _ => {BL.bytes_ok(y) == True{} : Bool}>:
  match r:
    case (+bt, +by):
      +hb = CE6.ANDL(U32.is_lt(b, 256), BL.bytes_ok(y), by)
      (CE6.BYC(b, t, hb, bt), ANDR2(U32.is_lt(b, 256), BL.bytes_ok(y), by))

def BYR2(xs: List<&2, U32>, -y: List<&2, U32>, +h: {BL.bytes_ok(Lk.rev_onto(xs, y)) == True{} : Bool})
    -> Sigma<&1, &1, {BL.bytes_ok(xs) == True{} : Bool}, _ => {BL.bytes_ok(y) == True{} : Bool}>:
  match xs:
    case Nil{}:
      ({==}, h)
    case Con{+b, +t}:
      BYS2(b, t, y, BYR2(t, Con{b, y}, h))

def BYL(-xs: List<&2, U32>, -y: List<&2, U32>, p: Sigma<&1, &1, {BL.bytes_ok(xs) == True{} : Bool}, _ => {BL.bytes_ok(y) == True{} : Bool}>) -> {BL.bytes_ok(xs) == True{} : Bool}:
  match p:
    case (a, b):
      a

def BYRR(-xs: List<&2, U32>, -y: List<&2, U32>, p: Sigma<&1, &1, {BL.bytes_ok(xs) == True{} : Bool}, _ => {BL.bytes_ok(y) == True{} : Bool}>) -> {BL.bytes_ok(y) == True{} : Bool}:
  match p:
    case (a, b):
      b

def BXA(+bx: Tar.Bx, +c: U32, +nn: U32, +C: Tar.Cfg, +L: U32, +ec: {Tar.bx_cfg(bx) == C : Tar.Cfg}, +eL: {Tar.bx_limit(bx) == L : U32}) -> BXK(C, L, Tar.bx_after(bx, c, nn)):
  match bx:
    case Tar.Bx{dict, crc, total, base, bad, cfg}:
      (ec, eL)

# The fill's request, plain mode (cr10's CFN twin)
# -----------------------------------------------

# the facts at a scan point (OS's SScan case)
def OSCN(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +sc: Tar.Sc, ob: Words.Sink, +bx: Tar.Bx, +out: List<&2, U32>) -> Type:
  Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, U32>, acc => Sigma<&1, &1, U32, pp =>
  Sigma<&1, &1, TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
  Sigma<&1, &1, BXK(C, L, bx), _ =>
  Sigma<&1, &1, {ob == CE4.snk(D, acc, pp) : Words.Sink}, _ =>
  Sigma<&1, &1, {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, _ =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, _ =>
  Sigma<&1, &1, {BL.bytes_ok(acc) == True{} : Bool}, _ =>
  {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>}>>>>>>>>>>

# the scan's move from a scan point (given by the scan's lemmas)
def SCK(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  @fuel: Nat -> @ob: Words.Sink -> @h: OSCN(w, roots0, C, D, L, sc, ob, bx, out) ->
  OM(w, roots0, C, D, L, Tar.m_turn(Tar.sc_next(sc, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}))

# a full batch out: appended to the output (plain), then SCPlain
def OFULL(-s: Tar.Cs, -ob: Words.Sink, +fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +V: List<&2, U32>, +z: Nat,
    tie: TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), bk: BXK(C, L, bx), +hb: {BL.bytes_ok(V) == True{} : Bool}, +ho: {Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>},
    r: CE5.FS(D, d, V, L, s, ob), f: rf(Tar.CfFull{s, ob, fin}, w, fds, d, z))
    -> OM(w, roots0, C, D, L, Tar.m_turn(Tar.cb_mode(Tar.cfg_gz(Tar.bx_cfg(bx)), s, ob, fin, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match bk:
    case (+ec, +eL):
      match r:
        case (+acc, r1):
          match r1:
            case (+pp, r2):
              match r2:
                case (eob, r3):
                  match r3:
                    case (+hP, r4):
                      match r4:
                        case (+hl, r5):
                          match r5:
                            case (hs, +hV):
                              match f:
                                case (dds, f2):
                                  match f2:
                                    case (zks, +hf):
                                      -LU = List<&2, U32>
                                      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
                                      +A = Pk.packr(D, acc)
                                      +eg = Equal.trans(Bool, Tar.cfg_gz(Tar.bx_cfg(bx)), Tar.cfg_gz(C), False{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_gz(c), Tar.bx_cfg(bx), C, ec), hg)
                                      +eo = Equal.trans(Bool, String.eq(Tar.cr_out(bx), "/dev/stdout"), String.eq(Tar.cfg_out(C), "/dev/stdout"), True{},
                                        Equal.cong(Tar.Cfg, Bool, c => String.eq(Tar.cfg_out(c), "/dev/stdout"), Tar.bx_cfg(bx), C, ec),
                                        Equal.cong(String, Bool, x => String.eq(x, "/dev/stdout"), Tar.cfg_out(C), "/dev/stdout", hout))
                                      +hby = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(acc, CE4.cb(s, d))), BL.bytes_ok(V), True{}, Equal.cong(LU, Bool, y => BL.bytes_ok(y), Lk.rev_onto(acc, CE4.cb(s, d)), V, hV), hb)
                                      +Lim = U32.to_nat(L)
                                      +hLB = Nt.lt.k(16n, Lim, Lk.Bd(D), hBL)
                                      +hlb = Nt.le.lt(Pk.lenn(acc), Lim, Lk.Bd(D), Nt.le.rw(Pk.lenn(acc), U32.to_nat(pp), Lim, Equal.sym(Nat, U32.to_nat(pp), Pk.lenn(acc), hP), hl), hLB)
                                      +hout2 = Equal.trans(LU, Lk.rev_onto(List.append(&2, U32, acc, out), CE4.cb(s, d)), Lk.rev_onto(out, Lk.rev_onto(acc, CE4.cb(s, d))), CE2.plain(ms, z),
                                        RAPP(acc, out, CE4.cb(s, d)), Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, CE4.cb(s, d))), Lk.rev_onto(out, V), CE2.plain(ms, z), Equal.cong(LU, LU, y => Lk.rev_onto(out, y), Lk.rev_onto(acc, CE4.cb(s, d)), V, hV), ho))
                                      +hba = BYL(acc, CE4.cb(s, d), BYR2(acc, CE4.cb(s, d), hby))
                                      +hbc = BYRR(acc, CE4.cb(s, d), BYR2(acc, CE4.cb(s, d), hby))
                                      %Equal.sym(Bool, Tar.cfg_gz(Tar.bx_cfg(bx)), False{}, eg) : OM(w, roots0, C, D, L, Tar.m_turn(Tar.cb_mode(_, s, ob, fin, sc, bx), MW))
                                      %Equal.sym(Words.Sink, ob, CE4.snk(D, acc, pp), eob) : OM(w, roots0, C, D, L, Tar.m_turn(Tar.cb_mode(False{}, s, _, fin, sc, bx), MW))
                                      %Equal.sym(Bool, String.eq(Tar.cr_out(bx), "/dev/stdout"), True{}, eo) : OM(w, roots0, C, D, L, Tar.Mt{Tar.SCPlain{s, fin, sc, Tar.bx_after(bx, Tar.bx_crc(bx), pp)}, Tar.m_wr(_, True{}, Hs.utf8(Tar.cr_out(bx)), Tar.rb_go(U32.to_nat(pp), Tar.Rb{Arr.AR.toArr(A), []}, 0), Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log)})
                                      %Equal.sym(Tar.Mr, Tar.m_wr(True{}, True{}, Hs.utf8(Tar.cr_out(bx)), Tar.rb_go(U32.to_nat(pp), Tar.Rb{Arr.AR.toArr(A), []}, 0), Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log), Tar.Mr{Tar.AArr{Arr.AR.toArr(A)}, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, List.append(&2, U32, acc, out), th, tr, mu, log}, False{}},
                                        CE6.BOUT(D, hd, acc, pp, hP, hlb, hba, Hs.utf8(Tar.cr_out(bx)), Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log)) : OM(w, roots0, C, D, L, Tar.Mt{Tar.SCPlain{s, fin, sc, Tar.bx_after(bx, Tar.bx_crc(bx), pp)}, _})
                                      (fds, ({==}, (ms, (xs, (d, (z, (tie, (BXA(bx, Tar.bx_crc(bx), pp, C, L, ec, eL), (hbc, (hout2, (hs, (dds, (zks, hf)))))))))))))

# the end's fill finished: its batch out; else the run dies
def OEND(cf: Tar.Cf, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +V: List<&2, U32>, +z: Nat,
    tie: TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), bk: BXK(C, L, bx), +hb: {BL.bytes_ok(V) == True{} : Bool}, +ho: {Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>},
    r: CE5.R(cf, D, d, V, L), f: rf(cf, w, fds, d, z))
    -> OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(cf, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match cf:
    case Tar.CfFull{s, ob, fin}:
      OFULL(s, ob, fin, w, roots0, C, D, L, hd, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, V, z, tie, bk, hb, ho, r, f)
    case Tar.CfNeed{fuel, more, s, fd, at, a, start, n, cap, pos, path}:
      Unit{}
    case Tar.CfScan{fuel, ob}:
      Unit{}

# the scan done: the end's zero blocks into the batch (z = 1024 + e)
def OZ(+fuel: Nat, ob: Words.Sink, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +V: List<&2, U32>, +z: Nat,
    tie: TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), bk: BXK(C, L, bx), +hb: {BL.bytes_ok(V) == True{} : Bool}, +ho: {Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>}, +hz: {z == 0n : Nat},
    +acc: List<&2, U32>, +pp: U32, eob: {ob == CE4.snk(D, acc, pp) : Words.Sink}, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hV: {Lk.rev_onto(acc, []) == V : List<&2, U32>})
    -> OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(Tar.cf_zero(fuel, ob, bx), sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match bx:
    case Tar.Bx{+dict, +crc, +total, +base, +bad, +cfg}:
      match bk:
        case (+ec, +eL):
          -LU = List<&2, U32>
          +B = {Tar.Bx{dict, crc, total, base, bad, cfg} : Tar.Bx}
          -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
          +Z = U32.to_nat(Tar.zeros(B, pp))
          +V2 = Lk.rev_onto(acc, BL.zeros(Z))
          +hby = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(acc, [])), BL.bytes_ok(V), True{}, Equal.cong(LU, Bool, y => BL.bytes_ok(y), Lk.rev_onto(acc, []), V, hV), hb)
          +hacc = BYL(acc, [], BYR2(acc, [], hby))
          +h0 = Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, [])), CE2.plain(ms, z), CE2.plain(ms, 0n),
            Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, [])), Lk.rev_onto(out, V), CE2.plain(ms, z), Equal.cong(LU, LU, y => Lk.rev_onto(out, y), Lk.rev_onto(acc, []), V, hV), ho),
            Equal.cong(Nat, LU, k => CE2.plain(ms, k), z, 0n, hz))
          +ho2 = PZ(out, acc, ms, Z, h0)
          +hb2 = BRO(acc, BL.zeros(Z), hacc, BZ(Z))
          %Equal.sym(Words.Sink, ob, CE4.snk(D, acc, pp), eob) : OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(Tar.cf_zero(fuel, _, B), sc, B), MW))
          %Equal.sym(U32, Tar.bx_limit(B), L, eL) : OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(Tar.cf_go(fuel, True{}, Tar.CsZero{Tar.zeros(B, pp)}, CE4.snk(D, acc, pp), _), sc, B), MW))
          CFDK(fuel, True{}, Tar.CsZero{Tar.zeros(B, pp)}, CE4.snk(D, acc, pp), L, w, fds, d, Z,
            cf => CE5.R(cf, D, d, V2, L) -> OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_end(cf, sc, B), MW)),
            cf => f2 => r2 => OEND(cf, w, roots0, C, D, L, hd, hBL, hg, hout, sc, B, fds, inp, out, th, tr, mu, log, ms, xs, d, V2, Z, tie, (ec, eL), hb2, ho2, r2, f2),
            Unit{}, ZEW(Tar.zeros(B, pp), CE7.ZB(dict, crc, total, base, bad, cfg, pp)))(CE5.CFG(D, d, V2, L, hd, h2, hBL, fuel, True{}, Tar.CsZero{Tar.zeros(B, pp)}, acc, pp, hP, hl, Unit{}, {==}))

# the fill stopped for the scan: a scan point (the scan's move, ksc), or,
# the scan done, the end's zero blocks
def OSC(c: Bool, +fuel: Nat, ob: Words.Sink, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +V: List<&2, U32>, +z: Nat,
    tie: TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), bk: BXK(C, L, bx), +hb: {BL.bytes_ok(V) == True{} : Bool}, +ho: {Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>},
    +hc: {Tar.sc_done(sc) == c : Bool}, r: CE5.FS(D, d, V, L, Tar.CsNext{}, ob), +hz: {z == 0n : Nat},
    ksc: SCK(w, roots0, C, D, L, sc, bx, fds, inp, out, th, tr, mu, log))
    -> OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(Tar.CfScan{fuel, ob}, sc, bx, Tar.sc_done(sc)), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match c:
    case False{}:
      match r:
        case (+acc, r1):
          match r1:
            case (+pp, r2):
              match r2:
                case (eob, r3):
                  match r3:
                    case (+hP, r4):
                      match r4:
                        case (+hl, r5):
                          match r5:
                            case (hs, +hV):
                              -LU = List<&2, U32>
                              -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
                              +hby = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(acc, [])), BL.bytes_ok(V), True{}, Equal.cong(LU, Bool, y => BL.bytes_ok(y), Lk.rev_onto(acc, []), V, hV), hb)
                              +hacc = BYL(acc, [], BYR2(acc, [], hby))
                              +h0 = Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, [])), CE2.plain(ms, z), CE2.plain(ms, 0n),
                                Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, [])), Lk.rev_onto(out, V), CE2.plain(ms, z), Equal.cong(LU, LU, y => Lk.rev_onto(out, y), Lk.rev_onto(acc, []), V, hV), ho),
                                Equal.cong(Nat, LU, k => CE2.plain(ms, k), z, 0n, hz))
                              %Equal.sym(Bool, Tar.sc_done(sc), False{}, hc) : OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(Tar.CfScan{fuel, ob}, sc, bx, _), MW))
                              ksc(fuel, ob, (ms, (xs, (acc, (pp, (tie, (bk, (eob, (hP, (hl, (hacc, h0)))))))))))
    case True{}:
      match r:
        case (+acc, r1):
          match r1:
            case (+pp, r2):
              match r2:
                case (eob, r3):
                  match r3:
                    case (+hP, r4):
                      match r4:
                        case (+hl, r5):
                          match r5:
                            case (hs, +hV):
                              -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
                              %Equal.sym(Bool, Tar.sc_done(sc), True{}, hc) : OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(Tar.CfScan{fuel, ob}, sc, bx, _), MW))
                              OZ(fuel, ob, w, roots0, C, D, L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, V, z, tie, bk, hb, ho, hz, acc, pp, eob, hP, hl, hV)

# OCFN: a fill's result with O's facts (R, rf) makes the next state's O:
# a pread (SCRead's O via ce7 RESP), a scan point (ksc) or the end's
# zeros, or a full batch out (SCPlain)
def OCFN(cf: Tar.Cf, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +V: List<&2, U32>, +z: Nat,
    tie: TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), bk: BXK(C, L, bx), +hb: {BL.bytes_ok(V) == True{} : Bool}, +ho: {Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>},
    r: CE5.R(cf, D, d, V, L), f: rf(cf, w, fds, d, z), ksc: SCK(w, roots0, C, D, L, sc, bx, fds, inp, out, th, tr, mu, log))
    -> OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match cf:
    case Tar.CfNeed{fuel, more, s, +fd, +at, a, +start, +n, +cap, +pos, path}:
      match f:
        case (pdx, f2):
          match pdx:
            case (+i, p1):
              match p1:
                case (+m, p2):
                  match p2:
                    case (+hf, +hn):
                      match f2:
                        case (dds, zks):
                          (fds, ({==}, (ms, (xs, (d, (V, (z, (tie, (bk, (hb, (ho, (CE7.RESP(D, d, V, L, hd, h2, hBL, w, fds, i, m, fuel, more, s, fd, at, a, start, n, cap, pos, path, hf, hn, r), (dds, zks)))))))))))))
    case Tar.CfScan{+fuel, ob}:
      OSC(Tar.sc_done(sc), fuel, ob, w, roots0, C, D, L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, V, z, tie, bk, hb, ho, {==}, r, f, ksc)
    case Tar.CfFull{s, ob, fin}:
      OFULL(s, ob, fin, w, roots0, C, D, L, hd, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, V, z, tie, bk, hb, ho, r, f)
