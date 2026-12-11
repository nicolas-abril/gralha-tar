# Unit checks of the core's pieces that the shell tests cannot reach as
# non-root or on this file system:
# - owners as root: a member's user and group names are looked up
#   (QUserId, QGroupId), a name found sets the id the metadata requests
#   use, one not found keeps the archive's numeric id, the last names
#   looked up are not asked again, and non-root asks nothing;
# - a pax header whose name would start with gzip's magic (a first
#   component starting with bytes 31, 139: APFS refuses such names) gets a
#   "./" name, so the archive never starts with the magic;
# - devices as non-root: a char or block device member is skipped (a
#   message, exit status 2) before anything is asked for it, and the
#   guard where mknodat is asked skips it too; a FIFO is still made; a
#   device archive's run in a non-root model world is unprivileged
#   (tar_unprivileged's trace check) and ends with exit status 2.
# Prints one "ok"/"FAIL" line per check.
# Usage: bend tests/units.bend
import Base
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ../hdr.bend as Hd
import ../world.bend as Wo
import ../fs.bend as Fs

def mh(+uid: U32, +gid: U32, +un: String, +gn: String) -> Hd.Mh:
  Hd.Mh{"d/f", 48, 420, uid, gid, U64.zero(), U64.zero(), 0, un, gn, "", 0, 0}

def mc_of(+m: Hd.Mh) -> Tar.Mc:
  Tar.mc_plan(m, ["d", "f"], [], "f", 0, False{}, "d/f", [])

def ids_are(+m: Hd.Mh, +u: U32, +g: U32) -> Bool:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      U32.is_eq(uid, u) && U32.is_eq(gid, g)

# what a step of the fs layer asks: 1 a user lookup of n, 2 a group lookup
# of n, 3 anything else (the member's own moves); with the member's ids
type Ask is Data:
  Ask{k: U32, n: String, mc: Tar.Mc, x: Tar.Xs}

def ask(r: Tar.Fx) -> Ask:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      match q:
        case Tar.QUserId{n}:
          Ask{1, n, mc, x}
        case Tar.QGroupId{n}:
          Ask{2, n, mc, x}
        case _:
          Ask{3, "", mc, x}
    case _:
      Ask{0, "", mc_of(mh(0, 0, "", "")), Tar.xs_list()}

def is_ask(+a: Ask, +k: U32, +n: String) -> Bool:
  match a:
    case Ask{k0, n0, mc, x}:
      U32.is_eq(k0, k) && String.eq(n0, n)

def a_mc(+a: Ask) -> Tar.Mc:
  match a:
    case Ask{k, n, mc, x}:
      mc

def a_x(+a: Ask) -> Tar.Xs:
  match a:
    case Ask{k, n, mc, x}:
      x

def line(+ok: Bool, +what: String) -> IO(Unit):
  IO.print(Bool.pick(String, ok, "ok   ", "FAIL ") ++ what)

# root: alice (found, 501) and staff (found, 20) over the archive's 7/8
def root_found() -> IO(Unit):
  +a1 = ask(Tar.x_own(True{}, mc_of(mh(7, 8, "alice", "staff")), Tar.xs_new(True{})))
  +a2 = ask(Tar.x_ans(a_mc(a1), Tar.XoUid{}, a_x(a1), Tar.AKv{1, 501}))
  +a3 = ask(Tar.x_ans(a_mc(a2), Tar.XoGid{}, a_x(a2), Tar.AKv{1, 20}))

  +a4 = ask(Tar.x_own(True{}, mc_of(mh(9, 9, "alice", "staff")), a_x(a3)))
  do IO<Unit>:
    Unit <- line(is_ask(a1, 1, "alice"), "root: the user's name looked up")
    Unit <- line(is_ask(a2, 2, "staff"), "root: then the group's")
    Unit <- line(is_ask(a3, 3, "") && ids_are(Tar.mc_m(a_mc(a3)), 501, 20), "root: found names give the ids (501:20, not 7:8)")
    line(is_ask(a4, 3, "") && ids_are(Tar.mc_m(a_mc(a4)), 501, 20), "root: the last names looked up are kept")

# root: names this system does not know keep the numeric ids; an empty
# name is not looked up
def root_missing() -> IO(Unit):
  +a1 = ask(Tar.x_own(True{}, mc_of(mh(7, 8, "nobody-here", "")), Tar.xs_new(True{})))
  +a2 = ask(Tar.x_ans(a_mc(a1), Tar.XoUid{}, a_x(a1), Tar.AKv{0, 0}))
  do IO<Unit>:
    Unit <- line(is_ask(a1, 1, "nobody-here"), "root: an unknown user's name looked up")
    line(is_ask(a2, 3, "") && ids_are(Tar.mc_m(a_mc(a2)), 7, 8), "root: unknown user, empty group: numeric ids 7:8")

# not root: nothing looked up
def nonroot() -> IO(Unit):
  +a1 = ask(Tar.x_own(False{}, mc_of(mh(7, 8, "alice", "staff")), Tar.xs_new(False{})))
  line(is_ask(a1, 3, "") && ids_are(Tar.mc_m(a_mc(a1)), 7, 8), "non-root: no lookups")

def starts(+s: String, +a: U32, +b: U32) -> Bool:
  U32.is_eq(Hd.at(s, 0), a) && U32.is_eq(Hd.at(s, 1), b)

def mk(+p: String) -> Hd.Mh:
  Hd.Mh{p, 48, 420, 501, 20, U64.zero(), U64.zero(), 0, "u", "g", "", 0, 0}

def gz_name() -> IO(Unit):
  +p : String = SCon{Chr{31}, SCon{Chr{139}, "z/f"}}
  +h = Hd.head(mk(p))
  +p2 = "ab/" ++ p
  +h2 = Hd.head(mk(p2))
  do IO<Unit>:
    Unit <- line(starts(h, 46, 47), "gzip magic: the pax header's name starts with ./")
    line(starts(h2, 97, 98), "gzip magic: other names as bsdtar's")

# devices as non-root
def dmh(+p: String, +k: U32) -> Hd.Mh:
  Hd.Mh{p, k, 384, 501, 20, U64.zero(), U64.zero(), 0, "", "", "", 1, 3}

def dmc(+m: Hd.Mh) -> Tar.Mc:
  Tar.mc_plan(m, ["d", "c"], ["d"], "c", 0, False{}, "d/c", [])

# a skip: a message, the run marked bad, nothing asked of the fs
def skipped(r: Tar.Fx) -> Bool:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      match q, xo:
        case Tar.QSay{l}, Tar.XoSkip{}:
          Tar.xs_is_bad(x)
        case _, _:
          False{}
    case _:
      False{}

def mknods(r: Tar.Fx) -> Bool:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      match q:
        case Tar.QMknodAt{d, n, t, mo, a, b}:
          True{}
        case _:
          False{}
    case _:
      False{}

def sb(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      []
    case SCon{c, t}:
      match c:
        case Chr{n}:
          n <> sb(t)

def zs(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      0 <> zs(p)

# a char device, a block device, a FIFO
def dev_tar() -> List<&2, U32>:
  List.append(&2, U32, sb(Hd.head(dmh("c", 51)) ++ Hd.head(dmh("b", 52)) ++ Hd.head(dmh("p", 54))), zs(1024n))

def devices() -> IO(Unit):
  do IO<Unit>:
    Unit <- line(skipped(Tar.x_own(False{}, dmc(dmh("d/c", 51)), Tar.xs_new(False{}))) && skipped(Tar.x_own(False{}, dmc(dmh("d/c", 52)), Tar.xs_new(False{}))), "non-root: a char or block device is skipped at its start")
    Unit <- line(skipped(Tar.x_nod(dmh("d/c", 51), dmc(dmh("d/c", 51)), Tar.xs_new(False{}))), "non-root: the mknod guard skips a device")
    Unit <- line(mknods(Tar.x_nod(dmh("d/c", 54), dmc(dmh("d/c", 54)), Tar.xs_new(False{}))) && mknods(Tar.x_nod(dmh("d/c", 51), dmc(dmh("d/c", 51)), Tar.xs_new(True{}))), "a FIFO (any user), a device (root): mknod asked")
    Unit <- line(Wo.unpriv(Tar.x_trace_w(dev_tar(), False{}, Tar.w_empty())), "non-root model run of a device archive: unpriv(x_trace_w)")
    line(Tar.extract_died(dev_tar(), False{}, Tar.w_empty()) && U32.is_eq(Fs.euid(Tar.w_empty()), 1), "non-root model run of a device archive: exit status 2")

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- root_found()
    Unit <- root_missing()
    Unit <- nonroot()
    Unit <- devices()
    gz_name()
