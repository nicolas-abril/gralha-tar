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
#   (tar_unprivileged's trace check) and ends with exit status 2;
# - a cut archive (plain: the input ends inside a member's data; gzip'd:
#   the gzip stream is cut there): the data read so far is written, the
#   run exits non-zero, and the member's descriptor is closed before the
#   deferred directories' pass (the trace's open handles at the end are
#   all read-only directories: none open for writing). Gzip'd, the bytes
#   decoded before the damage are walked first (core.bend's gz_after),
#   then the damage stops tar;
# - the model runs' descriptor limit (core.bend m_om): an open the model
#   answers with a descriptor of 2^32 - 1 or more fails (EMFILE: kind 6,
#   errno 24), the world and descriptors are left as they were and the
#   trace logs the failure; 2^32 - 2 is answered as it is.
# Prints one "ok"/"FAIL" line per check.
# Usage: bend tests/units.bend
import Base
import ../../bend2-libs/u64/u64.bend as U64
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../world.bend as Wo
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../fs.bend as Fs
import ../fst.bend as Ft
import ../fsm.bend as M

def mh(+uid: U32, +gid: U32, +un: String, +gn: String) -> Hd.Mh:
  Hd.Mh{"d/f", 48, 420, uid, gid, U64.zero(), U64.zero(), 0, un, gn, "", 0, 0}

def mc_of(+m: Hd.Mh) -> Tar.Mc:
  Tar.mc_plan(m, ["d", "f"], [], "f", 0, False{}, "d/f", [], U64.zero(), U64.zero())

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
  Tar.mc_plan(m, ["d", "c"], ["d"], "c", 0, False{}, "d/c", [], U64.zero(), U64.zero())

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
    Unit <- line(Wo.unpriv(Tar.x_trace_w(dev_tar(), False{}, "-", 1, Tar.w_empty())), "non-root model run of a device archive: unpriv(x_trace_w)")
    line(Tar.extract_died(dev_tar(), False{}, "-", 1, Tar.w_empty()) && U32.is_eq(Fs.euid(Tar.w_empty()), 1), "non-root model run of a device archive: exit status 2")

# a cut archive
# n copies of b before acc (tail calls: long lists)
def rep_on(n: Nat, +b: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n+p:
      rep_on(p, b, b <> acc)

def len_is(l: List<&2, U32>, +n: Nat) -> Bool:
  match l, n:
    case Nil{}, 0n:
      True{}
    case Con{h, t}, 1n+p:
      len_is(t, p)
    case _, _:
      False{}

def fmh(+p: String, +k: U32, +mode: U32, +sz: U32) -> Hd.Mh:
  Hd.Mh{p, k, mode, 501, 20, U64.from_u32(sz), U64.zero(), 0, "", "", "", 0, 0}

# a directory d, then d/f of 100000 bytes cut after n of them
def cut_tar(n: Nat) -> List<&2, U32>:
  List.append(&2, U32, sb(Hd.head(fmh("d", 53, 493, 0)) ++ Hd.head(fmh("d/f", 48, 420, 100000))), rep_on(n, 65, []))

# the same archive gzip'd and cut: a gzip header, then a stored block
# that declares 65535 bytes, cut after the tar's bytes (no trailer)
def cut_tgz(n: Nat) -> List<&2, U32>:
  List.append(&2, U32, [31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 0, 255, 255, 0, 0], cut_tar(n))

# whether l starts with n bytes b
def pre_is(l: List<&2, U32>, +n: Nat, +b: U32) -> Bool:
  match l, n:
    case r, 0n:
      True{}
    case Con{h, t}, 1n+p:
      U32.is_eq(h, b) && pre_is(t, p, b)
    case Nil{}, 1n+p:
      False{}

# a regular file whose data starts with n bytes b
def has_pre(ns: List<&2, Fs.Node>, +n: Nat, +b: U32) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case Fs.NReg{m, data}:
          pre_is(data, n, b) || has_pre(t, n, b)
        case _:
          has_pre(t, n, b)

def ro_dirs(hs: List<&2, Ft.Hd>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{h, t}:
      match h:
        case Ft.Hd{fd, dir, wr}:
          dir && Bool.not(wr) && ro_dirs(t)

def closed_ok(m: Maybe<&2, List<&2, Ft.Hd>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{hs}:
      ro_dirs(hs)

def has_reg(ns: List<&2, Fs.Node>, +n: Nat) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{h, t}:
      match h:
        case Fs.NReg{m, data}:
          len_is(data, n) || has_reg(t, n)
        case _:
          has_reg(t, n)

# a stop inside a member's data (fd 7): a close of 7, then the stop
def is_stop(st: Tar.St) -> Bool:
  match st:
    case Tar.SXStop{x, l, f, o}:
      True{}
    case _:
      False{}

def closes(g: Tar.Go, +fd: U32) -> Bool:
  match g:
    case Tar.Go{q, st}:
      match q:
        case Tar.QClose{d}:
          U32.is_eq(d, fd) && is_stop(st)
        case _:
          False{}

def ac_closes(r: Tar.Act, +fd: U32) -> Bool:
  match r:
    case Tar.AcGo{g}:
      closes(g, fd)
    case _:
      False{}

def wd() -> Tar.Want:
  Tar.WData{7, fmh("f", 48, 420, 10), U64.from_u32(10), 0, 0}

def cin() -> Tar.Src:
  Tar.CIn{0, U64.zero(), False{}, "-"}

def cut() -> IO(Unit):
  do IO<Unit>:
    Unit <- line(closed_ok(Ft.tstate(Tar.x_trace_w(cut_tar(300n), False{}, "-", 1, Tar.w_empty()))), "cut archive: the data descriptor closed before the deferred pass (trace ok, no write handle left)")
    Unit <- line(Tar.extract_died(cut_tar(300n), False{}, "-", 1, Tar.w_empty()) && has_reg(Fs.nodes(Tar.run_extract(cut_tar(300n), False{}, "-", 1, Tar.w_empty())), 300n), "cut archive: its 300 data bytes written, exit status not 0")
    Unit <- line(closes(Tar.x_wrote(False{}, 28, wd(), Array.new(U32, 4n, 0), cin(), 0n, U64.zero(), Tar.xs_new(False{}), False{}), 7), "write error: the data descriptor closed first")
    Unit <- line(ac_closes(Tar.rd_step(0n, U64.zero(), wd(), Rr.GBad{Rr.RBadCrc{}}, Tar.in_fd(), Tar.xs_new(False{}), False{}), 7), "bad gzip data inside a member's data: its descriptor closed first")
    Unit <- line(closed_ok(Ft.tstate(Tar.x_trace_w(cut_tgz(300n), True{}, "-", 1, Tar.w_empty()))), "cut tgz: the data descriptor closed before the deferred pass (trace ok, no write handle left)")
    line(Tar.extract_died(cut_tgz(300n), True{}, "-", 1, Tar.w_empty()) && has_pre(Fs.nodes(Tar.run_extract(cut_tgz(300n), True{}, "-", 1, Tar.w_empty())), 300n, 65), "cut tgz: the 300 data bytes decoded before the cut written, exit status not 0")

# walk fuel: an fs answer spends a unit (the deferred pass's too); with
# none left (f = 0, o = 0) tar x dies "tar: step limit"; at f = 0 with o
# left it goes on; wrap hands the walk's (f, o) to a deferred pass begun
# by walk_next
def go_q(g: Tar.Go) -> U32:
  match g:
    case Tar.Go{q, st}:
      match q:
        case Tar.QDie{l}:
          Bool.pick(U32, String.eq(l, "tar: step limit"), 1, 2)
        case Tar.QDone{}:
          3
        case _:
          4

def fin_fo(g: Tar.Go, +f: Nat, +o: U64.U64) -> Bool:
  match g:
    case Tar.Go{q, st}:
      match st:
        case Tar.SX{mc, xo, x, k}:
          match k:
            case Tar.CxFin{rest, code, line, f2, o2}:
              Nat.is_eq(f, f2) && U64.eq(o, o2)
            case _:
              False{}
        case _:
          False{}

def sx_fin(+f: Nat, +o: U64.U64) -> Tar.St:
  Tar.SX{mc_of(mh(0, 0, "", "")), Tar.XoSkip{}, Tar.xs_new(False{}), Tar.CxFin{[], 0, "", f, o}}

def fuel() -> IO(Unit):
  do IO<Unit>:
    Unit <- line(U32.is_eq(go_q(Tar.step(sx_fin(0n, U64.zero()), Tar.ANum{0})), 1), "fuel: an fs answer with no fuel left: tar: step limit")
    Unit <- line(U32.is_eq(go_q(Tar.step(sx_fin(0n, U64.from_u32(1)), Tar.ANum{0})), 3), "fuel: an fs answer at f = 0 with a yield left goes on")
    Unit <- line(U32.is_eq(go_q(Tar.step(sx_fin(2n, U64.zero()), Tar.ANum{0})), 3), "fuel: an fs answer at f = 2 goes on")
    line(fin_fo(Tar.wrap(Tar.Go{Tar.QClose{3}, sx_fin(0n, U64.zero())}, cin(), 5n, U64.from_u32(7)), 5n, U64.from_u32(7)), "fuel: wrap gives a deferred pass the walk's (f, o)")

def fl_ps() -> M.Ps:
  M.Ps{Tar.w_empty(), []}

def fl_r() -> Ft.Rq:
  Ft.QOpen{M.DCwd{}, "d", Tar.m_fl(49), 0}

def fl_mr(+v: Nat) -> Tar.Mr:
  Tar.m_om(Ft.Man{M.Ps{Tar.w_empty(), [M.FdNone{}]}, Ft.ARs{M.ROk{v}}}, fl_r(), fl_ps(), [], [], 1, [], [], [])

def fl_kv(a: Tar.Ans, +k: U32, +v: U32) -> Bool:
  match a:
    case Tar.AKv{k2, v2}:
      U32.is_eq(k, k2) && U32.is_eq(v, v2)
    case _:
      False{}

def no_muts(ms: List<&2, Fs.Mut>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{h, t}:
      False{}

def fl_failed(r: Tar.Mr) -> Bool:
  match r:
    case Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, stop}:
      match tr:
        case Con{Ft.Ev{q, Ft.ARs{M.RErr{M.EOther{}}}}, Nil{}}:
          fl_kv(a, 6, 24) && Nat.is_eq(M.flen(M.ps_fds(ps)), 0n) && no_muts(ms)
        case _:
          False{}

def fl_ok(r: Tar.Mr, +v: U32) -> Bool:
  match r:
    case Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, stop}:
      match tr:
        case Con{Ft.Ev{q, Ft.ARs{M.ROk{x}}}, Nil{}}:
          fl_kv(a, 0, v) && Nat.is_eq(M.flen(M.ps_fds(ps)), 1n)
        case _:
          False{}

def fdlimit() -> IO(Unit):
  do IO<Unit>:
    Unit <- line(fl_ok(fl_mr(4294967294n), 4294967294), "fd limit: descriptor 2^32 - 2 answered as it is")
    Unit <- line(fl_failed(fl_mr(4294967295n)), "fd limit: descriptor 2^32 - 1 (AT_FDCWD's word) fails EMFILE, world kept, failure traced")
    line(fl_failed(fl_mr(Nat.add(4294967295n, 6n))), "fd limit: descriptor 2^32 + 5 (would wrap to 5) fails EMFILE, world kept, failure traced")

def main() -> IO(Unit):
  do IO<Unit>:
    Unit <- fuel()
    Unit <- fdlimit()
    Unit <- root_found()
    Unit <- root_missing()
    Unit <- nonroot()
    Unit <- devices()
    Unit <- cut()
    gz_name()
