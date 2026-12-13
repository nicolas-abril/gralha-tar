# tar: a bsdtar-style archiver in Bend — create, list and extract ustar
# archives, gzip'd or not, with a DEFLATE encoder (dynamic Huffman over
# LZ77) and decoder from the gralha libraries. The command line is bsdtar's spelling;
# with no arguments, it is read from the TAR_ARGS environment variable:
#
#   bend tar.bend -czvf out.tgz a.txt b.txt
#   ./tar -tzf out.tgz
#   TAR_ARGS="-xvf in.tar" ./tar
#
# Flags: c create, x extract, t list, f FILE (- for stdin/stdout), z gzip,
# v verbose, 0-9 the gzip level (6 by default); bundled with or without
# the leading dash. There is no mkdir or readdir, so an archive holds the
# files named on the command line and directory entries are skipped.
#
# All of tar is the pure step machine of core.bend: this
# file only performs its requests, one effect each, and feeds the answers
# back. Proofs about Tar.step (and Tar.run_create, Tar.run_extract, which
# run it against a pure world) are about the code this binary runs.
import Base
import ../bend2-libs/byte-words/io.bend as WIO
import ./core.bend as Tar
import ../bend2-libs/u64/u64.bend as U64
import ../bend2-libs/posix-at/at.bend as At

# one request q, performed, and its answer fed to the machine, whose next
# request goes to k; a finished run (QDie, QDone) ends here
def one(q: Tar.Req, st: Tar.St, k: Tar.Go -> IO(Unit)) -> IO(Unit):
  match q:
    case Tar.QArgs{}:
      IO.bind(List<String>, Unit, IO.args(), x => k(Tar.step(st, Tar.AArgs{x})))
    case Tar.QEnv{name}:
      IO.bind(Result<&1, &1, U32 & String, String>, Unit, IO.get_env(name), x => k(Tar.step(st, Tar.AEnv{x})))
    case Tar.QThreads{}:
      IO.bind(U32, Unit, IO.thread_count(), x => k(Tar.step(st, Tar.ANum{x})))
    case Tar.QSize{name}:
      IO.bind(U32 & U32, Unit, WIO.file_size64(name), x => k(Tar.step(st, Tar.ans_size(x))))
    case Tar.QFill{name, +off, a, start, n}:
      IO.bind(Array<U32>, Unit, WIO.fill_at64(name, U64.high(off), U64.low(off), a, start, n), x => k(Tar.step(st, Tar.AArr{x})))
    case Tar.QFillIn{name, off, a, start, n}:
      IO.bind(Array<U32> & U32, Unit, WIO.fill_in(a, start, n), x => k(Tar.step(st, Tar.AData{x})))
    case Tar.QPut{name, a, start, n}:
      IO.bind(Array<U32>, Unit, WIO.write(name, a, start, n), x => k(Tar.step(st, Tar.AArr{x})))
    case Tar.QAppend{name, a, start, n}:
      IO.bind(Array<U32>, Unit, WIO.append_at(name, a, start, n), x => k(Tar.step(st, Tar.AArr{x})))
    case Tar.QSay{line}:
      IO.bind(Unit, Unit, IO.print_err(line), x => k(Tar.step(st, Tar.AGo{})))
    case Tar.QPrint{line}:
      IO.bind(Unit, Unit, IO.print(line), x => k(Tar.step(st, Tar.AGo{})))
    case Tar.QDie{line}:
      IO.die(Unit, 1, line)
    case Tar.QExit{code, line}:
      IO.die(Unit, code, line)
    case Tar.QOpenAt{d, name, fl, mode}:
      IO.bind(U32 & U32, Unit, At.open_raw(d, name, fl, mode), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QStatAt{d, name, follow}:
      IO.bind(U32 & U32 & List<U32>, Unit, At.stat_raw(d, name, follow), x => k(Tar.step(st, Tar.ans_stat(x))))
    case Tar.QReadDir{fd}:
      IO.bind(U32 & List<String>, Unit, At.readdir_raw(fd), x => k(Tar.step(st, Tar.ans_names(x))))
    case Tar.QReadLinkAt{d, name}:
      IO.bind(U32 & String, Unit, At.readlink_raw(d, name), x => k(Tar.step(st, Tar.ans_str(x))))
    case Tar.QPread{fd, +off, a, start, n}:
      IO.bind(Array<U32> & U32 & U32, Unit, At.pread_raw(fd, U64.high(off), U64.low(off), a, start, n), x => k(Tar.step(st, Tar.ans_read(x))))
    case Tar.QWrite{fd, a, start, n}:
      IO.bind(Array<U32> & U32, Unit, At.write_raw(fd, a, start, n), x => k(Tar.step(st, Tar.ans_wr(x))))
    case Tar.QClose{fd}:
      IO.bind(U32, Unit, At.close_raw(fd), x => k(Tar.step(st, Tar.ANum{x})))
    case Tar.QMkdirAt{d, name, mode}:
      IO.bind(U32 & U32, Unit, At.mkdir_raw(d, name, mode), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QUnlinkAt{d, name, rmdir}:
      IO.bind(U32 & U32, Unit, At.unlink_raw(d, name, rmdir), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QSymlinkAt{target, d, name}:
      IO.bind(U32 & U32, Unit, At.symlink_raw(target, d, name), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QLinkAt{od, oname, d, name}:
      IO.bind(U32 & U32, Unit, At.link_raw(od, oname, d, name), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QMknodAt{d, name, t, mode, maj, min}:
      IO.bind(U32 & U32, Unit, At.mknod_raw(d, name, t, mode, maj, min), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QFMeta{fd, own, uid, gid, mode, +mtime, ns}:
      IO.bind(U32, Unit, At.fmeta_raw(fd, own, uid, gid, mode, U64.high(mtime), U64.low(mtime), ns), x => k(Tar.step(st, Tar.ANum{x})))
    case Tar.QLMetaAt{d, name, own, uid, gid, setmode, mode, +mtime, ns}:
      IO.bind(U32, Unit, At.lmeta_raw(d, name, own, uid, gid, setmode, mode, U64.high(mtime), U64.low(mtime), ns), x => k(Tar.step(st, Tar.ANum{x})))
    case Tar.QWho{}:
      IO.bind(U32 & U32 & U32, Unit, At.who_raw(), x => k(Tar.step(st, Tar.ans_who(x))))
    case Tar.QUserName{id}:
      IO.bind(String, Unit, At.uname_raw(id), x => k(Tar.step(st, Tar.ans_s(x))))
    case Tar.QGroupName{id}:
      IO.bind(String, Unit, At.gname_raw(id), x => k(Tar.step(st, Tar.ans_s(x))))
    case Tar.QUserId{name}:
      IO.bind(U32 & U32, Unit, At.uid_raw(name), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QGroupId{name}:
      IO.bind(U32 & U32, Unit, At.gid_raw(name), x => k(Tar.step(st, Tar.ans_kv(x))))
    case Tar.QErrText{err}:
      IO.bind(String, Unit, At.strerror_raw(err), x => k(Tar.step(st, Tar.ans_s(x))))
    case Tar.QLTime{+t}:
      IO.bind(List<U32>, Unit, At.ltime_raw(U64.high(t), U64.low(t)), x => k(Tar.step(st, Tar.AWords{x})))
    case Tar.QEntry{m}:
      k(Tar.step(st, Tar.AGo{}))
    case Tar.QDone{}:
      IO.pure(Unit, Unit{})

# 2^d requests (one at d = 0), the machine's next request then going to k:
# depth 1 + p is depth p twice
def run(d: Nat, g: Tar.Go, k: Tar.Go -> IO(Unit)) -> IO(Unit):
  match d, g:
    case 0n, Tar.Go{q, st}:
      one(q, st, k)
    case 1n+(+p), g:
      run(p, g, h => run(p, h, k))

def main() -> IO(Unit):
  run(Tar.depth(), Tar.boot(), g => IO.die(Unit, 1, "tar: step limit"))
