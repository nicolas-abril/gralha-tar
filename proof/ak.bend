# The window kit: tar's requests that carry a fresh window, each unfolded
# once. A closed Array.new(U32, 18n, 0) (2^18 cells) costs a full walk in
# any conversion that the rigid pass does not settle (two copies are
# compared cell by cell), so the program's defs that build one (x_dash,
# x_size, in_go/x_gz through gz_start's reader) are unfolded here, once,
# over variables, and the proofs use these by instantiation. Lemmas that
# only carry a window along state it as a variable array A instead.
#   XDK: x_dash(True, ..) is the first fill of the standard input.
#   XIF/XIK: x_in at a variable file name is x_dash, stuck on the name (no
#     window is built); at "-" it is that fill.
#   SWK: the SXWho step at any answer and file name is x_in (stuck too).
#   XSK: x_size is the first read of a file of size bytes.
#   XZK: x_sized of a good fstat is x_size.
#   IGK/XGK: in_go(True, ..) and x_gz(True, ..) are the gzip source's look.
#   GSK: gz_start is the reader's start, as Sc.start builds it.
#   SIK/FRK: the first fill's and first read's answers, at any window w.
#   RFK: a full read goes on. TPK: a turn is its state and its answer.
import Base
import ../core.bend as Tar
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/u64/u64.bend as U64

def XDK(+gz: Bool, +x: Tar.Xs, +v: Bool, +file: String) -> {Tar.x_dash(True{}, gz, x, v, file) == Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{gz, x, v}} : Tar.Go}:
  {==}

def XIF(+gz: Bool, +x: Tar.Xs, +v: Bool, +f: String) -> {Tar.x_in(gz, x, v, f) == Tar.x_dash(String.eq(f, "-"), gz, x, v, f) : Tar.Go}:
  {==}

def XIK(+gz: Bool, +x: Tar.Xs, +v: Bool) -> {Tar.x_in(gz, x, v, "-") == Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{gz, x, v}} : Tar.Go}:
  Equal.trans(Tar.Go, Tar.x_in(gz, x, v, "-"), Tar.x_dash(String.eq("-", "-"), gz, x, v, "-"), Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{gz, x, v}}, XIF(gz, x, v, "-"),
    Equal.trans(Tar.Go, Tar.x_dash(String.eq("-", "-"), gz, x, v, "-"), Tar.x_dash(True{}, gz, x, v, "-"), Tar.Go{Tar.QFillIn{"/dev/stdin", U64.zero(), Array.new(U32, 18n, 0), 0, Tar.wcap()}, Tar.SXIn{gz, x, v}},
      Equal.cong(Bool, Tar.Go, b => Tar.x_dash(b, gz, x, v, "-"), String.eq("-", "-"), True{}, {==}), XDK(gz, x, v, "-")))

def SWK(+gz: Bool, +v: Bool, +f: String, +u: U32, +g: U32, +k: U32, -mw: Tar.Mw) -> {Tar.m_steps(1n, Tar.Mt{Tar.SXWho{gz, v, f}, Tar.Mr{Tar.AWho{u, g, k}, mw, False{}}}) == Tar.m_turn(Tar.x_in(gz, Tar.xs_new(U32.is_eq(u, 0)), v, f), mw) : Tar.Mt}:
  {==}

def XSK(+gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +size: U64.U64) -> {Tar.x_size(gz, x, v, fd, size) == Tar.Go{Tar.QPreadIn{fd, U64.zero(), Array.new(U32, 18n, 0), 0, U64.clamp(size, Tar.wcap())}, Tar.SXFirst{gz, x, v, fd, size, U64.clamp(size, Tar.wcap())}} : Tar.Go}:
  {==}

def XZK(-gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, -t: U32, -mode: U32, -uid: U32, -gid: U32, +size: U64.U64, -mtime: U64.U64, -ns: U32, -dev: U64.U64, -ino: U64.U64, -nlink: U32, -maj: U32, -min: U32)
    -> {Tar.x_sized(True{}, gz, x, v, fd, Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}) == Tar.x_size(gz, x, v, fd, size) : Tar.Go}:
  {==}

def IGK(+sh: Bool, -a: Array<U32>, +got: U32, +o: U64.U64, +x: Tar.Xs, +v: Bool) -> {Tar.in_go(True{}, sh, a, got, o, x, v) == Tar.pl_go(Tar.xinner(o), o, Tar.AcRd{Tar.WHead{0}, Tar.gz_start(a, got, Bool.pick(U64.U64, sh, U64.from_u32(got), o), 1048576), Tar.in_fd()}, x, v) : Tar.Go}:
  {==}

def XGK(-a: Array<U32>, +x: Tar.Xs, +v: Bool, +fd: U32, +size: U64.U64, +k: U32) -> {Tar.x_gz(True{}, a, x, v, fd, size, k) == Tar.pl_go(Tar.xinner(size), Tar.u64_max(), Tar.AcRd{Tar.WHead{0}, Tar.gz_start(a, k, size, 1048576), fd}, x, v) : Tar.Go}:
  {==}

def GSK(-a: Array<U32>, +k: U32, +size: U64.U64, +cin: U32) -> {Tar.gz_start(a, k, size, cin) == Tar.gz_after(Rr.more(Rr.start(a, k, U64.eq(U64.from_u32(k), size), 18n), Rr.out_lim()), Rr.Gi{U64.zero(), size, cin}) : Rr.Gq}:
  {==}

def SIK(+gz: Bool, +x: Tar.Xs, +v: Bool, -w: Array<U32>, +got: U32) -> {Tar.step(Tar.SXIn{gz, x, v}, Tar.AData{(w, got)}) == Tar.in_peek(Gz.is_gzip(w), got, gz, x, v) : Tar.Go}:
  {==}

def FRK(+gz: Bool, +x: Tar.Xs, +v: Bool, +fd: U32, +size: U64.U64, +k: U32, -w: Array<U32>, +err: U32, +got: U32) -> {Tar.step(Tar.SXFirst{gz, x, v, fd, size, k}, Tar.ARead{w, err, got}) == Tar.rd_full(Tar.rd_ok(err, got, k), Tar.x_first(Gz.is_gzip(w), gz, x, v, fd, size, k)) : Tar.Go}:
  {==}

def RFK(-g: Tar.Go) -> {Tar.rd_full(True{}, g) == g : Tar.Go}:
  {==}

def TPK(-q: Tar.Req, -st: Tar.St, -mw: Tar.Mw) -> {Tar.m_turn(Tar.Go{q, st}, mw) == Tar.Mt{st, Tar.m_answer(q, mw)} : Tar.Mt}:
  {==}
