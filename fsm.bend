# The filesystem model (fs.bend's World): what the *at() calls tar makes
# do to it, and tar's views of it.
#
# Calls: POSIX-like, one def each, over a process state Ps (the world and
# its open descriptors). A name is resolved from a directory (DCwd, or an
# open directory descriptor) component by component; '.' and '..' are
# understood ('..' of the root is the root), an absolute name starts at the
# root, and symlinks are followed in every component but a last one
# opened with O_NOFOLLOW (or one that the call never follows: mkdirat,
# unlinkat, symlinkat, linkat, mknodat, the NOFOLLOW stat and metadata
# calls); following more than 40 of them fails (ELOOP, kind NotDir like
# the C effects' NotRealDir). A call that adds or removes a name sets its
# directory's mtime to now; a write sets the file's. New nodes are owned
# by euid/egid; the umask is cleared from a new file's, directory's or
# node's mode. No permission is enforced, but only euid 0 may chown or make
# a device. Descriptors are numbered in opening order (never reused).
import Base
import ./fs.bend as Fs
import ../bend2-libs/u64/u64.bend as U64
import ../bend2-libs/ustar/hdr.bend as Hd

# Lists and strings
# -----------------

def napp(xs: List<&2, Fs.Node>, ys: List<&2, Fs.Node>) -> List<&2, Fs.Node>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> napp(t, ys)

def nlen(xs: List<&2, Fs.Node>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+nlen(t)

# the node at i; NFree past the end
def nget(xs: List<&2, Fs.Node>, i: Nat) -> Fs.Node:
  match xs, i:
    case Nil{}, i:
      Fs.NFree{}
    case Con{h, t}, 0n:
      h
    case Con{h, t}, 1n+p:
      nget(t, p)

# the list with the node at i replaced (unchanged past the end)
def nset(xs: List<&2, Fs.Node>, i: Nat, +n: Fs.Node) -> List<&2, Fs.Node>:
  match xs, i:
    case Nil{}, i:
      []
    case Con{h, t}, 0n:
      n <> t
    case Con{h, t}, 1n+p:
      h <> nset(t, p, n)

def sapp(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> sapp(t, ys)

def srev(s: String, acc: String) -> String:
  match s:
    case SNil{}:
      acc
    case SCon{h, t}:
      srev(t, SCon{h, acc})

def is_ch(s: String, c: U32) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{Chr{x}, t}:
      U32.is_eq(x, c)

# a component (reversed) onto the components so far (reversed), unless empty
def push(cur: String, acc: List<&2, String>) -> List<&2, String>:
  match cur:
    case SNil{}:
      acc
    case SCon{h, t}:
      srev(SCon{h, t}, "") <> acc

def sp_cur(sl: Bool, +x: U32, cur: String) -> String:
  match sl:
    case True{}:
      ""
    case False{}:
      SCon{Chr{x}, cur}

def sp_acc(sl: Bool, +cur: String, acc: List<&2, String>) -> List<&2, String>:
  match sl:
    case True{}:
      push(cur, acc)
    case False{}:
      acc

def sp(s: String, +cur: String, +acc: List<&2, String>) -> List<&2, String>:
  match s:
    case SNil{}:
      List.reverse(&2, String, push(cur, acc))
    case SCon{Chr{+x}, t}:
      sp(t, sp_cur(U32.is_eq(x, 47), x, cur), sp_acc(U32.is_eq(x, 47), cur, acc))

# a name's components: split at '/', empty ones dropped
def comps(s: String) -> List<&2, String>:
  sp(s, "", [])

def is_dot(+s: String) -> Bool:
  String.eq(s, ".")

def is_dotdot(+s: String) -> Bool:
  String.eq(s, "..")

def umasked(+mode: U32, +um: U32) -> U32:
  U32.and(U32.and(mode, U32.not(um)), 4095)

# Errors and answers
# ------------------

type Er is Data:
  ENoEnt{}
  EExist{}
  ENotDir{}
  ENotEmpty{}
  EIsDir{}
  EOther{}

type Rs is Data:
  ROk{v: Nat}
  RErr{e: Er}

# a call's directory argument
type Dir is Data:
  DCwd{}
  DFd{fd: Nat}

# an open descriptor: its inode, whether it may write, its offset
type Fd is Data:
  FdNone{}
  FdOpen{ino: Nat, wr: Bool, off: Nat}

type Ps is Data:
  Ps{w: Fs.World, fds: List<&2, Fd>}

type Pr is Data:
  Pr{ps: Ps, r: Rs}

# openat's flags
type Fl is Data:
  Fl{rd: Bool, wr: Bool, creat: Bool, excl: Bool, nofollow: Bool, directory: Bool}

# mknodat's kinds
type Nk is Data:
  NkFifo{}
  NkChr{}
  NkBlk{}

def ps_w(ps: Ps) -> Fs.World:
  match ps:
    case Ps{w, fds}:
      w

# Directories
# -----------

def kfind(ks: List<&2, Fs.Kid>, +n: String) -> Maybe<&2, Nat>:
  match ks:
    case Nil{}:
      None{}
    case Con{Fs.Kid{m, +i}, t}:
      Bool.pick(Maybe<&2, Nat>, String.eq(m, n), Some{i}, kfind(t, n))

def kids_of(n: Fs.Node) -> List<&2, Fs.Kid>:
  match n:
    case Fs.NDir{m, ks}:
      ks
    case _:
      []

def is_dir(n: Fs.Node) -> Bool:
  match n:
    case Fs.NDir{m, ks}:
      True{}
    case _:
      False{}

def has_kid(ks: List<&2, Fs.Kid>, +i: Nat) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{Fs.Kid{m, j}, t}:
      Bool.or(Nat.is_eq(j, i), has_kid(t, i))

# the first directory holding i (from index k on), else none
def pfind(ns: List<&2, Fs.Node>, +k: Nat, +i: Nat) -> Maybe<&2, Nat>:
  match ns:
    case Nil{}:
      None{}
    case Con{h, t}:
      Bool.pick(Maybe<&2, Nat>, has_kid(kids_of(h), i), Some{k}, pfind(t, 1n+k, i))

def mdef(m: Maybe<&2, Nat>, +d: Nat) -> Nat:
  match m:
    case None{}:
      d
    case Some{v}:
      v

# '..' of i: its directory (the root's is the root)
def parent(+ns: List<&2, Fs.Node>, +rt: Nat, +i: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(i, rt), rt, mdef(pfind(ns, 0n, i), rt))

# Resolution
# ----------

# what a component names
type Lk is Data:
  LMiss{}
  LDir{ino: Nat}
  LSym{ino: Nat, target: String}
  LFile{ino: Nat}

def lk_node(n: Fs.Node, +i: Nat) -> Lk:
  match n:
    case Fs.NDir{m, ks}:
      LDir{i}
    case Fs.NSym{m, t}:
      LSym{i, t}
    case Fs.NFree{}:
      LMiss{}
    case _:
      LFile{i}

def lk_find(m: Maybe<&2, Nat>, +ns: List<&2, Fs.Node>) -> Lk:
  match m:
    case None{}:
      LMiss{}
    case Some{+i}:
      lk_node(nget(ns, i), i)

def lk_name(dot: Bool, dd: Bool, +ns: List<&2, Fs.Node>, +rt: Nat, +d: Nat, +c: String) -> Lk:
  match dot, dd:
    case True{}, x:
      LDir{d}
    case False{}, True{}:
      LDir{parent(ns, rt, d)}
    case False{}, False{}:
      lk_find(kfind(kids_of(nget(ns, d)), c), ns)

def lk(+ns: List<&2, Fs.Node>, +rt: Nat, +d: Nat, +c: String) -> Lk:
  lk_name(is_dot(c), is_dotdot(c), ns, rt, d, c)

def lk_head(+ns: List<&2, Fs.Node>, +rt: Nat, +d: Nat, cs: List<&2, String>) -> Lk:
  match cs:
    case Nil{}:
      LMiss{}
    case Con{c, t}:
      lk(ns, rt, d, c)

# a name's last component found (dir, name, inode), missing in an
# existing directory, or an error
type Rv is Data:
  VHit{dir: Nat, name: String, ino: Nat}
  VMiss{dir: Nat, name: String}
  VErr{e: Er}

def r_miss(last: Bool, +d: Nat, +c: String) -> Rv:
  match last:
    case True{}:
      VMiss{d, c}
    case False{}:
      VErr{ENoEnt{}}

def r_file(last: Bool, +d: Nat, +c: String, +i: Nat) -> Rv:
  match last:
    case True{}:
      VHit{d, c, i}
    case False{}:
      VErr{ENotDir{}}

def r_loop(stop: Bool, +d: Nat, +c: String, +i: Nat) -> Rv:
  match stop:
    case True{}:
      VHit{d, c, i}
    case False{}:
      VErr{ENotDir{}}

def abs_start(abs: Bool, +rt: Nat, +d: Nat) -> Nat:
  match abs:
    case True{}:
      rt
    case False{}:
      d

# resolve the components cs from cur (lk: what cs's first names there);
# fuel: symlinks still allowed; (pd, pn): the last component's directory
# and name so far; follow: follow a symlink in the last component
def resolve(fuel: Nat, cs: List<&2, String>, lk: Lk, +ns: List<&2, Fs.Node>, +rt: Nat, +pd: Nat, +pn: String, +cur: Nat, +follow: Bool) -> Rv:
  match fuel, cs, lk:
    case f, Nil{}, l:
      VHit{pd, pn, cur}
    case f, Con{+c, +rest}, LMiss{}:
      r_miss(List.is_empty(&2, String, rest), cur, c)
    case f, Con{+c, +rest}, LDir{+i}:
      resolve(f, rest, lk_head(ns, rt, i, rest), ns, rt, cur, c, i, follow)
    case f, Con{+c, +rest}, LFile{+i}:
      r_file(List.is_empty(&2, String, rest), cur, c, i)
    case 0n, Con{+c, +rest}, LSym{+i, +tg}:
      r_loop(Bool.and(List.is_empty(&2, String, rest), Bool.not(follow)), cur, c, i)
    case 1n+f, Con{+c, +rest}, LSym{+i, +tg}:
      +st = abs_start(is_ch(tg, 47), rt, cur)
      +nc = sapp(comps(tg), rest)
      Bool.pick(Rv, Bool.and(List.is_empty(&2, String, rest), Bool.not(follow)), VHit{cur, c, i}, resolve(f, nc, lk_head(ns, rt, st, nc), ns, rt, st, ".", st, follow))

def sym_fuel() -> Nat:
  40n

def res_go(empty: Bool, +w: Fs.World, +d: Nat, +name: String, +follow: Bool) -> Rv:
  match empty:
    case True{}:
      VErr{ENoEnt{}}
    case False{}:
      +ns = Fs.nodes(w)
      +rt = Fs.root(w)
      +st = abs_start(is_ch(name, 47), rt, d)
      +cs = comps(name)
      resolve(sym_fuel(), cs, lk_head(ns, rt, st, cs), ns, rt, st, ".", st, follow)

# name from directory inode d
def res(+w: Fs.World, +d: Nat, +name: String, +follow: Bool) -> Rv:
  res_go(String.is_empty(name), w, d, name, follow)

# Descriptors
# -----------

def fget(fds: List<&2, Fd>, i: Nat) -> Fd:
  match fds, i:
    case Nil{}, i:
      FdNone{}
    case Con{h, t}, 0n:
      h
    case Con{h, t}, 1n+p:
      fget(t, p)

def fset(fds: List<&2, Fd>, i: Nat, +x: Fd) -> List<&2, Fd>:
  match fds, i:
    case Nil{}, i:
      []
    case Con{h, t}, 0n:
      x <> t
    case Con{h, t}, 1n+p:
      h <> fset(t, p, x)

def flen(fds: List<&2, Fd>) -> Nat:
  match fds:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+flen(t)

def fadd(fds: List<&2, Fd>, +x: Fd) -> List<&2, Fd>:
  match fds:
    case Nil{}:
      [x]
    case Con{h, t}:
      h <> fadd(t, x)

# a directory argument's inode
type Dr is Data:
  DOk{ino: Nat}
  DBad{e: Er}

def dfd(f: Fd, +ns: List<&2, Fs.Node>) -> Dr:
  match f:
    case FdNone{}:
      DBad{EOther{}}
    case FdOpen{+i, wr, off}:
      Bool.pick(Dr, is_dir(nget(ns, i)), DOk{i}, DBad{ENotDir{}})

def dres(+ps: Ps, d: Dir) -> Dr:
  match ps, d:
    case Ps{w, fds}, DCwd{}:
      DOk{Fs.cwd(w)}
    case Ps{w, fds}, DFd{fd}:
      dfd(fget(fds, fd), Fs.nodes(w))

# name from a directory argument
def dres_name(dr: Dr, +w: Fs.World, +name: String, +follow: Bool) -> Rv:
  match dr:
    case DOk{d}:
      res(w, d, name, follow)
    case DBad{e}:
      VErr{e}

def at(+ps: Ps, d: Dir, +name: String, +follow: Bool) -> Rv:
  dres_name(dres(ps, d), ps_w(ps), name, follow)

# World updates
# -------------

def w_nodes(w: Fs.World, ns: List<&2, Fs.Node>) -> Fs.World:
  match w:
    case Fs.World{o, r, c, us, gs, u, g, k, t}:
      Fs.World{ns, r, c, us, gs, u, g, k, t}

def m_time(m: Fs.Meta, +t: U64.U64) -> Fs.Meta:
  match m:
    case Fs.Meta{md, o, x, u, g}:
      Fs.Meta{md, t, 0, u, g}

def kapp(ks: List<&2, Fs.Kid>, +k: Fs.Kid) -> List<&2, Fs.Kid>:
  match ks:
    case Nil{}:
      [k]
    case Con{h, t}:
      h <> kapp(t, k)

def krm(ks: List<&2, Fs.Kid>, +n: String) -> List<&2, Fs.Kid>:
  match ks:
    case Nil{}:
      []
    case Con{Fs.Kid{+m, +i}, +t}:
      Bool.pick(List<&2, Fs.Kid>, String.eq(m, n), t, Fs.Kid{m, i} <> krm(t, n))

def n_addkid(n: Fs.Node, +t: U64.U64, +k: Fs.Kid) -> Fs.Node:
  match n:
    case Fs.NDir{m, ks}:
      Fs.NDir{m_time(m, t), kapp(ks, k)}
    case o:
      o

def n_rmkid(n: Fs.Node, +t: U64.U64, +name: String) -> Fs.Node:
  match n:
    case Fs.NDir{m, ks}:
      Fs.NDir{m_time(m, t), krm(ks, name)}
    case o:
      o

# name -> i in directory d (its mtime now)
def addkid(+w: Fs.World, +d: Nat, +name: String, +i: Nat) -> Fs.World:
  +ns = Fs.nodes(w)
  w_nodes(w, nset(ns, d, n_addkid(nget(ns, d), Fs.now(w), Fs.Kid{name, i})))

def rmkid(+w: Fs.World, +d: Nat, +name: String) -> Fs.World:
  +ns = Fs.nodes(w)
  w_nodes(w, nset(ns, d, n_rmkid(nget(ns, d), Fs.now(w), name)))

# a new node, named name in d: its inode is the next index
def mknode(+w: Fs.World, +d: Nat, +name: String, +n: Fs.Node) -> Fs.World:
  +ns = Fs.nodes(w)
  addkid(w_nodes(w, napp(ns, [n])), d, name, nlen(ns))

def new_meta(+w: Fs.World, +mode: U32) -> Fs.Meta:
  Fs.Meta{umasked(mode, Fs.umask(w)), Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}

def ps_set(ps: Ps, +w: Fs.World) -> Ps:
  match ps:
    case Ps{o, fds}:
      Ps{w, fds}

def ok_w(+ps: Ps, +w: Fs.World) -> Pr:
  Pr{ps_set(ps, w), ROk{0n}}

def err(+ps: Ps, +e: Er) -> Pr:
  Pr{ps, RErr{e}}

def is_root(+w: Fs.World) -> Bool:
  U32.is_eq(Fs.euid(w), 0)

# Calls
# -----

# a new descriptor for i
def fd_new(ps: Ps, +i: Nat, +wr: Bool) -> Pr:
  match ps:
    case Ps{w, +fds}:
      Pr{Ps{w, fadd(fds, FdOpen{i, wr, 0n})}, ROk{flen(fds)}}

def op_hit(+ps: Ps, +fl: Fl, n: Fs.Node, +i: Nat) -> Pr:
  match fl, n:
    case Fl{rd, wr, cr, True{}, nf, dir}, n:
      err(ps, EExist{})
    case Fl{rd, wr, cr, False{}, nf, True{}}, Fs.NDir{m, ks}:
      fd_new(ps, i, False{})
    case Fl{rd, wr, cr, False{}, nf, True{}}, Fs.NSym{m, t}:
      err(ps, ENotDir{})
    case Fl{rd, wr, cr, False{}, nf, True{}}, n:
      err(ps, ENotDir{})
    case Fl{rd, True{}, cr, False{}, nf, False{}}, Fs.NDir{m, ks}:
      err(ps, EIsDir{})
    case Fl{rd, wr, cr, False{}, True{}, False{}}, Fs.NSym{m, t}:
      err(ps, ENotDir{})
    case Fl{rd, +wr, cr, False{}, nf, False{}}, n:
      fd_new(ps, i, wr)

def op_miss(+ps: Ps, +fl: Fl, +d: Nat, +name: String, +mode: U32) -> Pr:
  match fl:
    case Fl{rd, +wr, True{}, ex, nf, False{}}:
      +w = ps_w(ps)
      fd_new(ps_set(ps, mknode(w, d, name, Fs.NReg{new_meta(w, mode), []})), nlen(Fs.nodes(w)), wr)
    case Fl{rd, wr, cr, ex, nf, dir}:
      err(ps, ENoEnt{})

def op_rv(+ps: Ps, +fl: Fl, rv: Rv, +mode: U32) -> Pr:
  match rv:
    case VHit{d, n, +i}:
      op_hit(ps, fl, nget(Fs.nodes(ps_w(ps)), i), i)
    case VMiss{+d, +n}:
      op_miss(ps, fl, d, n, mode)
    case VErr{e}:
      err(ps, e)

def fl_follow(fl: Fl) -> Bool:
  match fl:
    case Fl{rd, wr, cr, ex, nf, dir}:
      Bool.not(Bool.or(nf, Bool.and(cr, ex)))

# openat(d, name, flags, mode): a descriptor. O_CREAT|O_EXCL fails on any
# existing name (a symlink too); O_NOFOLLOW fails on a symlink; O_DIRECTORY
# on a non-directory; writing on a directory
def openat(+ps: Ps, d: Dir, +name: String, +fl: Fl, +mode: U32) -> Pr:
  op_rv(ps, fl, at(ps, d, name, fl_follow(fl)), mode)

def new_at(rv: Rv, +ps: Ps, +n: Fs.Node) -> Pr:
  match rv:
    case VHit{d, nm, i}:
      err(ps, EExist{})
    case VMiss{+d, +nm}:
      ok_w(ps, mknode(ps_w(ps), d, nm, n))
    case VErr{e}:
      err(ps, e)

# mkdirat(d, name, mode)
def mkdirat(+ps: Ps, d: Dir, +name: String, +mode: U32) -> Pr:
  new_at(at(ps, d, name, False{}), ps, Fs.NDir{new_meta(ps_w(ps), mode), []})

# symlinkat(target, d, name): mode 0777, the umask not applied
def symlinkat(+ps: Ps, +target: String, d: Dir, +name: String) -> Pr:
  +w = ps_w(ps)
  new_at(at(ps, d, name, False{}), ps, Fs.NSym{Fs.Meta{511, Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, target})

def nk_node(k: Nk, +m: Fs.Meta, +maj: U32, +min: U32) -> Fs.Node:
  match k:
    case NkFifo{}:
      Fs.NFifo{m}
    case NkChr{}:
      Fs.NDev{m, False{}, maj, min}
    case NkBlk{}:
      Fs.NDev{m, True{}, maj, min}

def nk_dev(k: Nk) -> Bool:
  match k:
    case NkFifo{}:
      False{}
    case NkChr{}:
      True{}
    case NkBlk{}:
      True{}

def mknod_go(denied: Bool, rv: Rv, +ps: Ps, +n: Fs.Node) -> Pr:
  match denied:
    case True{}:
      err(ps, EOther{})
    case False{}:
      new_at(rv, ps, n)

# mknodat(d, name, kind, mode, major, minor): a device only as euid 0
def mknodat(+ps: Ps, d: Dir, +name: String, +k: Nk, +mode: U32, +maj: U32, +min: U32) -> Pr:
  +w = ps_w(ps)
  mknod_go(Bool.and(nk_dev(k), Bool.not(is_root(w))), at(ps, d, name, False{}), ps, nk_node(k, new_meta(w, mode), maj, min))

def unl_node(rmdir: Bool, n: Fs.Node, +ps: Ps, +d: Nat, +nm: String) -> Pr:
  match rmdir, n:
    case True{}, Fs.NDir{m, Nil{}}:
      ok_w(ps, rmkid(ps_w(ps), d, nm))
    case True{}, Fs.NDir{m, Con{k, ks}}:
      err(ps, ENotEmpty{})
    case True{}, o:
      err(ps, ENotDir{})
    case False{}, Fs.NDir{m, ks}:
      err(ps, EIsDir{})
    case False{}, o:
      ok_w(ps, rmkid(ps_w(ps), d, nm))

def unl_hit(dots: Bool, +rmdir: Bool, +ps: Ps, +d: Nat, +nm: String, +i: Nat) -> Pr:
  match dots:
    case True{}:
      err(ps, EOther{})
    case False{}:
      unl_node(rmdir, nget(Fs.nodes(ps_w(ps)), i), ps, d, nm)

def unl_rv(rv: Rv, +rmdir: Bool, +ps: Ps) -> Pr:
  match rv:
    case VHit{+d, +nm, +i}:
      unl_hit(Bool.or(is_dot(nm), is_dotdot(nm)), rmdir, ps, d, nm, i)
    case VMiss{d, nm}:
      err(ps, ENoEnt{})
    case VErr{e}:
      err(ps, e)

# unlinkat(d, name, AT_REMOVEDIR if rmdir)
def unlinkat(+ps: Ps, d: Dir, +name: String, +rmdir: Bool) -> Pr:
  unl_rv(at(ps, d, name, False{}), rmdir, ps)

def lnk_new(rv: Rv, +ps: Ps, +i: Nat) -> Pr:
  match rv:
    case VHit{d, nm, x}:
      err(ps, EExist{})
    case VMiss{+d, +nm}:
      ok_w(ps, addkid(ps_w(ps), d, nm, i))
    case VErr{e}:
      err(ps, e)

def lnk_old(isdir: Bool, +rv: Rv, +ps: Ps, +i: Nat) -> Pr:
  match isdir:
    case True{}:
      err(ps, EOther{})
    case False{}:
      lnk_new(rv, ps, i)

def lnk_rv(ov: Rv, +nv: Rv, +ps: Ps) -> Pr:
  match ov:
    case VHit{d, nm, +i}:
      lnk_old(is_dir(nget(Fs.nodes(ps_w(ps)), i)), nv, ps, i)
    case VMiss{d, nm}:
      err(ps, ENoEnt{})
    case VErr{e}:
      err(ps, e)

# linkat(od, oname, d, name, 0): oname's symlink itself, not followed
def linkat(+ps: Ps, od: Dir, +oname: String, d: Dir, +name: String) -> Pr:
  lnk_rv(at(ps, od, oname, False{}), at(ps, d, name, False{}), ps)

def wr_node(n: Fs.Node, +t: U64.U64, +off: Nat, +bs: List<&2, U32>) -> Fs.Node:
  match n:
    case Fs.NReg{Fs.Meta{md, o, x, u, g}, +data}:
      Fs.NReg{Fs.Meta{md, t, 0, u, g}, List.append(&2, U32, List.take(&2, U32, data, off), List.append(&2, U32, bs, List.drop(&2, U32, data, Nat.add(off, List.length(&2, U32, bs)))))}
    case o:
      o

def wr_fd(f: Fd, +ps: Ps, +fd: Nat, +bs: List<&2, U32>) -> Pr:
  match f:
    case FdOpen{+i, True{}, +off}:
      match ps:
        case Ps{+w, fds}:
          +ns = Fs.nodes(w)
          Pr{Ps{w_nodes(w, nset(ns, i, wr_node(nget(ns, i), Fs.now(w), off, bs))), fset(fds, fd, FdOpen{i, True{}, Nat.add(off, List.length(&2, U32, bs))})}, ROk{List.length(&2, U32, bs)}}
    case _:
      err(ps, EOther{})

# write(fd, bytes) at the descriptor's offset
def write(+ps: Ps, +fd: Nat, +bs: List<&2, U32>) -> Pr:
  match ps:
    case Ps{+w, +fds}:
      wr_fd(fget(fds, fd), Ps{w, fds}, fd, bs)

def close(ps: Ps, +fd: Nat) -> Pr:
  match ps:
    case Ps{w, +fds}:
      Pr{Ps{w, fset(fds, fd, FdNone{})}, ROk{0n}}

# Metadata
# --------

def meta_of(n: Fs.Node) -> Fs.Meta:
  match n:
    case Fs.NReg{m, d}:
      m
    case Fs.NDir{m, ks}:
      m
    case Fs.NSym{m, t}:
      m
    case Fs.NFifo{m}:
      m
    case Fs.NDev{m, b, x, y}:
      m
    case Fs.NFree{}:
      Fs.Meta{0, U64.zero(), 0, 0, 0}

def with_meta(n: Fs.Node, +m: Fs.Meta) -> Fs.Node:
  match n:
    case Fs.NReg{o, d}:
      Fs.NReg{m, d}
    case Fs.NDir{o, ks}:
      Fs.NDir{m, ks}
    case Fs.NSym{o, t}:
      Fs.NSym{m, t}
    case Fs.NFifo{o}:
      Fs.NFifo{m}
    case Fs.NDev{o, b, x, y}:
      Fs.NDev{m, b, x, y}
    case Fs.NFree{}:
      Fs.NFree{}

def is_sym(n: Fs.Node) -> Bool:
  match n:
    case Fs.NSym{m, t}:
      True{}
    case _:
      False{}

def pick_u32(c: Bool, +a: U32, +b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# the metadata after chown (when chown), chmod (when chmod; mode & 07777),
# utimens: chown takes effect only for euid 0
def meta_set(m: Fs.Meta, +root: Bool, +chown: Bool, +uid: U32, +gid: U32, +chmod: Bool, +mode: U32, +mtime: U64.U64, +nsec: U32) -> Fs.Meta:
  match m:
    case Fs.Meta{+md, o, x, +u, +g}:
      +c = Bool.and(root, chown)
      Fs.Meta{pick_u32(chmod, U32.and(mode, 4095), md), mtime, nsec, pick_u32(c, uid, u), pick_u32(c, gid, g)}

def meta_rs(+root: Bool, +chown: Bool) -> Rs:
  Bool.pick(Rs, Bool.and(chown, Bool.not(root)), RErr{EOther{}}, ROk{0n})

def meta_at(+ps: Ps, +i: Nat, +chown: Bool, +uid: U32, +gid: U32, +chmod: Bool, +mode: U32, +mtime: U64.U64, +nsec: U32) -> Pr:
  +w = ps_w(ps)
  +ns = Fs.nodes(w)
  +n = nget(ns, i)
  +root = is_root(w)
  +cm = Bool.and(chmod, Bool.not(is_sym(n)))
  Pr{ps_set(ps, w_nodes(w, nset(ns, i, with_meta(n, meta_set(meta_of(n), root, chown, uid, gid, cm, mode, mtime, nsec))))), meta_rs(root, chown)}

def fm_fd(f: Fd, +ps: Ps, +chown: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +nsec: U32) -> Pr:
  match f:
    case FdOpen{+i, wr, off}:
      meta_at(ps, i, chown, uid, gid, True{}, mode, mtime, nsec)
    case FdNone{}:
      err(ps, EOther{})

def ps_fds(ps: Ps) -> List<&2, Fd>:
  match ps:
    case Ps{w, fds}:
      fds

# fchown (if chown), fchmod, futimens on a descriptor (a failed chown is
# reported; the mode and time are set all the same)
def fmeta(+ps: Ps, +fd: Nat, +chown: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +nsec: U32) -> Pr:
  fm_fd(fget(ps_fds(ps), fd), ps, chown, uid, gid, mode, mtime, nsec)

def lm_rv(rv: Rv, +ps: Ps, +chown: Bool, +uid: U32, +gid: U32, +chmod: Bool, +mode: U32, +mtime: U64.U64, +nsec: U32) -> Pr:
  match rv:
    case VHit{d, nm, +i}:
      meta_at(ps, i, chown, uid, gid, chmod, mode, mtime, nsec)
    case VMiss{d, nm}:
      err(ps, ENoEnt{})
    case VErr{e}:
      err(ps, e)

# the same by name, never following a symlink (a symlink's mode is left:
# Linux cannot set it)
def lmetaat(+ps: Ps, d: Dir, +name: String, +chown: Bool, +uid: U32, +gid: U32, +chmod: Bool, +mode: U32, +mtime: U64.U64, +nsec: U32) -> Pr:
  lm_rv(at(ps, d, name, False{}), ps, chown, uid, gid, chmod, mode, mtime, nsec)

# Reading calls
# -------------

def knames(ks: List<&2, Fs.Kid>) -> List<&2, String>:
  match ks:
    case Nil{}:
      []
    case Con{Fs.Kid{n, i}, t}:
      n <> knames(t)

# a directory's names in readdir order (none for a non-directory)
def rd_fd(f: Fd, +ps: Ps) -> List<&2, String>:
  match f:
    case FdOpen{i, wr, off}:
      knames(kids_of(nget(Fs.nodes(ps_w(ps)), i)))
    case FdNone{}:
      []

def readdir(+ps: Ps, +fd: Nat) -> List<&2, String>:
  rd_fd(fget(ps_fds(ps), fd), ps)

# fstatat: the type (1 regular, 2 directory, 3 symlink, 4 FIFO, 5 char
# device, 6 block device), metadata, size, inode, link count, device numbers
type St is Data:
  St{t: U32, m: Fs.Meta, size: Nat, ino: Nat, nlink: Nat, maj: U32, min: U32}

type Sr is Data:
  SOk{st: St}
  SErr{e: Er}

def kcount(ks: List<&2, Fs.Kid>, +i: Nat) -> Nat:
  match ks:
    case Nil{}:
      0n
    case Con{Fs.Kid{n, j}, t}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(j, i), 1n, 0n), kcount(t, i))

# the names of i in all directories
def nlink(ns: List<&2, Fs.Node>, +i: Nat) -> Nat:
  match ns:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(kcount(kids_of(h), i), nlink(t, i))

def st_node(n: Fs.Node, +i: Nat, +nl: Nat) -> Sr:
  match n:
    case Fs.NReg{m, +d}:
      SOk{St{1, m, List.length(&2, U32, d), i, nl, 0, 0}}
    case Fs.NDir{m, ks}:
      SOk{St{2, m, 0n, i, nl, 0, 0}}
    case Fs.NSym{m, +t}:
      SOk{St{3, m, String.length(t), i, nl, 0, 0}}
    case Fs.NFifo{m}:
      SOk{St{4, m, 0n, i, nl, 0, 0}}
    case Fs.NDev{m, False{}, x, y}:
      SOk{St{5, m, 0n, i, nl, x, y}}
    case Fs.NDev{m, True{}, x, y}:
      SOk{St{6, m, 0n, i, nl, x, y}}
    case Fs.NFree{}:
      SErr{ENoEnt{}}

def st_rv(rv: Rv, +ns: List<&2, Fs.Node>) -> Sr:
  match rv:
    case VHit{d, nm, +i}:
      st_node(nget(ns, i), i, nlink(ns, i))
    case VMiss{d, nm}:
      SErr{ENoEnt{}}
    case VErr{e}:
      SErr{e}

# fstatat(d, name, follow): the empty name stats d itself
def statat(+ps: Ps, +d: Dir, +name: String, +follow: Bool) -> Sr:
  st_rv(Bool.pick(Rv, String.is_empty(name), at(ps, d, ".", follow), at(ps, d, name, follow)), Fs.nodes(ps_w(ps)))

type Rl is Data:
  LOk{target: String}
  LErr{e: Er}

def rl_node(n: Fs.Node) -> Rl:
  match n:
    case Fs.NSym{m, t}:
      LOk{t}
    case _:
      LErr{EOther{}}

def rl_rv(rv: Rv, +ns: List<&2, Fs.Node>) -> Rl:
  match rv:
    case VHit{d, nm, i}:
      rl_node(nget(ns, i))
    case VMiss{d, nm}:
      LErr{ENoEnt{}}
    case VErr{e}:
      LErr{e}

# readlinkat(d, name)
def readlinkat(+ps: Ps, d: Dir, +name: String) -> Rl:
  rl_rv(at(ps, d, name, False{}), Fs.nodes(ps_w(ps)))

def data_of(n: Fs.Node) -> List<&2, U32>:
  match n:
    case Fs.NReg{m, d}:
      d
    case _:
      []

def pr_fd(f: Fd, +ps: Ps, +off: Nat, +n: Nat) -> List<&2, U32>:
  match f:
    case FdOpen{i, wr, o}:
      List.take(&2, U32, List.drop(&2, U32, data_of(nget(Fs.nodes(ps_w(ps)), i)), off), n)
    case FdNone{}:
      []

# pread(fd, off, n): up to n bytes from off
def pread(+ps: Ps, +fd: Nat, +off: Nat, +n: Nat) -> List<&2, U32>:
  pr_fd(fget(ps_fds(ps), fd), ps, off, n)

# Views
# -----

# byte order (unsigned): a <= b
def sle(a: String, b: String) -> Bool:
  match a, b:
    case SNil{}, y:
      True{}
    case SCon{h, t}, SNil{}:
      False{}
    case SCon{Chr{+x}, t1}, SCon{Chr{+y}, t2}:
      Bool.or(U32.is_lt(x, y), Bool.and(U32.is_eq(x, y), sle(t1, t2)))

def kname(k: Fs.Kid) -> String:
  match k:
    case Fs.Kid{n, i}:
      n

def kins(+k: Fs.Kid, xs: List<&2, Fs.Kid>) -> List<&2, Fs.Kid>:
  match xs:
    case Nil{}:
      [k]
    case Con{+h, +t}:
      Bool.pick(List<&2, Fs.Kid>, sle(kname(k), kname(h)), k <> (h <> t), h <> kins(k, t))

# a directory's names sorted by their bytes (insertion sort)
def ksort(xs: List<&2, Fs.Kid>) -> List<&2, Fs.Kid>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      kins(h, ksort(t))

def subkids(n: Fs.Node) -> List<&2, Fs.Kid>:
  ksort(kids_of(n))

def acct_name(xs: List<&2, Fs.Acct>, +id: U32) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{Fs.Acct{+n, j}, t}:
      Bool.pick(String, U32.is_eq(j, id), n, acct_name(t, id))

def acct_id(xs: List<&2, Fs.Acct>, +n: String) -> Maybe<&2, U32>:
  match xs:
    case Nil{}:
      None{}
    case Con{Fs.Acct{m, +j}, t}:
      Bool.pick(Maybe<&2, U32>, String.eq(m, n), Some{j}, acct_id(t, n))

def m_uid(m: Fs.Meta) -> U32:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      u

def m_gid(m: Fs.Meta) -> U32:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      g

def m_sym(m: Fs.Meta) -> Fs.Meta:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      Fs.Meta{511, t, x, u, g}

# a non-directory's entry kind
def ekind(n: Fs.Node) -> Fs.EKind:
  match n:
    case Fs.NReg{m, d}:
      Fs.EReg{m, d}
    case Fs.NDir{m, ks}:
      Fs.EDir{m}
    case Fs.NSym{m, t}:
      Fs.ESym{m_sym(m), t}
    case Fs.NFifo{m}:
      Fs.EFifo{m}
    case Fs.NDev{m, b, x, y}:
      Fs.EDev{m, b, x, y}
    case Fs.NFree{}:
      Fs.ELink{""}

# a hard link's first path and the links still to come
type Hl is Data:
  Hl{ino: Nat, path: String, left: Nat}

# a walk's entries so far (last first) and the inodes it has seen
type Va is Data:
  Va{xs: List<&2, Fs.Xe>, hl: List<&2, Hl>}

def hfind(hl: List<&2, Hl>, +i: Nat) -> Maybe<&2, String>:
  match hl:
    case Nil{}:
      None{}
    case Con{Hl{j, +p, l}, t}:
      Bool.pick(Maybe<&2, String>, Nat.is_eq(j, i), Some{p}, hfind(t, i))

# one more link of i seen: forgotten once none is left
def hdec(hl: List<&2, Hl>, +i: Nat) -> List<&2, Hl>:
  match hl:
    case Nil{}:
      []
    case Con{Hl{+j, +p, +l}, +t}:
      Bool.pick(List<&2, Hl>, Nat.is_eq(j, i), Bool.pick(List<&2, Hl>, Nat.is_eq(l, 1n), t, Hl{j, p, Nat.sub(l, 1n)} <> t), Hl{j, p, l} <> hdec(t, i))

# Nanoseconds: like bsdtar, tar c keeps an mtime's nanoseconds only in a
# member that gets a pax header anyway (the writer's condition, ustar's
# hdr.bend recs_v `need`: path, link, owner ids or names, device numbers or
# mtime out of the ustar fields; a big size alone adds none); otherwise
# whole seconds. needm is recs_v's `need`, restated over the library's own
# predicates (recs_v keeps it local): the bridge proves them equal.
def needm(+m: Hd.Mh) -> Bool:
  match m:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = Hd.is_dev(kind)
      Hd.path_pax(path) || Hd.link_pax(link) || U32.is_le(262144, gid) || Hd.name_pax(gname) || U32.is_le(262144, uid) || Hd.name_pax(uname) || (dv && U32.is_le(262144, maj)) || (dv && U32.is_le(262144, min)) || Hd.mt_out(mtime)

# whether an entry's header keeps its nanoseconds (a directory's path ends
# in '/' in its header)
def ns_keep(+path: String, +kind: U32, +m: Fs.Meta, +un: String, +gn: String, +link: String, +maj: U32, +min: U32) -> Bool:
  match m:
    case Fs.Meta{md, +t, +x, +u, +g}:
      needm(Hd.Mh{path, kind, md, u, g, U64.zero(), t, x, un, gn, link, maj, min})

def zns(m: Fs.Meta, keep: Bool) -> Fs.Meta:
  match m, keep:
    case m2, True{}:
      m2
    case Fs.Meta{md, t, x, u, g}, False{}:
      Fs.Meta{md, t, 0, u, g}

# an entry's kind as tar c writes it: nanoseconds dropped unless kept
def kx(k: Fs.EKind, +p: String, +un: String, +gn: String) -> Fs.EKind:
  match k:
    case Fs.EReg{+m, d}:
      Fs.EReg{zns(m, ns_keep(p, 48, m, un, gn, "", 0, 0)), d}
    case Fs.EDir{+m}:
      Fs.EDir{zns(m, ns_keep(String.append(p, "/"), 53, m, un, gn, "", 0, 0))}
    case Fs.ESym{+m, +t}:
      Fs.ESym{zns(m, ns_keep(p, 50, m, un, gn, t, 0, 0)), t}
    case Fs.EFifo{+m}:
      Fs.EFifo{zns(m, ns_keep(p, 54, m, un, gn, "", 0, 0))}
    case Fs.EDev{+m, +b, +x, +y}:
      Fs.EDev{zns(m, ns_keep(p, Bool.pick(U32, b, 52, 51), m, un, gn, "", x, y)), b, x, y}
    case Fs.ELink{t}:
      Fs.ELink{t}

def xe(+w: Fs.World, +p: String, +k: Fs.EKind, +m: Fs.Meta) -> Fs.Xe:
  +un = acct_name(Fs.users(w), m_uid(m))
  +gn = acct_name(Fs.groups(w), m_gid(m))
  Fs.Xe{Fs.Ent{p, kx(k, p, un, gn)}, un, gn}

def v_seen(f: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, xs: List<&2, Fs.Xe>, +hl: List<&2, Hl>) -> Va:
  match f:
    case None{}:
      Va{xe(w, p, k, m) <> xs, Bool.pick(List<&2, Hl>, Bool.or(Bool.not(cd), Nat.is_lt(1n, nl)), Hl{i, p, Nat.sub(nl, 1n)} <> hl, hl)}
    case Some{q}:
      Va{xe(w, p, Fs.ELink{q}, m) <> xs, Bool.pick(List<&2, Hl>, cd, hdec(hl, i), hl)}

def v_nd(+cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, acc: Va) -> Va:
  match acc:
    case Va{xs, +hl}:
      v_seen(hfind(hl, i), cd, w, k, m, i, p, nlink(Fs.nodes(w), i), xs, hl)

# a node's entry (cd: hard links counted down and forgotten, as tar c's
# link resolver does; else a non-directory seen again is always a link)
def vemit(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: Va) -> Va:
  match n, acc:
    case Fs.NDir{+m, ks}, Va{xs, hl}:
      Va{xe(w, p, Fs.EDir{m}, m) <> xs, hl}
    case Fs.NFree{}, a:
      a
    case +o, a:
      v_nd(cd, w, ekind(o), meta_of(o), i, p, a)

# the walk below a directory: each name (in byte order) in preorder;
# fuel bounds the depth
def vw(+fuel: Nat, kids: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, acc: Va) -> Va:
  match fuel, kids:
    case f, Nil{}:
      acc
    case 0n, Con{k, r}:
      acc
    case 1n+f, Con{Fs.Kid{+name, +i}, +rest}:
      +p = String.append(pre, name)
      +n = nget(Fs.nodes(w), i)
      vw(1n+f, rest, cd, w, pre, vw(f, subkids(n), cd, w, String.append(p, "/"), vemit(cd, n, i, p, w, acc)))

def drop_sl(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{Chr{+x}, +t}:
      Bool.pick(String, U32.is_eq(x, 47), drop_sl(t), SCon{Chr{x}, t})

# a root's name in the archive: no leading or trailing '/' ("." if none left)
def root_path(+b: String) -> String:
  +r = drop_sl(srev(drop_sl(b), ""))
  Bool.pick(String, String.is_empty(r), ".", srev(r, ""))

def vroot(rv: Rv, +cd: Bool, +w: Fs.World, +p: String, acc: Va) -> Va:
  match rv:
    case VHit{d, nm, +i}:
      +n = nget(Fs.nodes(w), i)
      vw(nlen(Fs.nodes(w)), subkids(n), cd, w, String.append(p, "/"), vemit(cd, n, i, p, w, acc))
    case VMiss{d, nm}:
      acc
    case VErr{e}:
      acc

# the roots in order (each looked up from the current directory, a
# symlink in its last component not followed; a missing one skipped)
def vroots(roots: List<&2, String>, +cd: Bool, +w: Fs.World, acc: Va) -> Va:
  match roots:
    case Nil{}:
      acc
    case Con{+b, t}:
      vroots(t, cd, w, vroot(res(w, Fs.cwd(w), b, False{}), cd, w, root_path(b), acc))

def va_xs(v: Va) -> List<&2, Fs.Xe>:
  match v:
    case Va{xs, hl}:
      xs

def xe_ent(x: Fs.Xe) -> Fs.Ent:
  match x:
    case Fs.Xe{e, u, g}:
      e

def ents(xs: List<&2, Fs.Xe>, acc: List<&2, Fs.Ent>) -> List<&2, Fs.Ent>:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      ents(t, xe_ent(h) <> acc)

# what tar c archives of the roots: preorder, each directory's names in
# byte order, a non-directory with more links met again as a link to its
# first path (until all its links are seen), owners' names
def entries(+w: Fs.World, roots: List<&2, String>) -> List<&2, Fs.Xe>:
  List.reverse(&2, Fs.Xe, va_xs(vroots(roots, True{}, w, Va{[], []})))

# the trees below the roots: entries without names, an inode seen again
# always a link to its first path
def view(+w: Fs.World, roots: List<&2, String>) -> List<&2, Fs.Ent>:
  ents(va_xs(vroots(roots, False{}, w, Va{[], []})), [])

# Well-formed worlds
# ------------------

# a name's bytes: none NUL, all below 256
def str_ok(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, t}:
      Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), str_ok(t))

# a name's bytes: none NUL or '/', all below 256
def cbytes(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, t}:
      Bool.and(Bool.and(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), Bool.not(U32.is_eq(x, 47))), cbytes(t))

# a directory's name: not empty, bytes but '/', not '.' or '..'
def cname_ok(+s: String) -> Bool:
  Bool.and(Bool.and(Bool.not(String.is_empty(s)), cbytes(s)), Bool.not(Bool.or(is_dot(s), is_dotdot(s))))

def data_ok(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(U32.is_lt(x, 256), data_ok(t))

# a mode of permission bits only (md & 07777 == md), nanoseconds below 10^9
def meta_ok(m: Fs.Meta) -> Bool:
  match m:
    case Fs.Meta{+md, t, x, u, g}:
      Bool.and(U32.is_eq(U32.and(md, 4095), md), U32.is_lt(x, 1000000000))

def kfresh(ks: List<&2, Fs.Kid>, +n: String) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{Fs.Kid{m, i}, t}:
      Bool.and(Bool.not(String.eq(m, n)), kfresh(t, n))

def is_free(n: Fs.Node) -> Bool:
  match n:
    case Fs.NFree{}:
      True{}
    case _:
      False{}

# names good and distinct, each naming a node
def kids_ok(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{Fs.Kid{+n, i}, +t}:
      Bool.and(Bool.and(cname_ok(n), Bool.not(is_free(nget(ns, i)))), Bool.and(kfresh(t, n), kids_ok(t, ns)))

def node_ok(n: Fs.Node, +ns: List<&2, Fs.Node>) -> Bool:
  match n:
    case Fs.NReg{m, d}:
      Bool.and(meta_ok(m), data_ok(d))
    case Fs.NDir{m, ks}:
      Bool.and(meta_ok(m), kids_ok(ks, ns))
    case Fs.NSym{m, +t}:
      Bool.and(meta_ok(m), Bool.and(Bool.not(String.is_empty(t)), str_ok(t)))
    case Fs.NFifo{m}:
      meta_ok(m)
    case Fs.NDev{m, b, x, y}:
      meta_ok(m)
    case Fs.NFree{}:
      True{}

# every node good; a directory named at most once (the root never)
def nodes_ok(xs: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +k: Nat, +rt: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      +lim = Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)
      Bool.and(Bool.and(node_ok(h, ns), Bool.or(Bool.not(is_dir(h)), Nat.is_lt(nlink(ns, k), lim))), nodes_ok(t, ns, 1n+k, rt))

# the walk below kids ends within fuel levels
def vfull(+fuel: Nat, kids: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>) -> Bool:
  match fuel, kids:
    case f, Nil{}:
      True{}
    case 0n, Con{k, r}:
      False{}
    case 1n+f, Con{Fs.Kid{n, i}, rest}:
      Bool.and(vfull(f, subkids(nget(ns, i)), ns), vfull(1n+f, rest, ns))

# a well-formed filesystem: the root and current directory are
# directories, every node is good, directories form a tree (each named at
# most once, the walks below the root and the current directory end)
def fs_ok(+w: Fs.World) -> Bool:
  +ns = Fs.nodes(w)
  +nr = nget(ns, Fs.root(w))
  +nc = nget(ns, Fs.cwd(w))
  Bool.and(Bool.and(is_dir(nr), is_dir(nc)), Bool.and(nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(vfull(nlen(ns), subkids(nr), ns), vfull(nlen(ns), subkids(nc), ns))))

def accts_ok(xs: List<&2, Fs.Acct>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Fs.Acct{+n, i}, +t}:
      Bool.and(Bool.and(Bool.not(String.is_empty(n)), str_ok(n)), Bool.and(Maybe.is_none(&2, U32, acct_id(t, n)), accts_ok(t)))

# user and group names: not empty, byte strings, each named once (so a
# name looked up gives back the id it was found for)
def ids_ok(+w: Fs.World) -> Bool:
  Bool.and(accts_ok(Fs.users(w)), accts_ok(Fs.groups(w)))

def sfresh(xs: List<&2, String>, +n: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(Bool.not(String.eq(x, n)), sfresh(t, n))

def roots_ok(rs: List<&2, String>, +ks: List<&2, Fs.Kid>) -> Bool:
  match rs:
    case Nil{}:
      True{}
    case Con{+r, +t}:
      Bool.and(Bool.and(cname_ok(r), Maybe.is_some(&2, Nat, kfind(ks, r))), Bool.and(sfresh(t, r), roots_ok(t, ks)))

# the round trip's worlds: well formed, good names, and the roots
# distinct single names in the current directory
def rt_ok(+w: Fs.World, roots: List<&2, String>) -> Bool:
  Bool.and(Bool.and(fs_ok(w), ids_ok(w)), roots_ok(roots, kids_of(nget(Fs.nodes(w), Fs.cwd(w)))))

# the world with the roots removed from the current directory
def clear_go(roots: List<&2, String>, +w: Fs.World) -> Fs.World:
  match roots:
    case Nil{}:
      w
    case Con{r, t}:
      clear_go(t, rmkid(w, Fs.cwd(w), r))

def clear(+w: Fs.World, roots: List<&2, String>) -> Fs.World:
  clear_go(roots, w)

def m_own(m: Fs.Meta, +u: U32, +g: U32) -> Fs.Meta:
  match m:
    case Fs.Meta{md, t, x, o, h}:
      Fs.Meta{md, t, x, u, g}

def k_own(k: Fs.EKind, +u: U32, +g: U32) -> Fs.EKind:
  match k:
    case Fs.EReg{m, d}:
      Fs.EReg{m_own(m, u, g), d}
    case Fs.EDir{m}:
      Fs.EDir{m_own(m, u, g)}
    case Fs.ESym{m, t}:
      Fs.ESym{m_own(m, u, g), t}
    case Fs.EFifo{m}:
      Fs.EFifo{m_own(m, u, g)}
    case Fs.EDev{m, b, x, y}:
      Fs.EDev{m_own(m, u, g), b, x, y}
    case Fs.ELink{t}:
      Fs.ELink{t}

def smem(xs: List<&2, String>, +n: String) -> Bool:
  Bool.not(sfresh(xs, n))

# an unprivileged extraction keeps an entry: not a device, not a link to one
def k_keep(k: Fs.EKind, +dropped: List<&2, String>) -> Bool:
  match k:
    case Fs.EDev{m, b, x, y}:
      False{}
    case Fs.ELink{t}:
      Bool.not(smem(dropped, t))
    case _:
      True{}

def k_drop(k: Fs.EKind, +p: String, dropped: List<&2, String>) -> List<&2, String>:
  match k:
    case Fs.EDev{m, b, x, y}:
      p <> dropped
    case _:
      dropped

def eapp(xs: List<&2, Fs.Ent>, ys: List<&2, Fs.Ent>) -> List<&2, Fs.Ent>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> eapp(t, ys)

def unpriv_ents(es: List<&2, Fs.Ent>, +u: U32, +g: U32, +dropped: List<&2, String>) -> List<&2, Fs.Ent>:
  match es:
    case Nil{}:
      []
    case Con{Fs.Ent{+p, +k}, t}:
      eapp(Bool.pick(List<&2, Fs.Ent>, k_keep(k, dropped), [Fs.Ent{p, k_own(k, u, g)}], []), unpriv_ents(t, u, g, k_drop(k, p, dropped)))

# kx applied to each entry with the given owner names
def ekx(es: List<&2, Fs.Ent>, +un: String, +gn: String) -> List<&2, Fs.Ent>:
  match es:
    case Nil{}:
      []
    case Con{Fs.Ent{+p, k}, t}:
      Fs.Ent{p, kx(k, p, un, gn)} <> ekx(t, un, gn)

# what tar x gives back of the roots' trees: the view itself as root;
# else owned by the runner, without devices or links to them, with the
# nanosecond rule re-applied for the runner's names (what its view shows)
def expect(+w: Fs.World, roots: List<&2, String>) -> List<&2, Fs.Ent>:
  +v = view(w, roots)
  Bool.pick(List<&2, Fs.Ent>, is_root(w), v, ekx(unpriv_ents(v, Fs.euid(w), Fs.egid(w), []), acct_name(Fs.users(w), Fs.euid(w)), acct_name(Fs.groups(w), Fs.egid(w))))

def is_prefix(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs, ys:
    case Nil{}, y:
      True{}
    case Con{a, t}, Nil{}:
      False{}
    case Con{+a, t}, Con{+b, u}:
      Bool.and(U32.is_eq(a, b), is_prefix(t, u))

# tar's archive name for the command line: "-", or a new single name in the
# current directory that is not a root
def arch_ok(+w: Fs.World, +roots: List<&2, String>, +f: String) -> Bool:
  Bool.or(String.eq(f, "-"), Bool.and(Bool.and(cname_ok(f), Maybe.is_none(&2, Nat, kfind(kids_of(nget(Fs.nodes(w), Fs.cwd(w))), f))), sfresh(roots, f)))

# Extraction, in the model
# ------------------------
# fs_apply is tar x's algorithm over a list of entries, as calls on the
# model. Per entry: its name cleaned (components; '.' and empty ones
# dropped; a '..' or a NUL byte in one, or nothing left: skipped); its directory reached from
# the current one, a component at a time, by openat(O_RDONLY|O_DIRECTORY|
# O_NOFOLLOW), a missing one made (mkdirat 0777, the umask cleared), a
# symlink or non-directory there: skipped; then the last component:
# a directory is made 0700 (an existing directory kept, anything else
# unlinked first) and its metadata deferred; anything else is unlinked
# first (rmdir for a directory), then: a regular file opened O_WRONLY|
# O_CREAT|O_EXCL|O_NOFOLLOW 0600, its data written, then fchown (as root),
# fchmod, futimens, close; a symlink made, then its owner and time set
# by name (no follow); a FIFO made 0600, then its metadata by name; a
# device the same, as root only; a hard link: its target's name cleaned
# (skipped if unsafe or the entry's own name), its directory reached
# without making anything, linkat. At the end, the deferred directories,
# last first: reached again, opened O_DIRECTORY|O_NOFOLLOW, fchown (as
# root), fchmod, futimens. Owners as root: the id of the entry's user
# (group) name when the world has one, else the entry's number.

def fl_dir() -> Fl:
  Fl{True{}, False{}, False{}, False{}, True{}, True{}}

def fl_new() -> Fl:
  Fl{False{}, True{}, True{}, True{}, True{}, False{}}

def no_dots(cs: List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      []
    case Con{+c, t}:
      sapp(Bool.pick(List<&2, String>, is_dot(c), [], [c]), no_dots(t))

# a safe component: not empty, no '/' or NUL (C ends a name at NUL), not
# '.' or '..'
def nslnul(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, t}:
      Bool.and(Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))), nslnul(t))

def safe_c(+s: String) -> Bool:
  Bool.and(Bool.and(Bool.not(String.is_empty(s)), nslnul(s)), Bool.not(Bool.or(is_dot(s), is_dotdot(s))))

def all_safe(cs: List<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, t}:
      Bool.and(safe_c(c), all_safe(t))

# components fit for a name: some, each safe
def cs_ok(+cs: List<&2, String>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, String, cs)), all_safe(cs))

def clean_go(ok: Bool, +cs: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match ok:
    case True{}:
      Some{cs}
    case False{}:
      None{}

# a member's name as components ('.' and empty ones dropped), none if
# nothing is left or a component is unsafe ('..', a NUL byte)
def clean(+path: String) -> Maybe<&2, List<&2, String>>:
  +cs = no_dots(comps(path))
  clean_go(cs_ok(cs), cs)

def sinit(cs: List<&2, String>) -> List<&2, String>:
  match cs:
    case Nil{}:
      []
    case Con{h, Nil{}}:
      []
    case Con{h, Con{a, b}}:
      h <> sinit(Con{a, b})

def slast(cs: List<&2, String>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{h, Nil{}}:
      h
    case Con{h, Con{a, b}}:
      slast(Con{a, b})

def seq(xs: List<&2, String>, ys: List<&2, String>) -> Bool:
  match xs, ys:
    case Nil{}, Nil{}:
      True{}
    case Con{a, t}, Con{b, u}:
      Bool.and(String.eq(a, b), seq(t, u))
    case _, _:
      False{}

def pr_ps(p: Pr) -> Ps:
  match p:
    case Pr{ps, r}:
      ps

def close_dir(+ps: Ps, d: Dir) -> Ps:
  match d:
    case DCwd{}:
      ps
    case DFd{+fd}:
      pr_ps(close(ps, fd))

# reaching a directory
type Ch is Data:
  ChOk{ps: Ps, d: Dir}
  ChBad{ps: Ps}

def ch_re(p: Pr, +d: Dir) -> Ch:
  match p:
    case Pr{+ps, ROk{fd}}:
      ChOk{close_dir(ps, d), DFd{fd}}
    case Pr{+ps, RErr{e}}:
      ChBad{close_dir(ps, d)}

def ch_mk(p: Pr, +d: Dir, +c: String) -> Ch:
  match p:
    case Pr{+ps, ROk{v}}:
      ch_re(openat(ps, d, c, fl_dir(), 0), d)
    case Pr{+ps, RErr{e}}:
      ChBad{close_dir(ps, d)}

def ch_open(p: Pr, +mk: Bool, +d: Dir, +c: String) -> Ch:
  match p, mk:
    case Pr{+ps, ROk{fd}}, m:
      ChOk{close_dir(ps, d), DFd{fd}}
    case Pr{+ps, RErr{ENoEnt{}}}, True{}:
      ch_mk(mkdirat(ps, d, c, 511), d, c)
    case Pr{+ps, RErr{e}}, m:
      ChBad{close_dir(ps, d)}

# the components cs from the directory reached so far (mk: make missing ones)
def chain(cs: List<&2, String>, ch: Ch, +mk: Bool) -> Ch:
  match cs, ch:
    case Nil{}, x:
      x
    case Con{+c, t}, ChOk{+ps, +d}:
      chain(t, ch_open(openat(ps, d, c, fl_dir(), 0), mk, d, c), mk)
    case Con{c, t}, ChBad{ps}:
      ChBad{ps}

# a deferred directory: its components and metadata, owner names
type Df is Data:
  Df{cs: List<&2, String>, m: Fs.Meta, un: String, gn: String}

# the extraction's state: calls so far, directories deferred (last first)
type Xs is Data:
  Xs{ps: Ps, dfs: List<&2, Df>}

def own_id(m: Maybe<&2, U32>, +n: U32) -> U32:
  match m:
    case None{}:
      n
    case Some{v}:
      v

def x_uid(+w: Fs.World, +un: String, +m: Fs.Meta) -> U32:
  own_id(acct_id(Fs.users(w), un), m_uid(m))

def x_gid(+w: Fs.World, +gn: String, +m: Fs.Meta) -> U32:
  own_id(acct_id(Fs.groups(w), gn), m_gid(m))

def m_mode(m: Fs.Meta) -> U32:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      md

def m_mtime(m: Fs.Meta) -> U64.U64:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      t

def m_ns(m: Fs.Meta) -> U32:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      x

# fchown (as root), fchmod, futimens on fd, then close
def fmeta_x(+ps: Ps, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String) -> Ps:
  +w = ps_w(ps)
  pr_ps(close(pr_ps(fmeta(ps, fd, is_root(w), x_uid(w, un, m), x_gid(w, gn, m), m_mode(m), m_mtime(m), m_ns(m))), fd))

# the same by name, not following (chmod: set the mode too)
def lmeta_x(p: Pr, +d: Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Ps:
  match p:
    case Pr{+ps, ROk{v}}:
      +w = ps_w(ps)
      pr_ps(lmetaat(ps, d, c, is_root(w), x_uid(w, un, m), x_gid(w, gn, m), chmod, m_mode(m), m_mtime(m), m_ns(m)))
    case Pr{ps, RErr{e}}:
      ps

def x_reg_fd(p: Pr, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String) -> Ps:
  match p:
    case Pr{+ps, ROk{+fd}}:
      fmeta_x(pr_ps(write(ps, fd, data)), fd, m, un, gn)
    case Pr{ps, RErr{e}}:
      ps

# an existing name removed first (a directory with rmdir)
def rm_first(p: Pr, +d: Dir, +c: String) -> Ps:
  match p:
    case Pr{+ps, RErr{EIsDir{}}}:
      pr_ps(unlinkat(ps, d, c, True{}))
    case Pr{ps, r}:
      ps

def unlink_first(+ps: Ps, +d: Dir, +c: String) -> Ps:
  rm_first(unlinkat(ps, d, c, False{}), d, c)

def x_link_ch(ch: Ch, +tc: String, +d: Dir, +c: String) -> Ps:
  match ch:
    case ChOk{+ps, +td}:
      close_dir(pr_ps(linkat(ps, td, tc, d, c)), td)
    case ChBad{ps}:
      ps

def x_link_t(t: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +ps: Ps, +d: Dir, +c: String) -> Ps:
  match t:
    case None{}:
      ps
    case Some{+tcs}:
      Bool.pick(Ps, seq(tcs, cs), ps, x_link_ch(chain(sinit(tcs), ChOk{unlink_first(ps, d, c), DCwd{}}, False{}), slast(tcs), d, c))

def x_dev(root: Bool, +ps: Ps, +d: Dir, +c: String, +k: Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String) -> Ps:
  match root:
    case True{}:
      lmeta_x(mknodat(unlink_first(ps, d, c), d, c, k, 384, maj, min), d, c, True{}, m, un, gn)
    case False{}:
      ps

def blk_nk(b: Bool) -> Nk:
  match b:
    case True{}:
      NkBlk{}
    case False{}:
      NkChr{}

# a non-directory's last component, in directory d
def x_file(k: Fs.EKind, +cs: List<&2, String>, +ps: Ps, +d: Dir, +c: String, +un: String, +gn: String) -> Ps:
  match k:
    case Fs.EReg{+m, +data}:
      x_reg_fd(openat(unlink_first(ps, d, c), d, c, fl_new(), 384), data, m, un, gn)
    case Fs.ESym{+m, +t}:
      lmeta_x(symlinkat(unlink_first(ps, d, c), t, d, c), d, c, False{}, m, un, gn)
    case Fs.EFifo{+m}:
      lmeta_x(mknodat(unlink_first(ps, d, c), d, c, NkFifo{}, 384, 0, 0), d, c, True{}, m, un, gn)
    case Fs.EDev{+m, b, +x, +y}:
      x_dev(is_root(ps_w(ps)), ps, d, c, blk_nk(b), m, x, y, un, gn)
    case Fs.ELink{+to}:
      x_link_t(clean(to), cs, ps, d, c)
    case Fs.EDir{m}:
      ps

def x_defer(+ps: Ps, +df: Df, +dfs: List<&2, Df>) -> Xs:
  Xs{ps, df <> dfs}

def x_dir_mk2(p: Pr, +df: Df, +dfs: List<&2, Df>) -> Xs:
  match p:
    case Pr{+ps, ROk{v}}:
      x_defer(ps, df, dfs)
    case Pr{ps, RErr{e}}:
      Xs{ps, dfs}

def x_dir_ex(p: Pr, +d: Dir, +c: String, +df: Df, +dfs: List<&2, Df>) -> Xs:
  match p:
    case Pr{+ps, ROk{+fd}}:
      x_defer(pr_ps(close(ps, fd)), df, dfs)
    case Pr{+ps, RErr{e}}:
      x_dir_mk2(mkdirat(unlink_first(ps, d, c), d, c, 448), df, dfs)

def x_dir_mk(p: Pr, +d: Dir, +c: String, +df: Df, +dfs: List<&2, Df>) -> Xs:
  match p:
    case Pr{+ps, ROk{v}}:
      x_defer(ps, df, dfs)
    case Pr{+ps, RErr{EExist{}}}:
      x_dir_ex(openat(ps, d, c, fl_dir(), 0), d, c, df, dfs)
    case Pr{ps, RErr{e}}:
      Xs{ps, dfs}

def x_last(k: Fs.EKind, +cs: List<&2, String>, +ps: Ps, +d: Dir, +un: String, +gn: String, +dfs: List<&2, Df>) -> Xs:
  match k:
    case Fs.EDir{+m}:
      +c = slast(cs)
      x_dir_mk(mkdirat(ps, d, c, 448), d, c, Df{cs, m, un, gn}, dfs)
    case +o:
      Xs{x_file(o, cs, ps, d, slast(cs), un, gn), dfs}

def x_close(x: Xs, +d: Dir) -> Xs:
  match x:
    case Xs{ps, dfs}:
      Xs{close_dir(ps, d), dfs}

def x_ch(ch: Ch, +k: Fs.EKind, +cs: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, Df>) -> Xs:
  match ch:
    case ChOk{+ps, +d}:
      x_close(x_last(k, cs, ps, d, un, gn, dfs), d)
    case ChBad{ps}:
      Xs{ps, dfs}

def x_clean(m: Maybe<&2, List<&2, String>>, +k: Fs.EKind, +un: String, +gn: String, +ps: Ps, +dfs: List<&2, Df>) -> Xs:
  match m:
    case None{}:
      Xs{ps, dfs}
    case Some{+cs}:
      x_ch(chain(sinit(cs), ChOk{ps, DCwd{}}, True{}), k, cs, un, gn, dfs)

# one entry
def x_ent(x: Fs.Xe, st: Xs) -> Xs:
  match x, st:
    case Fs.Xe{Fs.Ent{+p, +k}, +un, +gn}, Xs{+ps, +dfs}:
      x_clean(clean(p), k, un, gn, ps, dfs)

def x_all(xs: List<&2, Fs.Xe>, st: Xs) -> Xs:
  match xs:
    case Nil{}:
      st
    case Con{x, t}:
      x_all(t, x_ent(x, st))

def fin_open(p: Pr, +m: Fs.Meta, +un: String, +gn: String) -> Ps:
  match p:
    case Pr{+ps, ROk{+fd}}:
      fmeta_x(ps, fd, m, un, gn)
    case Pr{ps, RErr{e}}:
      ps

def fin_ch(ch: Ch, +c: String, +m: Fs.Meta, +un: String, +gn: String) -> Ps:
  match ch:
    case ChOk{+ps, +d}:
      close_dir(fin_open(openat(ps, d, c, fl_dir(), 0), m, un, gn), d)
    case ChBad{ps}:
      ps

# the deferred directories' metadata, last first
def x_fin(dfs: List<&2, Df>, +ps: Ps) -> Ps:
  match dfs:
    case Nil{}:
      ps
    case Con{Df{+cs, +m, +un, +gn}, t}:
      x_fin(t, fin_ch(chain(sinit(cs), ChOk{ps, DCwd{}}, False{}), slast(cs), m, un, gn))

def xs_fin(x: Xs) -> Ps:
  match x:
    case Xs{ps, dfs}:
      x_fin(dfs, ps)

# tar x of the entries xs in world w (no descriptor open at the start)
def fs_apply(xs: List<&2, Fs.Xe>, +w: Fs.World) -> Fs.World:
  ps_w(xs_fin(x_all(xs, Xs{Ps{w, []}, []})))
