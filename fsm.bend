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
