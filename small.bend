# Machine-word bounds for the create laws (LAWS.bend's tar_entries,
# tar_real, tar_dies, tar_check), and walks_end (every directory's walk
# ends, for tar_dies and tar_check). The real tool carries the model's
# Nats in machine words:
# inode numbers as U64 (tar c's hard-link lookup by (dev, ino)), link
# counts as U32 (tar c's countdown of a non-directory's names), a regular
# file's size as U64, descriptors as U32 (the model numbers them in
# opening order and never reuses one; 4294967295 reads back as the current
# directory), and a directory's names are sorted by a merge sort of depth
# 40 (at most 2^40 names). small(w, roots) bounds what tar c meets;
# xsmall(w, roots) adds a bound on the descriptors tar x opens.
#
# The bounds are parameters (B32 = 2^32, B40 = 2^40, B64 = 2^64, given
# once as U64.up(k, 1n)), so no big Nat is ever closed in a statement.
import Base
import ./fs.bend as Fs
import ./fsm.bend as M
import ../bend2-libs/u64/u64.bend as U64

# every non-directory node's number of names is below B32
def nl_ok(xs: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +k: Nat, +B32: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      Bool.and(Bool.or(M.is_dir(h), Nat.is_lt(M.nlink(ns, k), B32)), nl_ok(t, ns, 1n+k, B32))

# a regular file's data is shorter than B64 bytes
def sz_node(n: Fs.Node, +B64: Nat) -> Bool:
  match n:
    case Fs.NReg{m, d}:
      Nat.is_lt(List.length(&2, U32, d), B64)
    case o:
      True{}

# every regular file's data is shorter than B64 bytes
def sz_ok(xs: List<&2, Fs.Node>, +B64: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(sz_node(h, B64), sz_ok(t, B64))

# a directory has at most B40 names (any other node: True)
def kb_node(n: Fs.Node, +B40: Nat) -> Bool:
  match n:
    case Fs.NDir{m, ks}:
      Nat.is_le(List.length(&2, Fs.Kid, ks), B40)
    case o:
      True{}

# kb_node at every node tar c's walk reaches below kids (as M.vw)
def kb_w(+fuel: Nat, kids: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +B40: Nat) -> Bool:
  match fuel, kids:
    case f, Nil{}:
      True{}
    case 0n, Con{k, r}:
      True{}
    case 1n+f, Con{Fs.Kid{name, +i}, +rest}:
      +n = M.nget(ns, i)
      Bool.and(Bool.and(kb_node(n, B40), kb_w(f, M.subkids(n), ns, B40)), kb_w(1n+f, rest, ns, B40))

def kb_root(rv: M.Rv, +ns: List<&2, Fs.Node>, +B40: Nat) -> Bool:
  match rv:
    case M.VHit{d, nm, +i}:
      +n = M.nget(ns, i)
      Bool.and(kb_node(n, B40), kb_w(M.nlen(ns), M.subkids(n), ns, B40))
    case M.VMiss{d, nm}:
      True{}
    case M.VErr{e}:
      True{}

# kb_node at every node reached from the roots (as M.vroots)
def kb_roots(roots: List<&2, String>, +w: Fs.World, +B40: Nat) -> Bool:
  match roots:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(kb_root(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w), B40), kb_roots(t, w, B40))

def small_b(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat) -> Bool:
  +ns = Fs.nodes(w)
  +a = Bool.and(Nat.is_le(M.nlen(ns), B64), nl_ok(ns, ns, 0n, B32))
  +b = Bool.and(sz_ok(ns, B64), kb_roots(roots, w, B40))
  Bool.and(Bool.and(a, b), Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots)), B32))

# tar c's (and tar t's) bounds: at most 2^64 inodes, every non-directory
# below 2^32 names, every regular file below 2^64 bytes, every directory
# reached from the roots at most 2^40 names, at most 2^32 - 1 entries
# (tar c opens one descriptor per entry at most)
def small(+w: Fs.World, +roots: List<&2, String>) -> Bool:
  small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n))

# The descriptors tar x opens for an archive of the entries xs (an upper
# bound from core.bend's open sites; each open makes a new descriptor):
# the probe of "." at the start; per entry its path's components (the
# parents it opens, at most), one for a regular file's create, a hard
# link's target components (the target's parents); per directory entry its
# components and one more again (the end pass opens its parents and the
# directory itself to set its metadata).
def x_lk(k: Fs.EKind) -> Nat:
  match k:
    case Fs.ELink{to}:
      List.length(&2, String, M.comps(to))
    case o:
      0n

def x_dir(k: Fs.EKind, +n: Nat) -> Nat:
  match k:
    case Fs.EDir{m}:
      1n+n
    case o:
      0n

def x_one(x: Fs.Xe) -> Nat:
  match x:
    case Fs.Xe{Fs.Ent{p, +k}, un, gn}:
      +n = List.length(&2, String, M.comps(p))
      Nat.add(Nat.add(1n+n, x_lk(k)), x_dir(k, n))

def xfd_go(xs: List<&2, Fs.Xe>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      Nat.add(x_one(h), xfd_go(t))

def xfd(xs: List<&2, Fs.Xe>) -> Nat:
  1n+xfd_go(xs)

def xsmall_b(+w: Fs.World, +roots: List<&2, String>, +B32: Nat, +B40: Nat, +B64: Nat) -> Bool:
  Bool.and(small_b(w, roots, B32, B40, B64), Nat.is_lt(xfd(M.entries(w, roots)), B32))

# tar c then tar x: small, and tar x opens at most 2^32 - 1 descriptors
def xsmall(+w: Fs.World, +roots: List<&2, String>) -> Bool:
  xsmall_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n))

# every node's walk ends: M.vfull at fuel nlen(nodes) below every
# directory (a non-directory has no kids, so it holds there by itself).
# fs_ok checks this below the root and the current directory only; a root
# like ".." can reach a directory below neither, and a directory that names
# itself (or an ancestor) there makes tar c's walk go on past the model's
# fuel (proof/crd.bend). With walks_end the directories form a forest.
def we_go(xs: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +L: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(M.vfull(L, M.subkids(h), ns), we_go(t, ns, L))

def walks_end(+w: Fs.World) -> Bool:
  +ns = Fs.nodes(w)
  we_go(ns, ns, M.nlen(ns))
