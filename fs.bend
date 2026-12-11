# A filesystem as tar sees it: inodes (a list indexed by a Nat), each a
# regular file, a directory (its names, in readdir order), a symlink, a
# FIFO or a device; the root and current directories; user and group
# names; who runs (euid, egid, umask); the clock (now). fsm.bend gives
# the *at() calls' meaning over it and tar's views of it (view, entries,
# expect, clear, fs_ok, rt_ok).
import Base
import ../bend2-libs/u64/u64.bend as U64

# mode: the 12 permission bits (setuid, setgid, sticky, rwx x3); mtime:
# seconds, a 64-bit two's complement count from the epoch, and ns
# nanoseconds (below 10^9)
type Meta is Data:
  Meta{mode: U32, mtime: U64.U64, ns: U32, uid: U32, gid: U32}

# a directory's name for an inode
type Kid is Data:
  Kid{name: String, ino: Nat}

type Node is Data:
  NReg{m: Meta, data: List<&2, U32>}
  NDir{m: Meta, kids: List<&2, Kid>}
  NSym{m: Meta, target: String}
  NFifo{m: Meta}
  NDev{m: Meta, blk: Bool, major: U32, minor: U32}
  NFree{}

# a user's or group's name and id
type Acct is Data:
  Acct{name: String, id: U32}

type World is Data:
  World{nodes: List<&2, Node>, root: Nat, cwd: Nat, users: List<&2, Acct>, groups: List<&2, Acct>, euid: U32, egid: U32, umask: U32, now: U64.U64}

# what an archive entry (or a view of a tree) says of one name: a
# symlink's mode is shown as 0777; ELink names an earlier entry's path
# (a hard link)
type EKind is Data:
  EReg{m: Meta, data: List<&2, U32>}
  EDir{m: Meta}
  ESym{m: Meta, target: String}
  EFifo{m: Meta}
  EDev{m: Meta, blk: Bool, major: U32, minor: U32}
  ELink{to: String}

type Ent is Data:
  Ent{path: String, k: EKind}

# an entry with its owner's names (as tar t -v lists it)
type Xe is Data:
  Xe{e: Ent, uname: String, gname: String}

# a change to the filesystem: the name changed in directory dir, whether
# dir is inside the extraction's directory, whether a symlink was followed
# to reach it
type Mut is Data:
  Mut{dir: Nat, name: String, inside: Bool, followed: Bool}

def nodes(w: World) -> List<&2, Node>:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      ns

def root(w: World) -> Nat:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      r

def cwd(w: World) -> Nat:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      c

def users(w: World) -> List<&2, Acct>:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      us

def groups(w: World) -> List<&2, Acct>:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      gs

def euid(w: World) -> U32:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      u

def egid(w: World) -> U32:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      g

def umask(w: World) -> U32:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      k

def now(w: World) -> U64.U64:
  match w:
    case World{ns, r, c, us, gs, u, g, k, t}:
      t
