# The world tar's laws (LAWS.bend) are about: fs.bend's World as fsm.bend
# sees it (its views, the well-formed worlds, the trees tar c archives),
# fst.bend's checks on the extraction's requests, tar c's limits
# (create_ok), and the command lines.
import Base
import ./core.bend as Tar
import ../bend2-libs/ustar/hdr.bend as Hd
import ./fs.bend as Fs
import ./fsm.bend as M
import ./fst.bend as Ft
import ../bend2-libs/gzip-frame/SPEC.bend as G
import ../bend2-libs/u64/u64.bend as U64

# The model's views and checks (fsm.bend, fst.bend)
# --------------------------------------------------

def fs_ok(+w: Fs.World) -> Bool:
  M.fs_ok(w)

def rt_ok(+w: Fs.World, roots: List<&2, String>) -> Bool:
  M.rt_ok(w, roots)

def view(+w: Fs.World, roots: List<&2, String>) -> List<&2, Fs.Ent>:
  M.view(w, roots)

def entries(+w: Fs.World, roots: List<&2, String>) -> List<&2, Fs.Xe>:
  M.entries(w, roots)

def expect(+w: Fs.World, roots: List<&2, String>) -> List<&2, Fs.Ent>:
  M.expect(w, roots)

def clear(+w: Fs.World, roots: List<&2, String>) -> Fs.World:
  M.clear(w, roots)

def is_prefix(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  M.is_prefix(xs, ys)

def trace_ok(tr: List<&2, Ft.Ev>) -> Bool:
  Ft.trace_ok(tr)

def unpriv(tr: List<&2, Ft.Ev>) -> Bool:
  Ft.unpriv(tr)

def all_inside(ms: List<&2, Fs.Mut>) -> Bool:
  Ft.all_inside(ms)

# tar c's limits
# --------------
# tar c dies when a root is missing (it cannot stat it), or at the first
# member whose path (a directory's with its '/'), link, or owner names
# pass 65536 bytes (tar x refuses longer values), or once the archive's
# bound (Tar.mcost per member: the strings' bytes, 4096 bytes of headers,
# the data and its padding) with the two zero blocks would pass 2^62
# bytes (Tar.room). create_ok is that check over the entries it archives
# (Wo.entries: its walk).

def root_node(n: Fs.Node) -> Bool:
  match n:
    case Fs.NFree{}:
      False{}
    case _:
      True{}

def root_rv(rv: M.Rv, +ns: List<&2, Fs.Node>) -> Bool:
  match rv:
    case M.VHit{d, nm, i}:
      root_node(M.nget(ns, i))
    case _:
      False{}

# every root names something from the current directory (its last
# component not followed, as tar c's fstatat)
def roots_hit(+w: Fs.World, roots: List<&2, String>) -> Bool:
  match roots:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(root_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), roots_hit(w, t))

# an entry's path, link and size in its header
def e_path(+p: String, k: Fs.EKind) -> String:
  match k:
    case Fs.EDir{m}:
      String.append(p, "/")
    case _:
      p

def e_link(k: Fs.EKind) -> String:
  match k:
    case Fs.ESym{m, t}:
      t
    case Fs.ELink{t}:
      t
    case _:
      ""

def e_size(k: Fs.EKind) -> U64.U64:
  match k:
    case Fs.EReg{m, d}:
      U64.from_nat(List.length(&2, U32, d))
    case _:
      U64.zero()

def ents_fit(xs: List<&2, Fs.Xe>, +tot: U64.U64) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Fs.Xe{Fs.Ent{p, +k}, +u, +g}, t}:
      +ph = e_path(p, k)
      +lk = e_link(k)
      +sz = e_size(k)
      +t2 = Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(u), Hd.slen(g), sz))
      Bool.and(Bool.and(Tar.str4_ok(ph, lk, u, g), Tar.room(t2)), ents_fit(t, t2))

def create_ok(+w: Fs.World, +roots: List<&2, String>) -> Bool:
  Bool.and(roots_hit(w, roots), ents_fit(M.entries(w, roots), U64.zero()))

# tar's archive name on the command line (fsm's arch_ok: "-", or a new
# single name in the current directory that is not a root), and the names
# can be typed: the roots and it are valid UTF-8 of at most 65536 bytes
# (the command line's strings are code points, which tar encodes as UTF-8
# bytes; a live tar c already needs member paths of at most 65536 bytes)
def u8_all(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+h, t}:
      Bool.and(Bool.and(Hd.utf8_ok(h), Tar.fits(65536n, h)), u8_all(t))

def arch_ok(+w: Fs.World, +roots: List<&2, String>, +f: String) -> Bool:
  Bool.and(M.arch_ok(w, roots, f), Bool.and(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), u8_all(roots)))

# where tar x reads its archive: "-" (the standard input), or a name as
# arch_ok's (the roots need not be typed here)
def in_ok(+w: Fs.World, +roots: List<&2, String>, +f: String) -> Bool:
  Bool.and(M.arch_ok(w, roots, f), Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)))

# a name as typed: its bytes decoded as UTF-8
def typed(+s: String) -> String:
  Tar.u8text(s)

def typed_all(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      typed(h) <> typed_all(t)

# Command lines
# -------------

# the flag letters: z (gzip), v (verbose)
def zs(z: Bool) -> String:
  match z:
    case True{}:
      "z"
    case False{}:
      ""

def vs(v: Bool) -> String:
  match v:
    case True{}:
      "v"
    case False{}:
      ""

# a level digit: k for k < 10, none from 10 on
def ds(k: Nat) -> String:
  match k:
    case 0n:
      "0"
    case 1n+k1:
      match k1:
        case 0n:
          "1"
        case 1n+k2:
          match k2:
            case 0n:
              "2"
            case 1n+k3:
              match k3:
                case 0n:
                  "3"
                case 1n+k4:
                  match k4:
                    case 0n:
                      "4"
                    case 1n+k5:
                      match k5:
                        case 0n:
                          "5"
                        case 1n+k6:
                          match k6:
                            case 0n:
                              "6"
                            case 1n+k7:
                              match k7:
                                case 0n:
                                  "7"
                                case 1n+k8:
                                  match k8:
                                    case 0n:
                                      "8"
                                    case 1n+k9:
                                      match k9:
                                        case 0n:
                                          "9"
                                        case 1n+k10:
                                          ""

# the level it sets: k, else gzip's default 6
def lvl(k: Nat) -> U32:
  match k:
    case 0n:
      0
    case 1n+k1:
      match k1:
        case 0n:
          1
        case 1n+k2:
          match k2:
            case 0n:
              2
            case 1n+k3:
              match k3:
                case 0n:
                  3
                case 1n+k4:
                  match k4:
                    case 0n:
                      4
                    case 1n+k5:
                      match k5:
                        case 0n:
                          5
                        case 1n+k6:
                          match k6:
                            case 0n:
                              6
                            case 1n+k7:
                              match k7:
                                case 0n:
                                  7
                                case 1n+k8:
                                  match k8:
                                    case 0n:
                                      8
                                    case 1n+k9:
                                      match k9:
                                        case 0n:
                                          9
                                        case 1n+k10:
                                          6

# tar -c[z][v][0-9]f F names (F and the names: byte strings, typed)
def c_args(z: Bool, v: Bool, k: Nat, +f: String, ns: List<&2, String>) -> List<&2, String>:
  "tar" <> String.append("-c", String.append(zs(z), String.append(vs(v), String.append(ds(k), "f")))) <> typed(f) <> typed_all(ns)

# tar -x[z][v]f F
def x_args(z: Bool, v: Bool, +f: String) -> List<&2, String>:
  "tar" <> String.append("-x", String.append(zs(z), String.append(vs(v), "f"))) <> typed(f) <> []

# gzip'd input: tar x takes its input as gzip'd when asked to (z) or when
# its first two bytes are gzip's magic 31, 139 (gralha-gzip-frame's
# SPEC.bend ids_ok: ID1 ID2), as Tar.run_extract's test on its first window
# reads them. (Which gzip input is bad is gralha-gzip-frame's SPEC.bend's
# Damaged; see LAWS' tar_gz_bad.)
def gz_in(+bytes: List<&2, U32>, gz: Bool) -> Bool:
  gz || G.ids_ok(bytes)
