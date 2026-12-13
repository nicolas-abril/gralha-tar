# tar_dies is FALSE as stated (fs_ok only): fs_ok's vfull checks walk
# below the root and the current directory only, and ".." from the current
# directory can leave both. World: root 0 (empty), cwd 1 = C (empty), 2 =
# P {c -> C, A -> P} with A a name of 16383 bytes 'a' (sorted before "c").
# P names itself once (nodes_ok: a directory named at most once), C is
# named once (by P); P is below neither the root nor C. Roots [".."]: ".."
# from C is P (fsm.parent: the first directory holding C).
# Proved here (stock): FS fs_ok holds; OK create_ok holds (M.entries walks
# P at fuel nlen(nodes) = 3: its deepest member "../A/A/A/" is 3L + 6 =
# 49155 bytes, every check passes).
# tar c (not proved here; see bridge-state.md "bridge-create 2"): it walks
# P, then "A" opened in P's descriptor is P again, without end, in
# preorder "..", "../A", "../A/A", "../A/A/A", "../A/A/A/A"; the last path
# is 4L + 8 = 65540 bytes, so pm_check dies ("a name ... longer than 65536
# bytes"): create_died is True while Bool.not(create_ok) is False.
# The machine side does not evaluate within the limits: the stock checker
# runs past 300 s on {Tar.create_died(w(), [".."], False{}, 6, 1) == True{}}
# and `bend` evaluating it passes 5 GB.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64

def big(n: Nat) -> String:
  match n:
    case 0n:
      ""
    case 1n+p:
      SCon{Chr{97}, big(p)}

def mt() -> Fs.Meta:
  Fs.Meta{493, U64.zero(), 0, 0, 0}

# root 0 (empty), cwd 1 = C (empty), 2 = P {c -> C, X -> P}
def w() -> Fs.World:
  Fs.World{[Fs.NDir{mt(), []}, Fs.NDir{mt(), []}, Fs.NDir{mt(), [Fs.Kid{"c", 1n}, Fs.Kid{big(16383n), 2n}]}], 0n, 1n, [], [], 0, 0, 18, U64.zero()}

def FS() -> {Wo.fs_ok(w()) == True{} : Bool}:
  {==}

def OK() -> {Wo.create_ok(w(), [".."]) == True{} : Bool}:
  {==}

