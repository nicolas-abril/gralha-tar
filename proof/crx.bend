# tar_check is FALSE as stated (no well-formedness hypothesis): a directory
# with two kids of the same name "a" (fs_ok forbids it: kfresh). M.entries
# walks both kids (the second a symlink whose target is 65537 bytes, so
# create_ok fails), but tar c lstats the name "a" twice and the model's
# lookup (fsm.kfind) finds the first kid (an empty file) both times: tar c
# archives two empty files and ends without dying.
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
      SCon{Chr{120}, big(p)}

def mt() -> Fs.Meta:
  Fs.Meta{420, U64.zero(), 0, 0, 0}

def w() -> Fs.World:
  Fs.World{[Fs.NDir{mt(), [Fs.Kid{"d", 1n}]}, Fs.NDir{mt(), [Fs.Kid{"a", 2n}, Fs.Kid{"a", 3n}]}, Fs.NReg{mt(), []}, Fs.NSym{mt(), big(65537n)}], 0n, 0n, [], [], 0, 0, 18, U64.zero()}

def NOTOK() -> {Wo.create_ok(w(), ["d"]) == False{} : Bool}:
  {==}

def NOTFS() -> {Wo.fs_ok(w()) == False{} : Bool}:
  {==}

def ALIVE() -> {Tar.create_died(w(), ["d"], False{}, 6, 1) == False{} : Bool}:
  {==}
