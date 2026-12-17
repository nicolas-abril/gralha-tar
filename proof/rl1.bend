# bridge-real, layer 1: the shape of tar_real and the create scan's stat.
# TOP: tar_real from three equations: the extraction refines fs_apply of
# what tar t lists (EXT), tar t lists the model's entries (tar_entries),
# and the model's round trip (RT_ALL, meta-model's proof/fsm38.bend, in
# the Wo.* spelling RTW gives). STT: the stat words the model answers
# read back (stt_of) as the node's fields; U64_ETA for its 64-bit fields.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64

# RT_ALL's statement (M.*) in the laws' spelling (Wo.*: aliases)
def RTW(+w: Fs.World, +roots: List<&2, String>, h: {M.view(M.fs_apply(M.entries(w, roots), M.clear(w, roots)), roots) == M.expect(w, roots) : List<&2, Fs.Ent>}) -> {Wo.view(M.fs_apply(Wo.entries(w, roots), Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  h

# tar_real from EXT, tar_entries and the model's round trip
def TOP(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32, ex: {Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt, Wo.clear(w, roots)) == M.fs_apply(Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt), Wo.clear(w, roots)) : Fs.World}, en: {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}, rt: {Wo.view(M.fs_apply(Wo.entries(w, roots), Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}) -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  %Equal.sym(Fs.World, Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt, Wo.clear(w, roots)), M.fs_apply(Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt), Wo.clear(w, roots)), ex) : {Wo.view(_, roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(List<&2, Fs.Xe>, Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt), Wo.entries(w, roots), en) : {Wo.view(M.fs_apply(_, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  rt

# a U64 is its two words
def U64_ETA(x: U64.U64) -> {U64.U64{U64.high(x), U64.low(x)} == x : U64.U64}:
  match x:
    case U64.U64{hi, lo}:
      {==}

# the model's stat answer, read back by tar c: the node's type, mode,
# owners, mtime and nanoseconds, device 1, its size, inode and link count
# (as words), device numbers
def STT(+t: U32, +mode: U32, +mt: U64.U64, +ns: U32, +uid: U32, +gid: U32, +size: Nat, +ino: Nat, +nl: Nat, +ma: U32, +mi: U32) -> {Tar.stt_of(Tar.st_words(M.St{t, Fs.Meta{mode, mt, ns, uid, gid}, size, ino, nl, ma, mi})) == Tar.Stt{t, mode, uid, gid, U64.U64{U64.high(U64.from_nat(size)), U64.low(U64.from_nat(size))}, U64.U64{U64.high(mt), U64.low(mt)}, ns, U64.U64{0, 1}, U64.U64{U64.high(U64.from_nat(ino)), U64.low(U64.from_nat(ino))}, U32.from_nat(nl), ma, mi} : Tar.Stt}:
  {==}

# the same with the 64-bit fields as values
def STTV(+t: U32, +mode: U32, +mt: U64.U64, +ns: U32, +uid: U32, +gid: U32, +size: Nat, +ino: Nat, +nl: Nat, +ma: U32, +mi: U32) -> {Tar.stt_of(Tar.st_words(M.St{t, Fs.Meta{mode, mt, ns, uid, gid}, size, ino, nl, ma, mi})) == Tar.Stt{t, mode, uid, gid, U64.from_nat(size), mt, ns, U64.U64{0, 1}, U64.from_nat(ino), U32.from_nat(nl), ma, mi} : Tar.Stt}:
  %U64_ETA(U64.from_nat(size)) : {Tar.stt_of(Tar.st_words(M.St{t, Fs.Meta{mode, mt, ns, uid, gid}, size, ino, nl, ma, mi})) == Tar.Stt{t, mode, uid, gid, _, mt, ns, U64.U64{0, 1}, U64.from_nat(ino), U32.from_nat(nl), ma, mi} : Tar.Stt}
  %U64_ETA(mt) : {Tar.stt_of(Tar.st_words(M.St{t, Fs.Meta{mode, mt, ns, uid, gid}, size, ino, nl, ma, mi})) == Tar.Stt{t, mode, uid, gid, U64.U64{U64.high(U64.from_nat(size)), U64.low(U64.from_nat(size))}, _, ns, U64.U64{0, 1}, U64.from_nat(ino), U32.from_nat(nl), ma, mi} : Tar.Stt}
  %U64_ETA(U64.from_nat(ino)) : {Tar.stt_of(Tar.st_words(M.St{t, Fs.Meta{mode, mt, ns, uid, gid}, size, ino, nl, ma, mi})) == Tar.Stt{t, mode, uid, gid, U64.U64{U64.high(U64.from_nat(size)), U64.low(U64.from_nat(size))}, U64.U64{U64.high(mt), U64.low(mt)}, ns, U64.U64{0, 1}, _, U32.from_nat(nl), ma, mi} : Tar.Stt}
  STT(t, mode, mt, ns, uid, gid, size, ino, nl, ma, mi)
