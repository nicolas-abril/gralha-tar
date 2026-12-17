# bridge-cli, layer 3: tar_cli's archive "-" (standard output, standard
# input), not verbose, reduced to tar_real's runs. tar c from the command
# line is one step (its QThreads answer, T0) before Tar.create_run's start
# (cl1 CSD; same Cfg once the typed names' bytes are the roots, hr), so
# a run that did not die is create_run's (cl2 SHIFT): the same world,
# output and death (CDASH, DIED). tar x of "-" is Tar.run_extract (XDASH).
# TDASH: tar_cli's goal for "-" from tar_real's at (w, roots, z, lvl k,
# threads), given that tar c to the standard output leaves the world as
# it was (hw: the create run's world).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ./cl1.bend as C1
import ./cl2.bend as C2
import ../../bend2-libs/proof-kit/array.bend as Arr

# tar c's state after its QThreads answer, args "-"
def T0(+w: Fs.World, +roots: List<&2, String>, +z: Bool, +cv: Bool, +k: Nat, +threads: U32) -> Tar.Mt:
  Tar.Mt{Tar.SThreads{Wo.typed_all(roots), z, cv, "/dev/stdout", Wo.lvl(k)}, Tar.Mr{Tar.ANum{threads}, Tar.mw_new(Tar.OqM{}, w, [], threads), False{}}}

# the command line's tar c of "-" is the run from T0
def CC0(+w: Fs.World, +roots: List<&2, String>, +z: Bool, +cv: Bool, +k: Nat, +threads: U32) -> {Tar.cli_create(w, Wo.c_args(z, cv, k, "-", roots), threads) == Tar.mt_cr(Tar.m_run(Tar.depth(), T0(w, roots, z, cv, k, threads))) : Tar.Cr}:
  %Equal.sym(Tar.Go, Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.c_args(z, cv, k, "-", roots))}), Tar.create_start(Wo.typed_all(roots), z, cv, "/dev/stdout", Wo.lvl(k)), C1.CSD(z, cv, k, roots)) : {Tar.mt_cr(Tar.m_run(Tar.depth(), Tar.m_turn(_, Tar.mw_new(Tar.OqM{}, w, [], threads)))) == Tar.mt_cr(Tar.m_run(Tar.depth(), T0(w, roots, z, cv, k, threads))) : Tar.Cr}
  {==}

# a create's parts
def CWO(t: Tar.Mt) -> {Tar.cli_world(Tar.mt_cr(t)) == Tar.mt_world(t) : Fs.World}:
  match t:
    case Tar.Mt{st, Tar.Mr{ans, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}}:
      {==}

def COU(t: Tar.Mt) -> {Tar.cli_out(Tar.mt_cr(t)) == Tar.mt_out(t) : List<&2, U32>}:
  match t:
    case Tar.Mt{st, Tar.Mr{ans, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}}:
      {==}

def CDI(t: Tar.Mt) -> {Tar.cr_died(Tar.mt_cr(t)) == Bool.not(Tar.mt_ended(t)) : Bool}:
  match t:
    case Tar.Mt{st, Tar.Mr{ans, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}}:
      {==}

# a create that did not die stopped
def ALIVE(t: Tar.Mt, h: {Tar.cr_died(Tar.mt_cr(t)) == False{} : Bool}) -> {Tar.mt_stop(t) == True{} : Bool}:
  match t:
    case Tar.Mt{st, Tar.Mr{ans, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}}:
      match s:
        case True{}:
          {==}
        case False{}:
          Arr.C1.Bool.clash.tf({Tar.mt_stop(Tar.Mt{st, Tar.Mr{ans, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, False{}}}) == True{} : Bool}, h)

# tar c of "-", not verbose, that stopped within depth d: the run from
# Tar.create_run's start (d stays a variable: SHIFT's 2^d is never closed)
def CDASH.r(+d: Nat, +w: Fs.World, +roots: List<&2, String>, +z: Bool, +k: Nat, +threads: U32, +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>}, hs: {Tar.mt_stop(Tar.m_run(d, T0(w, roots, z, False{}, k, threads))) == True{} : Bool}) -> {Tar.m_run(d, T0(w, roots, z, False{}, k, threads)) == Tar.m_run(d, Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(z, Wo.lvl(k), threads, True{})), Tar.mw_new(Tar.OqM{}, w, [], threads))) : Tar.Mt}:
  +e = C2.SHIFT(d, Tar.SThreads{Wo.typed_all(roots), z, False{}, "/dev/stdout", Wo.lvl(k)}, Tar.ANum{threads}, Tar.mw_new(Tar.OqM{}, w, [], threads), C2.REC(d, T0(w, roots, z, False{}, k, threads)), C2.REC(d, Tar.m_turn(Tar.step(Tar.SThreads{Wo.typed_all(roots), z, False{}, "/dev/stdout", Wo.lvl(k)}, Tar.ANum{threads}), Tar.mw_new(Tar.OqM{}, w, [], threads))), hs)
  %hr : {Tar.m_run(d, T0(w, roots, z, False{}, k, threads)) == Tar.m_run(d, Tar.m_turn(Tar.cr_begin(True{}, _, Tar.m_cfg(z, Wo.lvl(k), threads, True{})), Tar.mw_new(Tar.OqM{}, w, [], threads))) : Tar.Mt}
  Equal.sym(Tar.Mt, Tar.m_run(d, Tar.m_turn(Tar.step(Tar.SThreads{Wo.typed_all(roots), z, False{}, "/dev/stdout", Wo.lvl(k)}, Tar.ANum{threads}), Tar.mw_new(Tar.OqM{}, w, [], threads))), Tar.m_run(d, T0(w, roots, z, False{}, k, threads)), e)

# tar c of "-", not verbose, from the command line, that did not die:
# Tar.create_run, its parts (COUT, CWLD) and its death (DIED)
def CDASH(+w: Fs.World, +roots: List<&2, String>, +z: Bool, +k: Nat, +threads: U32, +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>}, alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), threads) == False{} : Bool}) -> {Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads) == Tar.mt_cr(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})) : Tar.Cr}:
  +e0 = CC0(w, roots, z, False{}, k, threads)
  +a1 = Equal.trans(Bool, Tar.cr_died(Tar.mt_cr(Tar.m_run(Tar.depth(), T0(w, roots, z, False{}, k, threads)))), Tar.cr_died(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), False{}, Equal.cong(Tar.Cr, Bool, c => Tar.cr_died(c), Tar.mt_cr(Tar.m_run(Tar.depth(), T0(w, roots, z, False{}, k, threads))), Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads), Equal.sym(Tar.Cr, Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads), Tar.mt_cr(Tar.m_run(Tar.depth(), T0(w, roots, z, False{}, k, threads))), e0)), alive)
  +r = CDASH.r(Tar.depth(), w, roots, z, k, threads, hr, ALIVE(Tar.m_run(Tar.depth(), T0(w, roots, z, False{}, k, threads)), a1))
  Equal.trans(Tar.Cr, Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads), Tar.mt_cr(Tar.m_run(Tar.depth(), T0(w, roots, z, False{}, k, threads))), Tar.mt_cr(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})), e0, Equal.cong(Tar.Mt, Tar.Cr, t => Tar.mt_cr(t), Tar.m_run(Tar.depth(), T0(w, roots, z, False{}, k, threads)), Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{}), r))

def COUT(+w: Fs.World, +roots: List<&2, String>, +z: Bool, +k: Nat, +threads: U32, +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>}, alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), threads) == False{} : Bool}) -> {Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)) == Tar.run_create(w, roots, z, Wo.lvl(k), threads) : List<&2, U32>}:
  %Equal.sym(Tar.Cr, Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads), Tar.mt_cr(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})), CDASH(w, roots, z, k, threads, hr, alive)) : {Tar.cli_out(_) == Tar.run_create(w, roots, z, Wo.lvl(k), threads) : List<&2, U32>}
  COU(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{}))

def CWLD(+w: Fs.World, +roots: List<&2, String>, +z: Bool, +k: Nat, +threads: U32, +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>}, alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), threads) == False{} : Bool}) -> {Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)) == Tar.mt_world(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})) : Fs.World}:
  %Equal.sym(Tar.Cr, Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads), Tar.mt_cr(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})), CDASH(w, roots, z, k, threads, hr, alive)) : {Tar.cli_world(_) == Tar.mt_world(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})) : Fs.World}
  CWO(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{}))

def DIED(+w: Fs.World, +roots: List<&2, String>, +z: Bool, +k: Nat, +threads: U32, +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>}, +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), threads) == False{} : Bool}) -> {Tar.create_died(w, roots, z, Wo.lvl(k), threads) == False{} : Bool}:
  +e = CDASH(w, roots, z, k, threads, hr, alive)
  %CDI(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})) : {_ == False{} : Bool}
  %e : {Tar.cr_died(_) == False{} : Bool}
  alive

# tar x of "-" (verbose or not): the extract run from its probe of "."
def XDASH(+xt: U32, +z: Bool, +xv: Bool, +W: Fs.World, +s: List<&2, U32>) -> {Tar.cli_extract(W, s, Wo.x_args(z, xv, "-"), xt) == Tar.mt_world(Tar.m_run(Tar.xdepth_in(s), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, xv, "-"}}, Tar.mw_new(Tar.OqM{}, W, s, xt)))) : Fs.World}:
  %Equal.sym(Tar.Go, Tar.step(Tar.SArgs{}, Tar.AArgs{Tar.strs(Wo.x_args(z, xv, "-"))}), Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, xv, "-"}}, C1.XSD(z, xv)) : {Tar.mt_world(Tar.m_run(Tar.xdepth_in(s), Tar.m_turn(_, Tar.mw_new(Tar.OqM{}, W, s, xt)))) == Tar.mt_world(Tar.m_run(Tar.xdepth_in(s), Tar.m_turn(Tar.Go{Tar.QOpenAt{4294967295, ".", 33, 0}, Tar.SXChk{z, xv, "-"}}, Tar.mw_new(Tar.OqM{}, W, s, xt)))) : Fs.World}
  {==}

# ... not verbose: Tar.run_extract
def XDASH0(+xt: U32, +z: Bool, +W: Fs.World, +s: List<&2, U32>) -> {Tar.cli_extract(W, s, Wo.x_args(z, False{}, "-"), xt) == Tar.run_extract(s, z, "-", xt, W) : Fs.World}:
  XDASH(xt, z, False{}, W, s)

# tar_cli's goal for "-", not verbose, from tar_real's at (w, roots, z,
# lvl k, threads): hr (the typed roots' bytes), hw (tar c to the standard
# output leaves the world)
def TDASH(+xt: U32, +z: Bool, +k: Nat, +w: Fs.World, +roots: List<&2, String>, +threads: U32, +hr: {Tar.roots_bytes(Wo.typed_all(roots)) == roots : List<&2, String>}, +hw: {Tar.mt_world(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})) == w : Fs.World}, +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), threads) == False{} : Bool}, tr: {Wo.view(Tar.run_extract(Tar.run_create(w, roots, z, Wo.lvl(k), threads), z, "-", xt, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), Wo.x_args(z, False{}, "-"), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  +ew = Equal.trans(Fs.World, Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), Tar.mt_world(Tar.create_run(w, roots, z, Wo.lvl(k), threads, True{})), w, CWLD(w, roots, z, k, threads, hr, alive), hw)
  +eo = COUT(w, roots, z, k, threads, hr, alive)
  %Equal.sym(Fs.World, Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), w, ew) : {Wo.view(Tar.cli_extract(Wo.clear(_, roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), Wo.x_args(z, False{}, "-"), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(List<&2, U32>, Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), Tar.run_create(w, roots, z, Wo.lvl(k), threads), eo) : {Wo.view(Tar.cli_extract(Wo.clear(w, roots), _, Wo.x_args(z, False{}, "-"), xt), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  %Equal.sym(Fs.World, Tar.cli_extract(Wo.clear(w, roots), Tar.run_create(w, roots, z, Wo.lvl(k), threads), Wo.x_args(z, False{}, "-"), xt), Tar.run_extract(Tar.run_create(w, roots, z, Wo.lvl(k), threads), z, "-", xt, Wo.clear(w, roots)), XDASH0(xt, z, Wo.clear(w, roots), Tar.run_create(w, roots, z, Wo.lvl(k), threads))) : {Wo.view(_, roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
  tr
