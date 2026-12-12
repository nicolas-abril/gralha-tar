# bridge-cli: tar_cli's goal for "-" with tar c verbose or not (tar x not
# verbose), from tar_real's: cl7t.VC turns tar c -v into tar c (the same
# Cr, its death included), then cl6.TDASH2.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ./cl6.bend as C6
import ./cl7t.bend as C7T

def TDASHV(+z: Bool, cv: Bool, +k: Nat, +w: Fs.World, +roots: List<&2, String>, +threads: U32, +hu: {Wo.u8_all(roots) == True{} : Bool}, +alive: {Tar.cli_create_died(w, Wo.c_args(z, cv, k, "-", roots), threads) == False{} : Bool}, tr: {Wo.view(Tar.run_extract(Tar.run_create(w, roots, z, Wo.lvl(k), threads), z, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, cv, k, "-", roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, cv, k, "-", roots), threads)), Wo.x_args(z, False{}, "-")), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  match cv:
    case False{}:
      C6.TDASH2(z, k, w, roots, threads, hu, alive, tr)
    case True{}:
      +e = C7T.VC(w, roots, z, k, "-", threads, alive)
      +a0 = Equal.trans(Bool, Tar.cr_died(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), Tar.cr_died(Tar.cli_create(w, Wo.c_args(z, True{}, k, "-", roots), threads)), False{}, Equal.cong(Tar.Cr, Bool, c => Tar.cr_died(c), Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads), Tar.cli_create(w, Wo.c_args(z, True{}, k, "-", roots), threads), e), alive)
      %e : {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(_), roots), Tar.cli_out(_), Wo.x_args(z, False{}, "-")), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}
      C6.TDASH2(z, k, w, roots, threads, hu, a0, tr)
