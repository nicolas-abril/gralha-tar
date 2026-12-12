# bridge-cli: cl3's TDASH with hr (cl4u.HR, from world.bend's u8_all) and
# hw (cl5t.HW) discharged: tar_cli's goal for "-", not verbose, from
# tar_real's.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../world.bend as Wo
import ./cl3.bend as C3
import ./cl4u.bend as C4
import ./cl5t.bend as C5

def TDASH2(+z: Bool, +k: Nat, +w: Fs.World, +roots: List<&2, String>, +threads: U32, +hu: {Wo.u8_all(roots) == True{} : Bool}, +alive: {Tar.cli_create_died(w, Wo.c_args(z, False{}, k, "-", roots), threads) == False{} : Bool}, tr: {Wo.view(Tar.run_extract(Tar.run_create(w, roots, z, Wo.lvl(k), threads), z, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}) -> {Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), roots), Tar.cli_out(Tar.cli_create(w, Wo.c_args(z, False{}, k, "-", roots), threads)), Wo.x_args(z, False{}, "-")), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  C3.TDASH(z, k, w, roots, threads, C4.HR(roots, hu), C5.HW(w, roots, z, Wo.lvl(k), threads), alive, tr)
