# tar_entries at any archive name (x6): Laws.tar_entries is TENT. f = "-"
# is wr1's TENTW (ce24 TAR_ENTRIES over standard input); any other f is
# the archive file: TAR_ENTRIESF here, ce24's EPL / EGZ with lf25 PLSF
# (plain) and lz24 LGZF (gzip) in place of PLS / LGZ.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as SM
import ./fsm1.bend as F1
import ./db1.bend as DB1
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce18.bend as CE18
import ./ce23.bend as CE23
import ./ce24.bend as CE24
import ./wr1.bend as WR1
import ./lf25.bend as LF25
import ./lz24.bend as LZ24
import ./lzp.bend as LZP
import ./cg9c1.bend as CG9C1
import ./pz8x.bend as PZ8X
import ../../bend2-libs/u64/u64.bend as U64

# run_list(X) == rdall(ms) == entries, X == the run's output (ce24 FIN)
def FINF(+xt: U32, +gz: Bool, +F: String, -X: List<&2, U32>, -Y: List<&2, U32>, -ms: List<&2, CE1.Mm>, -E: List<&2, Fs.Xe>,
    e1: {X == Y : List<&2, U32>}, e2: {Tar.run_list(Y, gz, Wo.typed(F), xt) == CE2.rdall(ms) : List<&2, Fs.Xe>},
    e3: {CE2.rdall(ms) == E : List<&2, Fs.Xe>}) -> {Tar.run_list(X, gz, Wo.typed(F), xt) == E : List<&2, Fs.Xe>}:
  Equal.trans(List<&2, Fs.Xe>, Tar.run_list(X, gz, Wo.typed(F), xt), Tar.run_list(Y, gz, Wo.typed(F), xt), E,
    Equal.cong(List<&2, U32>, List<&2, Fs.Xe>, b => Tar.run_list(b, gz, Wo.typed(F), xt), X, Y, e1),
    Equal.trans(List<&2, Fs.Xe>, Tar.run_list(Y, gz, Wo.typed(F), xt), CE2.rdall(ms), E, e2, e3))

# plain archive file
def EPLF(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, +F: String, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool},
    c: CE18.CEN(w, roots, Tar.run_create(w, roots, False{}, level, threads)), pls: LF25.PLSF(xt))
    -> {Tar.run_list(Tar.run_create(w, roots, False{}, level, threads), False{}, Wo.typed(F), xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  match c:
    case (ms, c1):
      match c1:
        case (z, c2):
          match c2:
            case (e1, c3):
              match c3:
                case (e2, c4):
                  match c4:
                    case (hms, c5):
                      match c5:
                        case (T, c6):
                          match c6:
                            case (hT, c7):
                              match c7:
                                case (e, hz):
                                  FINF(xt, False{}, F, Tar.run_create(w, roots, False{}, level, threads), CE2.plain(ms, z), ms, M.entries(w, roots),
                                    e1, pls(ms, z, hms, T, hT, e, hz, F, fo, hd0), e2)

# gzip'd archive file
def EGZF(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, +F: String, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool},
    +hdk: {M.data_ok(Tar.run_create(w, roots, True{}, level, threads)) == True{} : Bool}, c: CE24.CEZ(w, roots, Tar.run_create(w, roots, True{}, level, threads)), lgz: LZ24.LGZF(xt))
    -> {Tar.run_list(Tar.run_create(w, roots, True{}, level, threads), True{}, Wo.typed(F), xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  match c:
    case (ms, c1):
      match c1:
        case (v, c2):
          match c2:
            case (e2, c3):
              match c3:
                case (hms, c4):
                  match c4:
                    case (Tp, c5):
                      match c5:
                        case (hTp, c6):
                          match c6:
                            case (Tb, hTb):
                              FINF(xt, True{}, F, Tar.run_create(w, roots, True{}, level, threads), Tar.run_create(w, roots, True{}, level, threads), ms, M.entries(w, roots),
                                {==}, lgz(ms, Tar.run_create(w, roots, True{}, level, threads), v, hms, Tp, hTp, Tb, hTb, F, fo, hd0, hdk), e2)

def TAR_ENTRIESF(+xt: U32, +w: Fs.World, +roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +F: String, +fo: {Wo.in_ok(Tar.w_empty(), [], F) == True{} : Bool}, +hd0: {String.eq(F, "-") == False{} : Bool},
    cgz: CE24.CGZ(), pls: LF25.PLSF(xt), lgz: LZ24.LGZF(xt))
    -> {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(F), xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  match gz:
    case False{}:
      EPLF(xt, w, roots, level, threads, F, fo, hd0, CE23.CE_PLAIN(w, roots, level, threads, ok, alive, sm), pls)
    case True{}:
      EGZF(xt, w, roots, level, threads, F, fo, hd0, DB1.DCR(w, roots, True{}, level, threads, True{}), cgz(w, roots, level, threads, ok, alive, sm), lgz)

# split on f = "-" (wr4 TREALC's pattern)
def TENTC(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool}, +c: Bool, +ec: {String.eq(f, "-") == c : Bool})
    -> {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  match c:
    case True{}:
      %Equal.sym(String, f, "-", F1.seqs(f, "-", ec)) : {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(_), xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}
      WR1.TENTW(xt, CG9C1.CE_GZ(), PZ8X.PXZL0(xt))(w, roots, gz, level, threads, ok, alive, sm)
    case False{}:
      TAR_ENTRIESF(xt, w, roots, gz, level, threads, ok, alive, sm, f, fo, ec, CG9C1.CE_GZ(), LF25.LS_FILEP(xt), LZ24.LZ_GZP(xt, LZP.PXZLF(xt)))

# Exported: Laws.tar_entries
def TENT(+w: Fs.World, +roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {SM.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +xt: U32, +f: String, +fo: {Wo.in_ok(Tar.w_empty(), [], f) == True{} : Bool})
    -> {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, Wo.typed(f), xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  TENTC(xt, w, roots, gz, level, threads, ok, alive, sm, f, fo, String.eq(f, "-"), {==})
