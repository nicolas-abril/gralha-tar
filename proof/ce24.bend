# tar_entries assembled: tar c's output is a stream of members ms (plain:
# CE_PLAIN's CEN; gzip: a gzip member of plain(ms, 1024), CE_GZ's CEZ) and
# tar t reads rdall(ms) back (LS_PLAIN, LS_GZ). The sibling results not
# landed yet are explicit parameters of exactly the posted shapes:
#   CGZ  bridge-gzo's CE_GZ    (## bridge-gzo, Statement)
#   PLS  bridge-list's LS_PLAIN = CL27.PLS() (LS_PLAINP(px) until the pax exit lands)
#   LGZ  bridge-list's LS_GZ   (## bridge-gzo 2, from bridge-list 7)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/gzip-frame/SPEC.bend as G
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce18.bend as CE18
import ./ce21.bend as CE21
import ./ce23.bend as CE23

# CE_GZ's result (bridge-gzo's CEZ)
def CEZ(+w: Fs.World, +roots0: List<&2, String>, +bs: List<&2, U32>) -> Type:
  Sigma<&1, &1, List<&2, CE1.Mm>, ms =>
  Sigma<&1, &1, G.Gzip<bs, CE2.plain(ms, 1024n)>, _ =>
  Sigma<&1, &1, {CE2.rdall(ms) == M.entries(w, roots0) : List<&2, Fs.Xe>}, _ =>
  Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
  Sigma<&1, &1, U64.U64, T => Sigma<&1, &1, {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool}, _ =>
  Sigma<&1, &1, U64.U64, T2 => {Nat.is_lt(Pk.lenn(bs), 1n+U64.to_nat(T2)) == True{} : Bool}>>>>>>>

# CE_GZ
def CGZ() -> Type:
  @+w: Fs.World -> @+roots0: List<&2, String> -> @+level: U32 -> @+threads: U32 ->
  @+ok: {Wo.rt_ok(w, roots0) == True{} : Bool} ->
  @+alive: {Tar.create_died(w, roots0, True{}, level, threads) == False{} : Bool} ->
  @+sm: {Sm.small_b(w, roots0, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  CEZ(w, roots0, Tar.run_create(w, roots0, True{}, level, threads))

# LS_PLAIN (CL27.PLS)
def PLS(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+T: U64.U64 -> @+hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool} ->
  @+e: Nat -> @+hz: {z == Nat.add(U32.to_nat(1024), e) : Nat} ->
  {Tar.run_list(CE2.plain(ms, z), False{}, "-", xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}

# LS_GZ
def LGZ(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @v: G.Gzip<b, CE2.plain(ms, 1024n)> ->
  @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+Tp: U64.U64 -> @+hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool} ->
  @+Tb: U64.U64 -> @+hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool} ->
  {Tar.run_list(b, True{}, "-", xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}

# run_list(X) == rdall(ms) == entries, X == the run's output
def FIN(+xt: U32, +gz: Bool, -X: List<&2, U32>, -Y: List<&2, U32>, -ms: List<&2, CE1.Mm>, -E: List<&2, Fs.Xe>,
    e1: {X == Y : List<&2, U32>}, e2: {Tar.run_list(Y, gz, "-", xt) == CE2.rdall(ms) : List<&2, Fs.Xe>},
    e3: {CE2.rdall(ms) == E : List<&2, Fs.Xe>}) -> {Tar.run_list(X, gz, "-", xt) == E : List<&2, Fs.Xe>}:
  Equal.trans(List<&2, Fs.Xe>, Tar.run_list(X, gz, "-", xt), Tar.run_list(Y, gz, "-", xt), E,
    Equal.cong(List<&2, U32>, List<&2, Fs.Xe>, b => Tar.run_list(b, gz, "-", xt), X, Y, e1),
    Equal.trans(List<&2, Fs.Xe>, Tar.run_list(Y, gz, "-", xt), CE2.rdall(ms), E, e2, e3))

# plain mode
def EPL(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, c: CE18.CEN(w, roots, Tar.run_create(w, roots, False{}, level, threads)),
    pls: PLS(xt)) -> {Tar.run_list(Tar.run_create(w, roots, False{}, level, threads), False{}, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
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
                                  FIN(xt, False{}, Tar.run_create(w, roots, False{}, level, threads), CE2.plain(ms, z), ms, M.entries(w, roots),
                                    e1, pls(ms, z, hms, T, hT, e, hz), e2)

# gzip mode
def EGZ(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, c: CEZ(w, roots, Tar.run_create(w, roots, True{}, level, threads)),
    lgz: LGZ(xt)) -> {Tar.run_list(Tar.run_create(w, roots, True{}, level, threads), True{}, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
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
                              FIN(xt, True{}, Tar.run_create(w, roots, True{}, level, threads), Tar.run_create(w, roots, True{}, level, threads), ms, M.entries(w, roots),
                                {==}, lgz(ms, Tar.run_create(w, roots, True{}, level, threads), v, hms, Tp, hTp, Tb, hTb), e2)

# Laws.tar_entries, with CE_GZ / LS_PLAIN / LS_GZ as parameters
def TAR_ENTRIES(+xt: U32, +w: Fs.World, +roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32,
    +ok: {Wo.rt_ok(w, roots) == True{} : Bool}, +alive: {Tar.create_died(w, roots, gz, level, threads) == False{} : Bool},
    +sm: {Sm.small_b(w, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    cgz: CGZ(), pls: PLS(xt), lgz: LGZ(xt))
    -> {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}:
  match gz:
    case False{}:
      EPL(xt, w, roots, level, threads, CE23.CE_PLAIN(w, roots, level, threads, ok, alive, sm), pls)
    case True{}:
      EGZ(xt, w, roots, level, threads, cgz(w, roots, level, threads, ok, alive, sm), lgz)
