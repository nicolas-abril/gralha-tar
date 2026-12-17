# tar t (run_list), part 26: LS_GZ from the gzip walk and LS_PLAIN.
#   XGW(xt): the gzip'd stdin walk as a typed premise (bridge-xgz's, not landed):
#     tar t over b, a gzip stream of plain(ms, 1024), lists what tar t lists
#     over plain(ms, 1024) itself. Same binders as ce24 LGZ (bridge-gzo 2's
#     CE_GZ shape), so it is built from CE_GZ's facts unchanged.
#   LS_GZP(xt, gw: XGW(xt), pls: CL27.PLS(xt)) : ce24 LGZ() (its exact text, written
#     out here: no ce24 import) = gw then pls at z = 1024 = to_nat(1024) + 0.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./cl27.bend as CL27
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/gzip-frame/SPEC.bend as G

def XGW(+xt: U32) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @v: G.Gzip<b, CE2.plain(ms, 1024n)> ->
  @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+Tp: U64.U64 -> @+hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool} ->
  @+Tb: U64.U64 -> @+hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool} ->
  {Tar.run_list(b, True{}, "-", xt) == Tar.run_list(CE2.plain(ms, 1024n), False{}, "-", xt) : List<&2, Fs.Xe>}

def LS_GZP(+xt: U32, gw: XGW(xt), pls: CL27.PLS(xt)) ->
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @v: G.Gzip<b, CE2.plain(ms, 1024n)> ->
  @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+Tp: U64.U64 -> @+hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool} ->
  @+Tb: U64.U64 -> @+hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool} ->
  {Tar.run_list(b, True{}, "-", xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  ms => b => v => hms => Tp => hTp => Tb => hTb =>
    Equal.trans(List<&2, Fs.Xe>, Tar.run_list(b, True{}, "-", xt), Tar.run_list(CE2.plain(ms, 1024n), False{}, "-", xt), CE2.rdall(ms),
      gw(ms, b, v, hms, Tp, hTp, Tb, hTb), pls(ms, 1024n, hms, Tp, hTp, 0n, {==}))
