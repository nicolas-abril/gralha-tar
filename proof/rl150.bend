# bridge-real, layer 150 (bridge-real 31): the stdin fs layer's types at ANY
# verbose flag v (rl77 FSP / FK at v), for rl144 MSZ and rl146-rl149's providers.
#   FSP(h, x, ps, X, v, Fk, G): for every window, source, fuel with vn(v, Fk)
#     <= lw(f, o), offsets and Mw parts: RL76.FSRV (N <= vn(v, Fk) steps).
#   FK(h, X, U, v, Fk, G): FSP at every x, ps related to X by RX with xq(x)
#     and the descriptor budget (rl53 MS's fb).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as SM
import ./rl4.bend as RL4
import ./rl29.bend as RL29
import ./rl53.bend as RL53
import ./rl75.bend as RL75
import ./rl76.bend as RL76
import ./ce1.bend as CE1
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

# the fs layer at a state at v, as a parameter
def FSP(+h: Hd.Mh, +x: Tar.Xs, +ps: M.Ps, +X: M.Xs, +v: Bool, +Fk: Nat, +G: Nat) -> Type:
  @a: Array<U32> -> @src: Tar.Src -> @+f: Nat -> @+o: U64.U64 -> @+off: U32 -> @+n: U32 -> @+g: U32 -> @+kv: List<&2, Tar.Kv> ->
  @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 -> @+tr: List<&2, Ft.Ev> -> @+ms: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> ->
  @+hf: {Nat.is_lt(RL75.vn(v, Fk), 1n+RL29.lw(f, o)) == True{} : Bool} ->
  RL76.FSRV(h, a, src, f, o, x, v, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, CE1.rd(CE1.Mm{h, []}), Fk, G)

# FSP at every state related to X
def FK(+h: Hd.Mh, +X: M.Xs, +U: Nat, +v: Bool, +Fk: Nat, +G: Nat) -> Type:
  @+x: Tar.Xs -> @+ps: M.Ps -> @rx: RL4.RX(x, ps, X) -> @+hx: {RL53.xq(x) == True{} : Bool} ->
  @+fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd(CE1.Mm{h, []})), RL53.dresX(X))), U) == True{} : Bool} ->
  FSP(h, x, ps, X, v, Fk, G)
