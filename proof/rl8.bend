# bridge-real, layer 8: the metadata tar x sets is fs_apply's. tar x asks
# chown with flag root (QLMetaAt/QFMeta's b2u(xs_root)) and the ids it
# looked up (owner names known to the system, else the archive's ids);
# fs_apply asks chown with flag is_root(w) and x_uid/x_gid. With RX's
# b_eq(root, is_root(w)) and, as root, the same ids, meta_set gives the
# same metadata (MSET; the old mode matters only when the mode is not set).
# FIFO_EQ: FX_FIFO's node (rl7) is fsm5's EFIFO node.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm5.bend as F5
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr

def MSET(R: Bool, r: Bool, cm: Bool, +hr: {RL4.b_eq(R, r) == True{} : Bool},
    +md1: U32, +md2: U32, +t1: U64.U64, +t2: U64.U64, +x1: U32, +x2: U32, +u: U32, +g: U32,
    +U: U32, +G: U32, +XU: U32, +XG: U32, +mo: U32, +mt: U64.U64, +nx: U32,
    +hm: {M.pick_u32(cm, 0, md1) == M.pick_u32(cm, 0, md2) : U32},
    +hu: {M.pick_u32(R, U, 0) == M.pick_u32(R, XU, 0) : U32},
    +hg: {M.pick_u32(R, G, 0) == M.pick_u32(R, XG, 0) : U32})
    -> {M.meta_set(Fs.Meta{md1, t1, x1, u, g}, r, Tar.u_nz(Ustar.b2u(R)), U, G, cm, mo, mt, nx) == M.meta_set(Fs.Meta{md2, t2, x2, u, g}, r, r, XU, XG, cm, mo, mt, nx) : Fs.Meta}:
  match R, r, cm:
    case True{}, True{}, True{}:
      +A = U32.and(mo, 4095)
      Equal.trans(Fs.Meta, Fs.Meta{A, mt, nx, U, G}, Fs.Meta{A, mt, nx, XU, G}, Fs.Meta{A, mt, nx, XU, XG},
        Equal.cong(U32, Fs.Meta, z => Fs.Meta{A, mt, nx, z, G}, U, XU, hu),
        Equal.cong(U32, Fs.Meta, z => Fs.Meta{A, mt, nx, XU, z}, G, XG, hg))
    case True{}, True{}, False{}:
      Equal.trans(Fs.Meta, Fs.Meta{md1, mt, nx, U, G}, Fs.Meta{md2, mt, nx, U, G}, Fs.Meta{md2, mt, nx, XU, XG},
        Equal.cong(U32, Fs.Meta, z => Fs.Meta{z, mt, nx, U, G}, md1, md2, hm),
        Equal.trans(Fs.Meta, Fs.Meta{md2, mt, nx, U, G}, Fs.Meta{md2, mt, nx, XU, G}, Fs.Meta{md2, mt, nx, XU, XG},
          Equal.cong(U32, Fs.Meta, z => Fs.Meta{md2, mt, nx, z, G}, U, XU, hu),
          Equal.cong(U32, Fs.Meta, z => Fs.Meta{md2, mt, nx, XU, z}, G, XG, hg)))
    case True{}, False{}, c:
      Arr.C1.Bool.clash.ft({M.meta_set(Fs.Meta{md1, t1, x1, u, g}, False{}, True{}, U, G, c, mo, mt, nx) == M.meta_set(Fs.Meta{md2, t2, x2, u, g}, False{}, False{}, XU, XG, c, mo, mt, nx) : Fs.Meta}, hr)
    case False{}, True{}, c:
      Arr.C1.Bool.clash.ft({M.meta_set(Fs.Meta{md1, t1, x1, u, g}, True{}, False{}, U, G, c, mo, mt, nx) == M.meta_set(Fs.Meta{md2, t2, x2, u, g}, True{}, True{}, XU, XG, c, mo, mt, nx) : Fs.Meta}, hr)
    case False{}, False{}, True{}:
      {==}
    case False{}, False{}, False{}:
      Equal.cong(U32, Fs.Meta, z => Fs.Meta{z, mt, nx, u, g}, md1, md2, hm)

# FX_FIFO's node is EFIFO's
def FIFO_EQ(+w: Fs.World, R: Bool, +mode: U32, +U: U32, +G: U32, +mt: U64.U64, +nx: U32, +u0: U32, +g0: U32, +un: String, +gn: String,
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool},
    +hu: {M.pick_u32(R, U, 0) == M.pick_u32(R, M.x_uid(w, un, Fs.Meta{mode, mt, nx, u0, g0}), 0) : U32},
    +hg: {M.pick_u32(R, G, 0) == M.pick_u32(R, M.x_gid(w, gn, Fs.Meta{mode, mt, nx, u0, g0}), 0) : U32})
    -> {RL7.fifo_n(w, R, mode, U, G, mt, nx) == F5.lmn(w, Fs.NFifo{M.new_meta(w, 384)}, True{}, Fs.Meta{mode, mt, nx, u0, g0}, un, gn) : Fs.Node}:
  +m = {Fs.Meta{mode, mt, nx, u0, g0} : Fs.Meta}
  Equal.cong(Fs.Meta, Fs.Node, z => Fs.NFifo{z},
    M.meta_set(Fs.Meta{M.umasked(mode, Fs.umask(w)), Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, M.is_root(w), Tar.u_nz(Ustar.b2u(R)), U, G, True{}, mode, mt, nx),
    M.meta_set(Fs.Meta{M.umasked(384, Fs.umask(w)), Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, M.is_root(w), M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), True{}, mode, mt, nx),
    MSET(R, M.is_root(w), True{}, hr, M.umasked(mode, Fs.umask(w)), M.umasked(384, Fs.umask(w)), Fs.now(w), Fs.now(w), 0, 0, Fs.euid(w), Fs.egid(w), U, G, M.x_uid(w, un, m), M.x_gid(w, gn, m), mode, mt, nx, {==}, hu, hg))
