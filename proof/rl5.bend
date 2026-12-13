# bridge-real, layer 5: LMETA_DIR. fs_apply's end pass opens a deferred
# directory (O_RDONLY|O_DIRECTORY|O_NOFOLLOW), sets its metadata through
# the descriptor and closes it (fin_open, fmeta_x); tar x's end pass sets
# it by name, not following (QLMetaAt with setmode 1, after fstatat saw the
# same directory). For a name that holds a directory both give the same
# world (the descriptors differ: fs_apply's has one more, closed).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm3.bend as F3

def LMETA_DIR(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +j: Nat, +c2: String, +i: Nat, +dm: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +m: Fs.Meta, +un: String, +gn: String,
    +hv: {M.at(M.Ps{w, fds}, d, c, False{}) == M.VHit{j, c2, i} : M.Rv},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{dm, ks} : Fs.Node})
    -> {M.ps_w(M.fin_open(M.openat(M.Ps{w, fds}, d, c, M.fl_dir(), 0), m, un, gn)) == M.ps_w(M.pr_ps(M.lmetaat(M.Ps{w, fds}, d, c, M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), True{}, M.m_mode(m), M.m_mtime(m), M.m_ns(m)))) : Fs.World}:
  +r = M.is_root(w)
  +U = M.x_uid(w, un, m)
  +G = M.x_gid(w, gn, m)
  +md = M.m_mode(m)
  +mt = M.m_mtime(m)
  +nx = M.m_ns(m)
  +RHS = M.ps_w(M.pr_ps(M.meta_at(M.Ps{w, fds}, i, r, U, G, True{}, md, mt, nx)))
  %Equal.sym(M.Rv, M.at(M.Ps{w, fds}, d, c, False{}), M.VHit{j, c2, i}, hv) : {M.ps_w(M.fin_open(M.op_rv(M.Ps{w, fds}, M.fl_dir(), _, 0), m, un, gn)) == M.ps_w(M.pr_ps(M.lm_rv(_, M.Ps{w, fds}, r, U, G, True{}, md, mt, nx))) : Fs.World}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NDir{dm, ks}, hn) : {M.ps_w(M.fin_open(M.op_hit(M.Ps{w, fds}, M.fl_dir(), _, i), m, un, gn)) == RHS : Fs.World}
  %Equal.sym(M.Fd, M.fget(M.fadd(fds, M.FdOpen{i, False{}, 0n}), M.flen(fds)), M.FdOpen{i, False{}, 0n}, F3.FGA_EQ(fds, M.FdOpen{i, False{}, 0n})) : {M.ps_w(M.pr_ps(M.close(M.pr_ps(M.fm_fd(_, M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, r, U, G, md, mt, nx)), M.flen(fds)))) == RHS : Fs.World}
  {==}
