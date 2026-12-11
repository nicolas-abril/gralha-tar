# tar_unprivileged's core: answered by the model from a world whose euid
# is not 0, the machine's trace has no chown and no device mknod (UNPRIV).
# No call changes euid (EUQ), so every QWho is answered "not root".
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ../fst.bend as T
import ./fst1.bend as S
import ./fst2.bend as E
import ../../bend2-libs/proof-kit/array.bend as Arr

def eu(ps: M.Ps) -> U32:
  Fs.euid(M.ps_w(ps))

def eup(p: M.Pr) -> U32:
  eu(M.pr_ps(p))

# No call changes euid
# --------------------

def EWN(w: Fs.World, +ns: List<&2, Fs.Node>) -> {Fs.euid(M.w_nodes(w, ns)) == Fs.euid(w) : U32}:
  match w:
    case Fs.World{a, b, c, d, e, f, g, h, i}:
      {==}

def EOKW(ps: M.Ps, +w: Fs.World) -> {eup(M.ok_w(ps, w)) == Fs.euid(w) : U32}:
  match ps:
    case M.Ps{o, fds}:
      {==}

def EFDN(ps: M.Ps, +i: Nat, +wr: Bool) -> {eup(M.fd_new(ps, i, wr)) == eu(ps) : U32}:
  match ps:
    case M.Ps{w, fds}:
      {==}

def EADD(+w: Fs.World, +d: Nat, +n: String, +i: Nat) -> {Fs.euid(M.addkid(w, d, n, i)) == Fs.euid(w) : U32}:
  +ns = Fs.nodes(w)
  EWN(w, M.nset(ns, d, M.n_addkid(M.nget(ns, d), Fs.now(w), Fs.Kid{n, i})))

def ERMK(+w: Fs.World, +d: Nat, +n: String) -> {Fs.euid(M.rmkid(w, d, n)) == Fs.euid(w) : U32}:
  +ns = Fs.nodes(w)
  EWN(w, M.nset(ns, d, M.n_rmkid(M.nget(ns, d), Fs.now(w), n)))

def EMKN(+w: Fs.World, +d: Nat, +n: String, +x: Fs.Node) -> {Fs.euid(M.mknode(w, d, n, x)) == Fs.euid(w) : U32}:
  +w1 = M.w_nodes(w, M.napp(Fs.nodes(w), [x]))
  Equal.trans(U32, Fs.euid(M.addkid(w1, d, n, M.nlen(Fs.nodes(w)))), Fs.euid(w1), Fs.euid(w),
    EADD(w1, d, n, M.nlen(Fs.nodes(w))), EWN(w, M.napp(Fs.nodes(w), [x])))

def EOPHIT(ps: M.Ps, fl: M.Fl, n: Fs.Node, +i: Nat) -> {eup(M.op_hit(ps, fl, n, i)) == eu(ps) : U32}:
  match ps, fl:
    case M.Ps{+w, +fds}, M.Fl{rd, wr, cr, ex, nf, dir}:
      match wr:
        case True{}:
          match ex:
            case True{}:
              match nf:
                case True{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                case False{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
            case False{}:
              match nf:
                case True{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                case False{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
        case False{}:
          match ex:
            case True{}:
              match nf:
                case True{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                case False{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
            case False{}:
              match nf:
                case True{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                case False{}:
                  match dir:
                    case True{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}
                    case False{}:
                      match n:
                        case Fs.NReg{m, x}:
                          {==}
                        case Fs.NDir{m, x}:
                          {==}
                        case Fs.NSym{m, x}:
                          {==}
                        case Fs.NFifo{m}:
                          {==}
                        case Fs.NDev{m, b, x, y}:
                          {==}
                        case Fs.NFree{}:
                          {==}

def EOPMISS.t(+ps: M.Ps, +wr: Bool, +d: Nat, +nm: String, +mode: U32) -> {eup(M.fd_new(M.ps_set(ps, M.mknode(M.ps_w(ps), d, nm, Fs.NReg{M.new_meta(M.ps_w(ps), mode), []})), M.nlen(Fs.nodes(M.ps_w(ps))), wr)) == eu(ps) : U32}:
  +w = M.ps_w(ps)
  +x = M.mknode(w, d, nm, Fs.NReg{M.new_meta(w, mode), []})
  +p1 = M.ps_set(ps, x)
  Equal.trans(U32, eup(M.fd_new(p1, M.nlen(Fs.nodes(w)), wr)), eu(p1), eu(ps),
    EFDN(p1, M.nlen(Fs.nodes(w)), wr),
    Equal.trans(U32, eup(M.ok_w(ps, x)), Fs.euid(x), eu(ps), EOKW(ps, x), EMKN(w, d, nm, Fs.NReg{M.new_meta(w, mode), []})))

def EOPMISS(+ps: M.Ps, fl: M.Fl, +d: Nat, +nm: String, +mode: U32) -> {eup(M.op_miss(ps, fl, d, nm, mode)) == eu(ps) : U32}:
  match fl:
    case M.Fl{rd, +wr, cr, ex, nf, dir}:
      match cr, dir:
        case True{}, False{}:
          EOPMISS.t(ps, wr, d, nm, mode)
        case True{}, True{}:
          {==}
        case False{}, True{}:
          {==}
        case False{}, False{}:
          {==}

def EOPRV(+ps: M.Ps, +fl: M.Fl, rv: M.Rv, +mode: U32) -> {eup(M.op_rv(ps, fl, rv, mode)) == eu(ps) : U32}:
  match rv:
    case M.VHit{d, n, +i}:
      EOPHIT(ps, fl, M.nget(Fs.nodes(M.ps_w(ps)), i), i)
    case M.VMiss{+d, +n}:
      EOPMISS(ps, fl, d, n, mode)
    case M.VErr{e}:
      {==}

def ENEWAT(rv: M.Rv, +ps: M.Ps, +n: Fs.Node) -> {eup(M.new_at(rv, ps, n)) == eu(ps) : U32}:
  match rv:
    case M.VHit{d, nm, i}:
      {==}
    case M.VMiss{+d, +nm}:
      Equal.trans(U32, eup(M.ok_w(ps, M.mknode(M.ps_w(ps), d, nm, n))), Fs.euid(M.mknode(M.ps_w(ps), d, nm, n)), eu(ps),
        EOKW(ps, M.mknode(M.ps_w(ps), d, nm, n)), EMKN(M.ps_w(ps), d, nm, n))
    case M.VErr{e}:
      {==}

def EMKNOD(denied: Bool, +rv: M.Rv, +ps: M.Ps, +n: Fs.Node) -> {eup(M.mknod_go(denied, rv, ps, n)) == eu(ps) : U32}:
  match denied:
    case True{}:
      {==}
    case False{}:
      ENEWAT(rv, ps, n)

def ERMOK(+ps: M.Ps, +d: Nat, +nm: String) -> {eup(M.ok_w(ps, M.rmkid(M.ps_w(ps), d, nm))) == eu(ps) : U32}:
  Equal.trans(U32, eup(M.ok_w(ps, M.rmkid(M.ps_w(ps), d, nm))), Fs.euid(M.rmkid(M.ps_w(ps), d, nm)), eu(ps),
    EOKW(ps, M.rmkid(M.ps_w(ps), d, nm)), ERMK(M.ps_w(ps), d, nm))

def EUNODE(rmdir: Bool, n: Fs.Node, +ps: M.Ps, +d: Nat, +nm: String) -> {eup(M.unl_node(rmdir, n, ps, d, nm)) == eu(ps) : U32}:
  match rmdir, n:
    case True{}, Fs.NDir{m, Nil{}}:
      ERMOK(ps, d, nm)
    case True{}, Fs.NDir{m, Con{k, ks}}:
      {==}
    case True{}, Fs.NReg{m, x}:
      {==}
    case True{}, Fs.NSym{m, x}:
      {==}
    case True{}, Fs.NFifo{m}:
      {==}
    case True{}, Fs.NDev{m, b, x, y}:
      {==}
    case True{}, Fs.NFree{}:
      {==}
    case False{}, Fs.NDir{m, ks}:
      {==}
    case False{}, Fs.NReg{m, x}:
      ERMOK(ps, d, nm)
    case False{}, Fs.NSym{m, x}:
      ERMOK(ps, d, nm)
    case False{}, Fs.NFifo{m}:
      ERMOK(ps, d, nm)
    case False{}, Fs.NDev{m, b, x, y}:
      ERMOK(ps, d, nm)
    case False{}, Fs.NFree{}:
      ERMOK(ps, d, nm)

def EUHIT(dots: Bool, +rmdir: Bool, +ps: M.Ps, +d: Nat, +nm: String, +i: Nat) -> {eup(M.unl_hit(dots, rmdir, ps, d, nm, i)) == eu(ps) : U32}:
  match dots:
    case True{}:
      {==}
    case False{}:
      EUNODE(rmdir, M.nget(Fs.nodes(M.ps_w(ps)), i), ps, d, nm)

def EUNL(rv: M.Rv, +rmdir: Bool, +ps: M.Ps) -> {eup(M.unl_rv(rv, rmdir, ps)) == eu(ps) : U32}:
  match rv:
    case M.VHit{+d, +nm, +i}:
      EUHIT(Bool.or(M.is_dot(nm), M.is_dotdot(nm)), rmdir, ps, d, nm, i)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def ELNEW(rv: M.Rv, +ps: M.Ps, +i: Nat) -> {eup(M.lnk_new(rv, ps, i)) == eu(ps) : U32}:
  match rv:
    case M.VHit{d, nm, x}:
      {==}
    case M.VMiss{+d, +nm}:
      Equal.trans(U32, eup(M.ok_w(ps, M.addkid(M.ps_w(ps), d, nm, i))), Fs.euid(M.addkid(M.ps_w(ps), d, nm, i)), eu(ps),
        EOKW(ps, M.addkid(M.ps_w(ps), d, nm, i)), EADD(M.ps_w(ps), d, nm, i))
    case M.VErr{e}:
      {==}

def ELOLD(isdir: Bool, +rv: M.Rv, +ps: M.Ps, +i: Nat) -> {eup(M.lnk_old(isdir, rv, ps, i)) == eu(ps) : U32}:
  match isdir:
    case True{}:
      {==}
    case False{}:
      ELNEW(rv, ps, i)

def ELNK(ov: M.Rv, +nv: M.Rv, +ps: M.Ps) -> {eup(M.lnk_rv(ov, nv, ps)) == eu(ps) : U32}:
  match ov:
    case M.VHit{d, nm, +i}:
      ELOLD(M.is_dir(M.nget(Fs.nodes(M.ps_w(ps)), i)), nv, ps, i)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def EWRFD(f: M.Fd, ps: M.Ps, +fd: Nat, +bs: List<&2, U32>) -> {eup(M.wr_fd(f, ps, fd, bs)) == eu(ps) : U32}:
  match f, ps:
    case M.FdOpen{+i, True{}, +off}, M.Ps{+w, fds}:
      +ns = Fs.nodes(w)
      EWN(w, M.nset(ns, i, M.wr_node(M.nget(ns, i), Fs.now(w), off, bs)))
    case M.FdOpen{i, False{}, off}, M.Ps{w, fds}:
      {==}
    case M.FdNone{}, M.Ps{w, fds}:
      {==}

def EWRITE(ps: M.Ps, +fd: Nat, +bs: List<&2, U32>) -> {eup(M.write(ps, fd, bs)) == eu(ps) : U32}:
  match ps:
    case M.Ps{+w, +fds}:
      EWRFD(M.fget(fds, fd), M.Ps{w, fds}, fd, bs)

def ECLOSE(ps: M.Ps, +fd: Nat) -> {eup(M.close(ps, fd)) == eu(ps) : U32}:
  match ps:
    case M.Ps{w, fds}:
      {==}

def EMETA(ps: M.Ps, +i: Nat, +chown: Bool, +uid: U32, +gid: U32, +chmod: Bool, +mode: U32, +mtime: U64.U64, +nsec: U32) -> {eup(M.meta_at(ps, i, chown, uid, gid, chmod, mode, mtime, nsec)) == eu(ps) : U32}:
  match ps:
    case M.Ps{+w, fds}:
      +ns = Fs.nodes(w)
      +n = M.nget(ns, i)
      +root = M.is_root(w)
      +cm = Bool.and(chmod, Bool.not(M.is_sym(n)))
      EWN(w, M.nset(ns, i, M.with_meta(n, M.meta_set(M.meta_of(n), root, chown, uid, gid, cm, mode, mtime, nsec))))

def EFMFD(f: M.Fd, +ps: M.Ps, +chown: Bool, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +nsec: U32) -> {eup(M.fm_fd(f, ps, chown, uid, gid, mode, mtime, nsec)) == eu(ps) : U32}:
  match f:
    case M.FdOpen{+i, wr, off}:
      EMETA(ps, i, chown, uid, gid, True{}, mode, mtime, nsec)
    case M.FdNone{}:
      {==}

def ELMRV(rv: M.Rv, +ps: M.Ps, +chown: Bool, +uid: U32, +gid: U32, +chmod: Bool, +mode: U32, +mtime: U64.U64, +nsec: U32) -> {eup(M.lm_rv(rv, ps, chown, uid, gid, chmod, mode, mtime, nsec)) == eu(ps) : U32}:
  match rv:
    case M.VHit{d, nm, +i}:
      EMETA(ps, i, chown, uid, gid, chmod, mode, mtime, nsec)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def EPR(+p: M.Pr) -> {eu(T.ma_ps(T.ma_pr(p))) == eup(p) : U32}:
  Equal.cong(M.Ps, U32, z => eu(z), T.ma_ps(T.ma_pr(p)), M.pr_ps(p), E.MPS(p))

def EPRT(+p: M.Pr, +ps: M.Ps, +h: {eup(p) == eu(ps) : U32}) -> {eu(T.ma_ps(T.ma_pr(p))) == eu(ps) : U32}:
  Equal.trans(U32, eu(T.ma_ps(T.ma_pr(p))), eup(p), eu(ps), EPR(p), h)

# every request answered by the model keeps euid
def EUQ(+ps: M.Ps, q: T.Rq) -> {eu(T.ma_ps(T.mans(ps, q))) == eu(ps) : U32}:
  match q:
    case T.QOpen{+d, +n, +fl, +md}:
      EPRT(M.openat(ps, d, n, fl, md), ps, EOPRV(ps, fl, M.at(ps, d, n, M.fl_follow(fl)), md))
    case T.QMkdir{+d, +n, +md}:
      EPRT(M.mkdirat(ps, d, n, md), ps, ENEWAT(M.at(ps, d, n, False{}), ps, Fs.NDir{M.new_meta(M.ps_w(ps), md), []}))
    case T.QUnlink{+d, +n, +rm}:
      EPRT(M.unlinkat(ps, d, n, rm), ps, EUNL(M.at(ps, d, n, False{}), rm, ps))
    case T.QSymlink{+t, +d, +n}:
      +w = M.ps_w(ps)
      EPRT(M.symlinkat(ps, t, d, n), ps, ENEWAT(M.at(ps, d, n, False{}), ps, Fs.NSym{Fs.Meta{511, Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, t}))
    case T.QLink{+od, +on, +d, +n}:
      EPRT(M.linkat(ps, od, on, d, n), ps, ELNK(M.at(ps, od, on, False{}), M.at(ps, d, n, False{}), ps))
    case T.QMknod{+d, +n, +k, +md, +x, +y}:
      +w = M.ps_w(ps)
      EPRT(M.mknodat(ps, d, n, k, md, x, y), ps, EMKNOD(Bool.and(M.nk_dev(k), Bool.not(M.is_root(w))), M.at(ps, d, n, False{}), ps, M.nk_node(k, M.new_meta(w, md), x, y)))
    case T.QWrite{+fd, +bs}:
      EPRT(M.write(ps, fd, bs), ps, EWRITE(ps, fd, bs))
    case T.QClose{+fd}:
      EPRT(M.close(ps, fd), ps, ECLOSE(ps, fd))
    case T.QFMeta{+fd, +ch, +u, +g, +md, +t, +x}:
      EPRT(M.fmeta(ps, fd, ch, u, g, md, t, x), ps, EFMFD(M.fget(M.ps_fds(ps), fd), ps, ch, u, g, md, t, x))
    case T.QLMeta{+d, +n, +ch, +u, +g, +cm, +md, +t, +x}:
      EPRT(M.lmetaat(ps, d, n, ch, u, g, cm, md, t, x), ps, ELMRV(M.at(ps, d, n, False{}), ps, ch, u, g, cm, md, t, x))
    case T.QWho{}:
      {==}
    case T.QUid{n}:
      {==}
    case T.QGid{n}:
      {==}
