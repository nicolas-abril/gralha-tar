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

# The run keeps euid and asks nothing privileged
# ----------------------------------------------

type Ju is Data:
  Ju{u: U32, ok: Bool}

def jst(k: T.Kst) -> Ju:
  match k:
    case T.Kst{T.OM{ps}, tr}:
      Ju{eu(ps), T.unpriv(tr)}
    case T.Kst{T.OA{as}, tr}:
      Ju{0, False{}}

def ju_u(j: Ju) -> U32:
  match j:
    case Ju{u, b}:
      u

def ju_ok(j: Ju) -> Bool:
  match j:
    case Ju{u, b}:
      b

def txk(x: T.Tx) -> T.Kst:
  match x:
    case T.Tx{k, dfs}:
      k

def JNO(-A: Type, +u: U32, +h: {Ju{0, False{}} == Ju{u, True{}} : Ju}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Ju, Bool, j => ju_ok(j), Ju{0, False{}}, Ju{u, True{}}, h))

def JASK(k: T.Kst, +q: T.Rq, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hq: {T.q_priv(q) == False{} : Bool}) -> {jst(T.ka_k(T.ask(k, q))) == Ju{u, True{}} : Ju}:
  match k:
    case T.Kst{T.OA{as}, tr}:
      JNO({jst(T.ka_k(T.ask(T.Kst{T.OA{as}, tr}, q))) == Ju{u, True{}} : Ju}, u, h)
    case T.Kst{T.OM{+ps}, +tr}:
      +b = Bool.and(Bool.not(T.q_priv(q)), T.unpriv(tr))
      Equal.trans(Ju, Ju{eu(T.ma_ps(T.mans(ps, q))), b}, Ju{eu(ps), b}, Ju{u, True{}},
        Equal.cong(U32, Ju, z => Ju{z, b}, eu(T.ma_ps(T.mans(ps, q))), eu(ps), EUQ(ps, q)),
        Equal.trans(Ju, Ju{eu(ps), b}, Ju{eu(ps), T.unpriv(tr)}, Ju{u, True{}},
          Equal.cong(Bool, Ju, c => Ju{eu(ps), Bool.and(Bool.not(c), T.unpriv(tr))}, T.q_priv(q), False{}, hq),
          h))

def JWHO(k: T.Kst, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {T.a_root(S.ka_a(T.ask(k, T.QWho{}))) == False{} : Bool}:
  match k:
    case T.Kst{T.OA{as}, tr}:
      JNO({T.a_root(S.ka_a(T.ask(T.Kst{T.OA{as}, tr}, T.QWho{}))) == False{} : Bool}, u, h)
    case T.Kst{T.OM{+ps}, +tr}:
      Equal.trans(Bool, U32.is_eq(eu(ps), 0), U32.is_eq(u, 0), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 0), eu(ps), u, Equal.cong(Ju, U32, j => ju_u(j), Ju{eu(ps), T.unpriv(tr)}, Ju{u, True{}}, h)),
        hu)

def JCLOSE(+k: T.Kst, d: M.Dir, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(T.kclose_dir(k, d)) == Ju{u, True{}} : Ju}:
  match d:
    case M.DCwd{}:
      h
    case M.DFd{+fd}:
      JASK(k, T.QClose{fd}, u, h, {==})

def JCHR_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_re_r(r, k, d))) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{fd}:
      JCLOSE(k, d, u, h)
    case M.RErr{e}:
      JCLOSE(k, d, u, h)

def JCHR(x: T.Kan, +d: M.Dir, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_re(x, d))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JCHR_R(T.a_rs(a), k, d, u, h)

def JCHM_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_mk_r(r, k, d, c))) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{v}:
      JCHR(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), d, u, JASK(k, T.QOpen{d, c, M.fl_dir(), 0}, u, h, {==}))
    case M.RErr{e}:
      JCLOSE(k, d, u, h)

def JCHM(x: T.Kan, +d: M.Dir, +c: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_mk(x, d, c))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JCHM_R(T.a_rs(a), k, d, c, u, h)

def JCHO_E(e: M.Er, mk: Bool, +k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_open_r(M.RErr{e}, k, mk, d, c))) == Ju{u, True{}} : Ju}:
  match e, mk:
    case M.ENoEnt{}, True{}:
      JCHM(T.ask(k, T.QMkdir{d, c, 511}), d, c, u, JASK(k, T.QMkdir{d, c, 511}, u, h, {==}))
    case M.ENoEnt{}, False{}:
      JCLOSE(k, d, u, h)
    case M.EExist{}, True{}:
      JCLOSE(k, d, u, h)
    case M.EExist{}, False{}:
      JCLOSE(k, d, u, h)
    case M.ENotDir{}, True{}:
      JCLOSE(k, d, u, h)
    case M.ENotDir{}, False{}:
      JCLOSE(k, d, u, h)
    case M.ENotEmpty{}, True{}:
      JCLOSE(k, d, u, h)
    case M.ENotEmpty{}, False{}:
      JCLOSE(k, d, u, h)
    case M.EIsDir{}, True{}:
      JCLOSE(k, d, u, h)
    case M.EIsDir{}, False{}:
      JCLOSE(k, d, u, h)
    case M.EOther{}, True{}:
      JCLOSE(k, d, u, h)
    case M.EOther{}, False{}:
      JCLOSE(k, d, u, h)

def JCHO_R(r: M.Rs, mk: Bool, +k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_open_r(r, k, mk, d, c))) == Ju{u, True{}} : Ju}:
  match r, mk:
    case M.ROk{fd}, True{}:
      JCLOSE(k, d, u, h)
    case M.ROk{fd}, False{}:
      JCLOSE(k, d, u, h)
    case M.RErr{+e}, +m:
      JCHO_E(e, m, k, d, c, u, h)

def JCHO(x: T.Kan, +mk: Bool, +d: M.Dir, +c: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tch_open(x, mk, d, c))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JCHO_R(T.a_rs(a), mk, k, d, c, u, h)

def JCH(cs: List<&2, String>, t: T.Tch, +mk: Bool, +u: U32, +h: {jst(S.tch_k(t)) == Ju{u, True{}} : Ju}) -> {jst(S.tch_k(T.tchain(cs, t, mk))) == Ju{u, True{}} : Ju}:
  match cs, t:
    case Nil{}, T.TOk{k, d}:
      h
    case Nil{}, T.TBad{k}:
      h
    case Con{+c, +rest}, T.TOk{+k, +d}:
      +q = {T.QOpen{d, c, M.fl_dir(), 0} : T.Rq}
      JCH(rest, T.tch_open(T.ask(k, q), mk, d, c), mk, u, JCHO(T.ask(k, q), mk, d, c, u, JASK(k, q, u, h, {==})))
    case Con{c, rest}, T.TBad{k}:
      h

def JFM3(x: T.Kan, +root: Bool, +uid: U32, +fd: Nat, +m: Fs.Meta, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {root == False{} : Bool}) -> {jst(T.tfm3(x, root, uid, fd, m)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      +q = {T.QFMeta{fd, root, uid, M.own_id(T.a_id(a), M.m_gid(m)), M.m_mode(m), M.m_mtime(m), M.m_ns(m)} : T.Rq}
      JASK(T.ka_k(T.ask(k, q)), T.QClose{fd}, u, JASK(k, q, u, h, hr), {==})

def JFM2(x: T.Kan, +root: Bool, +fd: Nat, +m: Fs.Meta, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {root == False{} : Bool}) -> {jst(T.tfm2(x, root, fd, m, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JFM3(T.ask(k, T.QGid{gn}), root, M.own_id(T.a_id(a), M.m_uid(m)), fd, m, u, JASK(k, T.QGid{gn}, u, h, {==}), hr)

def JFM1(x: T.Kan, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {T.a_root(S.ka_a(x)) == False{} : Bool}) -> {jst(T.tfm1(x, fd, m, un, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JFM2(T.ask(k, T.QUid{un}), T.a_root(a), fd, m, gn, u, JASK(k, T.QUid{un}, u, h, {==}), hr)

def JFMX(+k: T.Kst, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tfmeta_x(k, fd, m, un, gn)) == Ju{u, True{}} : Ju}:
  JFM1(T.ask(k, T.QWho{}), fd, m, un, gn, u, JASK(k, T.QWho{}, u, h, {==}), JWHO(k, u, h, hu))

def JLM3(x: T.Kan, +root: Bool, +uid: U32, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {root == False{} : Bool}) -> {jst(T.tlm3(x, root, uid, d, c, chmod, m)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JASK(k, T.QLMeta{d, c, root, uid, M.own_id(T.a_id(a), M.m_gid(m)), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m)}, u, h, hr)

def JLM2(x: T.Kan, +root: Bool, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {root == False{} : Bool}) -> {jst(T.tlm2(x, root, d, c, chmod, m, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JLM3(T.ask(k, T.QGid{gn}), root, M.own_id(T.a_id(a), M.m_uid(m)), d, c, chmod, m, u, JASK(k, T.QGid{gn}, u, h, {==}), hr)

def JLM1(x: T.Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {T.a_root(S.ka_a(x)) == False{} : Bool}) -> {jst(T.tlm1(x, d, c, chmod, m, un, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JLM2(T.ask(k, T.QUid{un}), T.a_root(a), d, c, chmod, m, gn, u, JASK(k, T.QUid{un}, u, h, {==}), hr)

def JLMR(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tlmeta_r(r, k, d, c, chmod, m, un, gn)) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{v}:
      JLM1(T.ask(k, T.QWho{}), d, c, chmod, m, un, gn, u, JASK(k, T.QWho{}, u, h, {==}), JWHO(k, u, h, hu))
    case M.RErr{e}:
      h

def JLMX(x: T.Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tlmeta_x(x, d, c, chmod, m, un, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JLMR(T.a_rs(a), k, d, c, chmod, m, un, gn, u, h, hu)

def JTRM_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(T.trm_r(r, k, d, c)) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{v}:
      h
    case M.RErr{M.ENoEnt{}}:
      h
    case M.RErr{M.EExist{}}:
      h
    case M.RErr{M.ENotDir{}}:
      h
    case M.RErr{M.ENotEmpty{}}:
      h
    case M.RErr{M.EIsDir{}}:
      JASK(k, T.QUnlink{d, c, True{}}, u, h, {==})
    case M.RErr{M.EOther{}}:
      h

def JTRM(x: T.Kan, +d: M.Dir, +c: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(T.trm_first(x, d, c)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JTRM_R(T.a_rs(a), k, d, c, u, h)

def JUNF(+k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(T.tunlink_first(k, d, c)) == Ju{u, True{}} : Ju}:
  JTRM(T.ask(k, T.QUnlink{d, c, False{}}), d, c, u, JASK(k, T.QUnlink{d, c, False{}}, u, h, {==}))

def JTREG_R(r: M.Rs, +k: T.Kst, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.treg_r(r, k, data, m, un, gn)) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{+fd}:
      JFMX(T.ka_k(T.ask(k, T.QWrite{fd, data})), fd, m, un, gn, u, JASK(k, T.QWrite{fd, data}, u, h, {==}), hu)
    case M.RErr{e}:
      h

def JTREG(x: T.Kan, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.treg(x, data, m, un, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JTREG_R(T.a_rs(a), k, data, m, un, gn, u, h, hu)

def JTDEV_R(root: Bool, +k: T.Kst, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hr: {root == False{} : Bool}) -> {jst(T.tdev_r(root, k, d, c, nk, m, maj, min, un, gn)) == Ju{u, True{}} : Ju}:
  match root:
    case True{}:
      Arr.C1.Bool.clash.tf({jst(T.tdev_r(True{}, k, d, c, nk, m, maj, min, un, gn)) == Ju{u, True{}} : Ju}, hr)
    case False{}:
      h

def JTDEV(x: T.Kan, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hr: {T.a_root(S.ka_a(x)) == False{} : Bool}) -> {jst(T.tdev(x, d, c, nk, m, maj, min, un, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JTDEV_R(T.a_root(a), k, d, c, nk, m, maj, min, un, gn, u, h, hr)

def JLINK_CH(t: T.Tch, +tc: String, +d: M.Dir, +c: String, +u: U32, +h: {jst(S.tch_k(t)) == Ju{u, True{}} : Ju}) -> {jst(T.tlink_ch(t, tc, d, c)) == Ju{u, True{}} : Ju}:
  match t:
    case T.TOk{+k, +td}:
      JCLOSE(T.ka_k(T.ask(k, T.QLink{td, tc, d, c})), td, u, JASK(k, T.QLink{td, tc, d, c}, u, h, {==}))
    case T.TBad{k}:
      h

def JLINK_S(same: Bool, +tcs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(T.tlink_s(same, tcs, k, d, c)) == Ju{u, True{}} : Ju}:
  match same:
    case True{}:
      h
    case False{}:
      +t0 = {T.TOk{T.tunlink_first(k, d, c), M.DCwd{}} : T.Tch}
      JLINK_CH(T.tchain(M.sinit(tcs), t0, False{}), M.slast(tcs), d, c, u, JCH(M.sinit(tcs), t0, False{}, u, JUNF(k, d, c, u, h)))

def JLINK_T(t: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(T.tlink_t(t, cs, k, d, c)) == Ju{u, True{}} : Ju}:
  match t:
    case None{}:
      h
    case Some{+tcs}:
      JLINK_S(M.seq(tcs, cs), tcs, k, d, c, u, h)

def JFILE(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +un: String, +gn: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tfile(e, cs, k, d, c, un, gn)) == Ju{u, True{}} : Ju}:
  match e:
    case Fs.EReg{+m, +data}:
      +v = T.tunlink_first(k, d, c)
      +q = {T.QOpen{d, c, M.fl_new(), 384} : T.Rq}
      JTREG(T.ask(v, q), data, m, un, gn, u, JASK(v, q, u, JUNF(k, d, c, u, h), {==}), hu)
    case Fs.ESym{+m, +t}:
      +v = T.tunlink_first(k, d, c)
      +q = {T.QSymlink{t, d, c} : T.Rq}
      JLMX(T.ask(v, q), d, c, False{}, m, un, gn, u, JASK(v, q, u, JUNF(k, d, c, u, h), {==}), hu)
    case Fs.EFifo{+m}:
      +v = T.tunlink_first(k, d, c)
      +q = {T.QMknod{d, c, M.NkFifo{}, 384, 0, 0} : T.Rq}
      JLMX(T.ask(v, q), d, c, True{}, m, un, gn, u, JASK(v, q, u, JUNF(k, d, c, u, h), {==}), hu)
    case Fs.EDev{+m, +b, +x, +y}:
      JTDEV(T.ask(k, T.QWho{}), d, c, M.blk_nk(b), m, x, y, un, gn, u, JASK(k, T.QWho{}, u, h, {==}), JWHO(k, u, h, hu))
    case Fs.ELink{+to}:
      JLINK_T(T.tclean(to), cs, k, d, c, u, h)
    case Fs.EDir{m}:
      h

def JDM2_R(r: M.Rs, +k: T.Kst, +df: M.Df, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tdir_mk2_r(r, k, df, dfs))) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{v}:
      h
    case M.RErr{e}:
      h

def JDM2(x: T.Kan, +df: M.Df, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tdir_mk2(x, df, dfs))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JDM2_R(T.a_rs(a), k, df, dfs, u, h)

def JDEX_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tdir_ex_r(r, k, d, c, df, dfs))) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{+fd}:
      JASK(k, T.QClose{fd}, u, h, {==})
    case M.RErr{e}:
      +v = T.tunlink_first(k, d, c)
      JDM2(T.ask(v, T.QMkdir{d, c, 448}), df, dfs, u, JASK(v, T.QMkdir{d, c, 448}, u, JUNF(k, d, c, u, h), {==}))

def JDEX(x: T.Kan, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tdir_ex(x, d, c, df, dfs))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JDEX_R(T.a_rs(a), k, d, c, df, dfs, u, h)

def JDMK_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tdir_mk_r(r, k, d, c, df, dfs))) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{v}:
      h
    case M.RErr{M.EExist{}}:
      JDEX(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), d, c, df, dfs, u, JASK(k, T.QOpen{d, c, M.fl_dir(), 0}, u, h, {==}))
    case M.RErr{M.ENoEnt{}}:
      h
    case M.RErr{M.ENotDir{}}:
      h
    case M.RErr{M.ENotEmpty{}}:
      h
    case M.RErr{M.EIsDir{}}:
      h
    case M.RErr{M.EOther{}}:
      h

def JDMK(x: T.Kan, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tdir_mk(x, d, c, df, dfs))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JDMK_R(T.a_rs(a), k, d, c, df, dfs, u, h)

def JLAST(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +un: String, +gn: String, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(txk(T.tlast(e, cs, k, d, un, gn, dfs))) == Ju{u, True{}} : Ju}:
  match e:
    case Fs.EDir{+m}:
      +q = {T.QMkdir{d, M.slast(cs), 448} : T.Rq}
      JDMK(T.ask(k, q), d, M.slast(cs), M.Df{cs, m, un, gn}, dfs, u, JASK(k, q, u, h, {==}))
    case Fs.EReg{+m, +data}:
      JFILE(Fs.EReg{m, data}, cs, k, d, M.slast(cs), un, gn, u, h, hu)
    case Fs.ESym{+m, +t}:
      JFILE(Fs.ESym{m, t}, cs, k, d, M.slast(cs), un, gn, u, h, hu)
    case Fs.EFifo{+m}:
      JFILE(Fs.EFifo{m}, cs, k, d, M.slast(cs), un, gn, u, h, hu)
    case Fs.EDev{+m, +b, +x, +y}:
      JFILE(Fs.EDev{m, b, x, y}, cs, k, d, M.slast(cs), un, gn, u, h, hu)
    case Fs.ELink{+to}:
      JFILE(Fs.ELink{to}, cs, k, d, M.slast(cs), un, gn, u, h, hu)

def JXCLOSE(x: T.Tx, +d: M.Dir, +u: U32, +h: {jst(txk(x)) == Ju{u, True{}} : Ju}) -> {jst(txk(T.tx_close(x, d))) == Ju{u, True{}} : Ju}:
  match x:
    case T.Tx{+k, dfs}:
      JCLOSE(k, d, u, h)

def JXCH(t: T.Tch, +e: Fs.EKind, +cs: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(S.tch_k(t)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(txk(T.tx_ch(t, e, cs, un, gn, dfs))) == Ju{u, True{}} : Ju}:
  match t:
    case T.TOk{+k, +d}:
      JXCLOSE(T.tlast(e, cs, k, d, un, gn, dfs), d, u, JLAST(e, cs, k, d, un, gn, dfs, u, h, hu))
    case T.TBad{k}:
      h

def JXCL(m: Maybe<&2, List<&2, String>>, +e: Fs.EKind, +un: String, +gn: String, +k: T.Kst, +dfs: List<&2, M.Df>, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(txk(T.tx_clean(m, e, un, gn, k, dfs))) == Ju{u, True{}} : Ju}:
  match m:
    case None{}:
      h
    case Some{+cs}:
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      JXCH(T.tchain(M.sinit(cs), t0, True{}), e, cs, un, gn, dfs, u, JCH(M.sinit(cs), t0, True{}, u, h), hu)

def JXENT(x: Fs.Xe, st: T.Tx, +u: U32, +h: {jst(txk(st)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(txk(T.tx_ent(x, st))) == Ju{u, True{}} : Ju}:
  match x, st:
    case Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, T.Tx{+k, +dfs}:
      JXCL(T.tclean(p), e, un, gn, k, dfs, u, h, hu)

def JXALL(xs: List<&2, Fs.Xe>, +st: T.Tx, +u: U32, +h: {jst(txk(st)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(txk(T.tx_all(xs, st))) == Ju{u, True{}} : Ju}:
  match xs:
    case Nil{}:
      h
    case Con{+x, t}:
      JXALL(t, T.tx_ent(x, st), u, JXENT(x, st, u, h, hu), hu)

def JFIN_R(r: M.Rs, +k: T.Kst, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tfin_r(r, k, m, un, gn)) == Ju{u, True{}} : Ju}:
  match r:
    case M.ROk{+fd}:
      JFMX(k, fd, m, un, gn, u, h, hu)
    case M.RErr{e}:
      h

def JFIN_OPEN(x: T.Kan, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(T.ka_k(x)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tfin_open(x, m, un, gn)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Kan{+k, +a}:
      JFIN_R(T.a_rs(a), k, m, un, gn, u, h, hu)

def JFIN_CH(t: T.Tch, +c: String, +m: Fs.Meta, +un: String, +gn: String, +u: U32, +h: {jst(S.tch_k(t)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tfin_ch(t, c, m, un, gn)) == Ju{u, True{}} : Ju}:
  match t:
    case T.TOk{+k, +d}:
      +q = {T.QOpen{d, c, M.fl_dir(), 0} : T.Rq}
      JCLOSE(T.tfin_open(T.ask(k, q), m, un, gn), d, u, JFIN_OPEN(T.ask(k, q), m, un, gn, u, JASK(k, q, u, h, {==}), hu))
    case T.TBad{k}:
      h

def JXFIN(dfs: List<&2, M.Df>, +k: T.Kst, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.tx_fin(dfs, k)) == Ju{u, True{}} : Ju}:
  match dfs:
    case Nil{}:
      h
    case Con{M.Df{+cs, +m, +un, +gn}, +t}:
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      +ch = T.tchain(M.sinit(cs), t0, False{})
      JXFIN(t, T.tfin_ch(ch, M.slast(cs), m, un, gn), u, JFIN_CH(ch, M.slast(cs), m, un, gn, u, JCH(M.sinit(cs), t0, False{}, u, h), hu), hu)

def JXSFIN(x: T.Tx, +u: U32, +h: {jst(txk(x)) == Ju{u, True{}} : Ju}, +hu: {U32.is_eq(u, 0) == False{} : Bool}) -> {jst(T.txs_fin(x)) == Ju{u, True{}} : Ju}:
  match x:
    case T.Tx{+k, +dfs}:
      JXFIN(dfs, k, u, h, hu)

def JTR(k: T.Kst, +u: U32, +h: {jst(k) == Ju{u, True{}} : Ju}) -> {T.unpriv(T.k_tr(k)) == True{} : Bool}:
  match k:
    case T.Kst{T.OA{as}, tr}:
      JNO({T.unpriv(T.k_tr(T.Kst{T.OA{as}, tr})) == True{} : Bool}, u, h)
    case T.Kst{T.OM{+ps}, +tr}:
      Equal.cong(Ju, Bool, j => ju_ok(j), Ju{eu(ps), T.unpriv(tr)}, Ju{u, True{}}, h)

# tar_unprivileged's core: answered by the model from a world whose euid is
# not 0, any entries: no chown, no device
def UNPRIV(+xs: List<&2, Fs.Xe>, +w: Fs.World, +hu: {U32.is_eq(Fs.euid(w), 0) == False{} : Bool}) -> {T.unpriv(T.fs_apply_trw(xs, w)) == True{} : Bool}:
  +st = {T.Tx{T.Kst{T.OM{M.Ps{w, []}}, []}, []} : T.Tx}
  +u = Fs.euid(w)
  JTR(T.fs_run(xs, T.OM{M.Ps{w, []}}), u, JXSFIN(T.tx_all(xs, st), u, JXALL(xs, st, u, {==}, hu), hu))
