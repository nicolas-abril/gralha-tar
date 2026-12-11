# tar_unprivileged's core: answered by the model from a world whose euid
# is not 0, the machine's trace has no chown and no device mknod (UNPRIV).
# No call changes euid (EUQ), so every QWho is answered "not root".
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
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
