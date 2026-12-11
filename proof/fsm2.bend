# fsm.bend's calls on a good single name in a directory the call can
# reach: what extraction's steps do when the name is missing (mkdirat,
# O_CREAT|O_EXCL open, unlink-first) or names a directory (O_DIRECTORY
# open).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr

# a directory argument that reaches d
def DCWD(+w: Fs.World, +fds: List<&2, M.Fd>) -> {M.dres(M.Ps{w, fds}, M.DCwd{}) == M.DOk{Fs.cwd(w)} : M.Dr}:
  {==}

def DFD.n(n: Fs.Node, +d: Nat, +h: {M.is_dir(n) == True{} : Bool}) -> {Bool.pick(M.Dr, M.is_dir(n), M.DOk{d}, M.DBad{M.ENotDir{}}) == M.DOk{d} : M.Dr}:
  Equal.cong(Bool, M.Dr, b => Bool.pick(M.Dr, b, M.DOk{d}, M.DBad{M.ENotDir{}}), M.is_dir(n), True{}, h)

def DFD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +d: Nat, +wr: Bool, +off: Nat, +hf: {M.fget(fds, fd) == M.FdOpen{d, wr, off} : M.Fd}, +h: {M.is_dir(M.nget(Fs.nodes(w), d)) == True{} : Bool}) -> {M.dres(M.Ps{w, fds}, M.DFd{fd}) == M.DOk{d} : M.Dr}:
  Equal.trans(M.Dr, M.dfd(M.fget(fds, fd), Fs.nodes(w)), M.dfd(M.FdOpen{d, wr, off}, Fs.nodes(w)), M.DOk{d},
    Equal.cong(M.Fd, M.Dr, f => M.dfd(f, Fs.nodes(w)), M.fget(fds, fd), M.FdOpen{d, wr, off}, hf),
    DFD.n(M.nget(Fs.nodes(w), d), d, h))

def AT(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +f: Bool, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}) -> {M.at(ps, D, c, f) == M.res(M.ps_w(ps), d, c, f) : M.Rv}:
  Equal.cong(M.Dr, M.Rv, r => M.dres_name(r, M.ps_w(ps), c, f), M.dres(ps, D), M.DOk{d}, hD)

def ATR(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}) -> {M.at(ps, D, c, False{}) == F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c), Fs.nodes(M.ps_w(ps))), d, c) : M.Rv}:
  Equal.trans(M.Rv, M.at(ps, D, c, False{}), M.res(M.ps_w(ps), d, c, False{}), F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c), Fs.nodes(M.ps_w(ps))), d, c),
    AT(ps, D, d, c, False{}, hD), F1.RES(M.ps_w(ps), d, c, hc))

# a missing name
def AT_MISS(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c) == None{} : Maybe<&2, Nat>}) -> {M.at(ps, D, c, False{}) == M.VMiss{d, c} : M.Rv}:
  +ns = Fs.nodes(M.ps_w(ps))
  Equal.trans(M.Rv, M.at(ps, D, c, False{}), F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns), d, c), M.VMiss{d, c},
    ATR(ps, D, d, c, hc, hD),
    Equal.cong(Maybe<&2, Nat>, M.Rv, m => F1.rv_lk(M.lk_find(m, ns), d, c), M.kfind(M.kids_of(M.nget(ns, d)), c), None{}, hk))

def LN(n: Fs.Node, +i: Nat, +d: Nat, +c: String, +h: {M.is_free(n) == False{} : Bool}) -> {F1.rv_lk(M.lk_node(n, i), d, c) == M.VHit{d, c, i} : M.Rv}:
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
      Arr.C1.Bool.clash.tf({F1.rv_lk(M.lk_node(Fs.NFree{}, i), d, c) == M.VHit{d, c, i} : M.Rv}, h)

# a name in the directory
def AT_HIT(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +i: Nat, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c) == Some{i} : Maybe<&2, Nat>}, +hn: {M.is_free(M.nget(Fs.nodes(M.ps_w(ps)), i)) == False{} : Bool}) -> {M.at(ps, D, c, False{}) == M.VHit{d, c, i} : M.Rv}:
  +ns = Fs.nodes(M.ps_w(ps))
  Equal.trans(M.Rv, M.at(ps, D, c, False{}), F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns), d, c), M.VHit{d, c, i},
    ATR(ps, D, d, c, hc, hD),
    Equal.trans(M.Rv, F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(ns, d)), c), ns), d, c), F1.rv_lk(M.lk_node(M.nget(ns, i), i), d, c), M.VHit{d, c, i},
      Equal.cong(Maybe<&2, Nat>, M.Rv, m => F1.rv_lk(M.lk_find(m, ns), d, c), M.kfind(M.kids_of(M.nget(ns, d)), c), Some{i}, hk),
      LN(M.nget(ns, i), i, d, c, hn)))

# The steps
# ---------

def MKDIR_MISS(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +mode: U32, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c) == None{} : Maybe<&2, Nat>}) -> {M.mkdirat(ps, D, c, mode) == M.ok_w(ps, M.mknode(M.ps_w(ps), d, c, Fs.NDir{M.new_meta(M.ps_w(ps), mode), []})) : M.Pr}:
  Equal.cong(M.Rv, M.Pr, r => M.new_at(r, ps, Fs.NDir{M.new_meta(M.ps_w(ps), mode), []}), M.at(ps, D, c, False{}), M.VMiss{d, c}, AT_MISS(ps, D, d, c, hc, hD, hk))

def CREAT_MISS(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +mode: U32, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c) == None{} : Maybe<&2, Nat>}) -> {M.openat(ps, D, c, M.fl_new(), mode) == M.fd_new(M.ps_set(ps, M.mknode(M.ps_w(ps), d, c, Fs.NReg{M.new_meta(M.ps_w(ps), mode), []})), M.nlen(Fs.nodes(M.ps_w(ps))), True{}) : M.Pr}:
  Equal.cong(M.Rv, M.Pr, r => M.op_rv(ps, M.fl_new(), r, mode), M.at(ps, D, c, False{}), M.VMiss{d, c}, AT_MISS(ps, D, d, c, hc, hD, hk))

def UNL_MISS(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c) == None{} : Maybe<&2, Nat>}) -> {M.unlink_first(ps, D, c) == ps : M.Ps}:
  Equal.cong(M.Rv, M.Ps, r => M.rm_first(M.unl_rv(r, False{}, ps), D, c), M.at(ps, D, c, False{}), M.VMiss{d, c}, AT_MISS(ps, D, d, c, hc, hD, hk))

def OPEN_DIR(+ps: M.Ps, +D: M.Dir, +d: Nat, +c: String, +i: Nat, +m: Fs.Meta, +ks: List<&2, Fs.Kid>, +hc: {M.cname_ok(c) == True{} : Bool}, +hD: {M.dres(ps, D) == M.DOk{d} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), d)), c) == Some{i} : Maybe<&2, Nat>}, +hn: {M.nget(Fs.nodes(M.ps_w(ps)), i) == Fs.NDir{m, ks} : Fs.Node}) -> {M.openat(ps, D, c, M.fl_dir(), 0) == M.fd_new(ps, i, False{}) : M.Pr}:
  +ns = Fs.nodes(M.ps_w(ps))
  +hf = Equal.cong(Fs.Node, Bool, n => M.is_free(n), M.nget(ns, i), Fs.NDir{m, ks}, hn)
  Equal.trans(M.Pr, M.op_rv(ps, M.fl_dir(), M.at(ps, D, c, False{}), 0), M.op_hit(ps, M.fl_dir(), M.nget(ns, i), i), M.fd_new(ps, i, False{}),
    Equal.cong(M.Rv, M.Pr, r => M.op_rv(ps, M.fl_dir(), r, 0), M.at(ps, D, c, False{}), M.VHit{d, c, i}, AT_HIT(ps, D, d, c, i, hc, hD, hk, hf)),
    Equal.cong(Fs.Node, M.Pr, n => M.op_hit(ps, M.fl_dir(), n, i), M.nget(ns, i), Fs.NDir{m, ks}, hn))
