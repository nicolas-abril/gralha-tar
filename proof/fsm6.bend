# fsm.bend's extraction, per entry and per deferred directory: an entry
# whose cleaned name's directory is reached through existing directories
# (ENT: x_ent is x_last there, whatever kind; one corollary per kind),
# and a deferred directory's metadata set at the end (FIN1).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# The extraction state
# --------------------

def xps(x: M.Xs) -> M.Ps:
  match x:
    case M.Xs{ps, dfs}:
      ps

def xdf(x: M.Xs) -> List<&2, M.Df>:
  match x:
    case M.Xs{ps, dfs}:
      dfs

def xw(+x: M.Xs) -> Fs.World:
  M.ps_w(xps(x))

def XS_ETA(x: M.Xs) -> {x == M.Xs{xps(x), xdf(x)} : M.Xs}:
  match x:
    case M.Xs{ps, dfs}:
      {==}

def PS_ETA(ps: M.Ps) -> {ps == M.Ps{M.ps_w(ps), M.ps_fds(ps)} : M.Ps}:
  match ps:
    case M.Ps{w, fds}:
      {==}

def XCL_W(x: M.Xs, +d: M.Dir) -> {xw(M.x_close(x, d)) == xw(x) : Fs.World}:
  match x:
    case M.Xs{ps, dfs}:
      F5.PSW_CLD(ps, d)

def XCL_D(x: M.Xs, +d: M.Dir) -> {xdf(M.x_close(x, d)) == xdf(x) : List<&2, M.Df>}:
  match x:
    case M.Xs{ps, dfs}:
      {==}

# what an entry's step gives: its world and deferred list
def XR(+x: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>) -> Type:
  Sigma<&1, &1, {xw(x) == W : Fs.World}, h => {xdf(x) == dfs : List<&2, M.Df>}>

def XR_EQ(-x: M.Xs, -y: M.Xs, +W: Fs.World, +dfs: List<&2, M.Df>, +e: {x == y : M.Xs}, r: XR(y, W, dfs)) -> XR(x, W, dfs):
  match r:
    case (+hw, +hd):
      (Equal.trans(Fs.World, xw(x), xw(y), W, Equal.cong(M.Xs, Fs.World, z => xw(z), x, y, e), hw),
       Equal.trans(List<&2, M.Df>, xdf(x), xdf(y), dfs, Equal.cong(M.Xs, List<&2, M.Df>, z => xdf(z), x, y, e), hd))

def XR_CL(+x: M.Xs, +d: M.Dir, +W: Fs.World, +dfs: List<&2, M.Df>, r: XR(x, W, dfs)) -> XR(M.x_close(x, d), W, dfs):
  match r:
    case (+hw, +hd):
      (Equal.trans(Fs.World, xw(M.x_close(x, d)), xw(x), W, XCL_W(x, d), hw),
       Equal.trans(List<&2, M.Df>, xdf(M.x_close(x, d)), xdf(x), dfs, XCL_D(x, d), hd))

# An entry
# --------

def ENT.k(+k: Fs.EKind, +cs: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +d: Nat, +W: Fs.World, +dfs2: List<&2, M.Df>,
    f: @+fds2: List<&2, M.Fd> -> @+D2: M.Dir -> @+hd: {M.dres(M.Ps{w, fds2}, D2) == M.DOk{d} : M.Dr} -> XR(M.x_last(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs), W, dfs2),
    r: F3.CR(M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, True{}), w, fds, d, M.flen(fds)))
    -> XR(M.x_ch(M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, True{}), k, cs, un, gn, dfs), W, dfs2):
  match r:
    case (+fds2, r1):
      match r1:
        case (+D2, r2):
          match r2:
            case (+he, r3):
              match r3:
                case (+hd, fr):
                  XR_EQ(M.x_ch(M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, True{}), k, cs, un, gn, dfs), M.x_close(M.x_last(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs), D2), W, dfs2,
                    Equal.cong(M.Ch, M.Xs, z => M.x_ch(z, k, cs, un, gn, dfs), M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, True{}), M.ChOk{M.Ps{w, fds2}, D2}, he),
                    XR_CL(M.x_last(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs), D2, W, dfs2, f(fds2, D2, hd)))

# ENT: an entry named p (cleaned: cs), its directory reached from the cwd
# through existing directories: the last component's step there
def ENT(+p: String, +k: Fs.EKind, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +W: Fs.World, +dfs2: List<&2, M.Df>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    f: @+fds2: List<&2, M.Fd> -> @+D2: M.Dir -> @+hd: {M.dres(M.Ps{w, fds2}, D2) == M.DOk{d} : M.Dr} -> XR(M.x_last(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs), W, dfs2))
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, k}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), W, dfs2):
  +N = M.flen(fds)
  XR_EQ(M.x_ent(Fs.Xe{Fs.Ent{p, k}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), M.x_ch(M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, True{}), k, cs, un, gn, dfs), W, dfs2,
    Equal.cong(Maybe<&2, List<&2, String>>, M.Xs, z => M.x_clean(z, k, un, gn, M.Ps{w, fds}, dfs), M.clean(p), Some{cs}, hp),
    ENT.k(k, cs, w, fds, un, gn, dfs, d, W, dfs2, f, F3.CHAIN(M.sinit(cs), w, fds, M.DCwd{}, Fs.cwd(w), d, True{}, N, {==}, F3.NLT_REFL(N), {==}, hc)))

# a file kind's last step: the world x_file gives
def XF(+k: Fs.EKind, +cs: List<&2, String>, +ps: M.Ps, +D: M.Dir, +un: String, +gn: String, +dfs: List<&2, M.Df>, +W: Fs.World, +h: {M.ps_w(M.x_file(k, cs, ps, D, M.slast(cs), un, gn)) == W : Fs.World}) -> XR(M.Xs{M.x_file(k, cs, ps, D, M.slast(cs), un, gn), dfs}, W, dfs):
  (h, {==})

# Per kind (c = slast(cs) missing in d, a good name)
# --------------------------------------------------

def ENT_DIR(+p: String, +m: Fs.Meta, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDir{m}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), Fs.NDir{M.new_meta(w, 448), []}), M.Df{cs, m, un, gn} <> dfs):
  +c = M.slast(cs)
  +W = F4.mk(w, d, c, Fs.NDir{M.new_meta(w, 448), []})
  +dfs2 = {M.Df{cs, m, un, gn} <> dfs : List<&2, M.Df>}
  ENT(p, Fs.EDir{m}, un, gn, w, fds, dfs, cs, d, W, dfs2, hp, hc,
    +fds2 => +D2 => +hd => XR_EQ(M.x_last(Fs.EDir{m}, cs, M.Ps{w, fds2}, D2, un, gn, dfs), M.Xs{M.Ps{W, fds2}, dfs2}, W, dfs2,
      F4.EDIR(w, fds2, D2, d, c, cs, m, un, gn, dfs, dm, dks, hd, hdn, hk, hcn, {==}), ({==}, {==})))

def ENT_REG(+p: String, +m: Fs.Meta, +data: List<&2, U32>, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EReg{m, data}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data}), dfs):
  +c = M.slast(cs)
  +k = {Fs.EReg{m, data} : Fs.EKind}
  +W = F4.mk(w, d, c, Fs.NReg{F4.xm(w, m, un, gn, True{}, M.new_meta(w, 384)), data})
  ENT(p, k, un, gn, w, fds, dfs, cs, d, W, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, W, F4.EREG(w, fds2, D2, d, c, cs, m, data, un, gn, dm, dks, hd, hdn, hk, hcn)))

def ENT_SYM(+p: String, +m: Fs.Meta, +tg: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ESym{m, tg}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), F5.lmn(w, F5.sym_node(w, tg), False{}, m, un, gn)), dfs):
  +c = M.slast(cs)
  +k = {Fs.ESym{m, tg} : Fs.EKind}
  +W = F4.mk(w, d, c, F5.lmn(w, F5.sym_node(w, tg), False{}, m, un, gn))
  ENT(p, k, un, gn, w, fds, dfs, cs, d, W, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, W, F5.ESYM(w, fds2, D2, d, c, cs, m, tg, un, gn, dm, dks, hd, hdn, hk, hcn)))

def ENT_FIFO(+p: String, +m: Fs.Meta, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EFifo{m}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), F5.lmn(w, Fs.NFifo{M.new_meta(w, 384)}, True{}, m, un, gn)), dfs):
  +c = M.slast(cs)
  +k = {Fs.EFifo{m} : Fs.EKind}
  +W = F4.mk(w, d, c, F5.lmn(w, Fs.NFifo{M.new_meta(w, 384)}, True{}, m, un, gn))
  ENT(p, k, un, gn, w, fds, dfs, cs, d, W, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, W, F5.EFIFO(w, fds2, D2, d, c, cs, m, un, gn, dm, dks, hd, hdn, hk, hcn)))

def ENT_DEV_R(+p: String, +m: Fs.Meta, +b: Bool, +x: U32, +y: U32, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hr: {M.is_root(w) == True{} : Bool},
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDev{m, b, x, y}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), F4.mk(w, d, M.slast(cs), F5.lmn(w, Fs.NDev{M.new_meta(w, 384), b, x, y}, True{}, m, un, gn)), dfs):
  +c = M.slast(cs)
  +k = {Fs.EDev{m, b, x, y} : Fs.EKind}
  +W = F4.mk(w, d, c, F5.lmn(w, Fs.NDev{M.new_meta(w, 384), b, x, y}, True{}, m, un, gn))
  ENT(p, k, un, gn, w, fds, dfs, cs, d, W, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, W, F5.EDEV_R(w, fds2, D2, d, c, cs, m, b, x, y, un, gn, dm, dks, hr, hd, hdn, hk, hcn)))

# a device not as root: nothing (its directory chain still walked)
def ENT_DEV_U(+p: String, +m: Fs.Meta, +b: Bool, +x: U32, +y: U32, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +hr: {M.is_root(w) == False{} : Bool},
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d))
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.EDev{m, b, x, y}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), w, dfs):
  +k = {Fs.EDev{m, b, x, y} : Fs.EKind}
  ENT(p, k, un, gn, w, fds, dfs, cs, d, w, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, w, F5.EDEV_U(w, fds2, D2, M.slast(cs), cs, m, b, x, y, un, gn, hr)))

def ENT_LINK(+p: String, +to: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +tcs: List<&2, String>, +td: Nat, +j: Nat, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool},
    +htn: {M.nget(Fs.nodes(w), td) == Fs.NDir{tm, tks} : Fs.Node}, +htk: {M.kfind(tks, M.slast(tcs)) == Some{j} : Maybe<&2, Nat>}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    +hjd: {M.is_dir(M.nget(Fs.nodes(w), j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(Fs.nodes(w), j)) == False{} : Bool},
    hpt: F3.CP(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w), td))
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), M.addkid(w, d, M.slast(cs), j), dfs):
  +c = M.slast(cs)
  +k = {Fs.ELink{to} : Fs.EKind}
  +W = M.addkid(w, d, c, j)
  ENT(p, k, un, gn, w, fds, dfs, cs, d, W, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, W, F5.ELINK(w, fds2, to, tcs, cs, D2, d, c, dm, dks, un, gn, td, M.slast(tcs), j, tm, tks, hd, hdn, hk, hcn, hto, hne, hpt, {==}, htn, htk, htc, hjd, hjf)))

def ENT_LINK_M(+p: String, +to: String, +un: String, +gn: String, +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +cs: List<&2, String>, +d: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +tcs: List<&2, String>, +td: Nat, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>,
    +hp: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, hc: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), d),
    +hdn: {M.nget(Fs.nodes(w), d) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    +hto: {M.clean(to) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool},
    +htn: {M.nget(Fs.nodes(w), td) == Fs.NDir{tm, tks} : Fs.Node}, +htk: {M.kfind(tks, M.slast(tcs)) == None{} : Maybe<&2, Nat>}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},
    hpt: F3.CP(M.sinit(tcs), Fs.nodes(w), Fs.cwd(w), td))
    -> XR(M.x_ent(Fs.Xe{Fs.Ent{p, Fs.ELink{to}}, un, gn}, M.Xs{M.Ps{w, fds}, dfs}), w, dfs):
  +c = M.slast(cs)
  +k = {Fs.ELink{to} : Fs.EKind}
  ENT(p, k, un, gn, w, fds, dfs, cs, d, w, dfs, hp, hc,
    +fds2 => +D2 => +hd => XF(k, cs, M.Ps{w, fds2}, D2, un, gn, dfs, w, F5.ELINK_MISS(w, fds2, to, tcs, cs, D2, d, c, dm, dks, un, gn, td, M.slast(tcs), tm, tks, hd, hdn, hk, hcn, hto, hne, hpt, {==}, htn, htk, htc)))

# A deferred directory's metadata
# -------------------------------

# the node at i replaced
def dset(+w: Fs.World, +i: Nat, +n: Fs.Node) -> Fs.World:
  M.w_nodes(w, M.nset(Fs.nodes(w), i, n))

def FM(f: M.Fd, +w: Fs.World, +fds: List<&2, M.Fd>, +F: Nat, +m: Fs.Meta, +un: String, +gn: String) -> M.Ps:
  M.pr_ps(M.close(M.pr_ps(M.fm_fd(f, M.Ps{w, fds}, M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), M.m_mode(m), M.m_mtime(m), M.m_ns(m))), F))

def FN(+n: Fs.Node, +w: Fs.World, +fds: List<&2, M.Fd>, +F: Nat, +i: Nat, +m: Fs.Meta, +un: String, +gn: String) -> M.Ps:
  +ns = Fs.nodes(w)
  M.Ps{M.w_nodes(w, M.nset(ns, i, M.with_meta(n, M.meta_set(M.meta_of(n), M.is_root(w), M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), Bool.and(True{}, Bool.not(M.is_sym(n))), M.m_mode(m), M.m_mtime(m), M.m_ns(m))))), M.fset(fds, F, M.FdNone{})}

def FIN.o(+w: Fs.World, +fds2: List<&2, M.Fd>, +D2: M.Dir, +p: Nat, +c: String, +i: Nat, +im: Fs.Meta, +iks: List<&2, Fs.Kid>, +m: Fs.Meta, +un: String, +gn: String,
    +hD2: {M.dres(M.Ps{w, fds2}, D2) == M.DOk{p} : M.Dr}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), p)), c) == Some{i} : Maybe<&2, Nat>}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(c) == True{} : Bool})
    -> {M.fin_ch(M.ChOk{M.Ps{w, fds2}, D2}, c, m, un, gn) == M.Ps{dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks}), F3.cl_fds(M.fset(M.fadd(fds2, M.FdOpen{i, False{}, 0n}), M.flen(fds2), M.FdNone{}), D2)} : M.Ps}:
  +ps = {M.Ps{w, fds2} : M.Ps}
  +X = {M.FdOpen{i, False{}, 0n} : M.Fd}
  +fds3 = M.fadd(fds2, X)
  +F = M.flen(fds2)
  +W2 = dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks})
  +e1 = Equal.cong(M.Pr, M.Ps, q => M.close_dir(M.fin_open(q, m, un, gn), D2), M.openat(ps, D2, c, M.fl_dir(), 0), M.fd_new(ps, i, False{}), F2.OPEN_DIR(ps, D2, p, c, i, im, iks, hc, hD2, hk, hn))
  +e2 = Equal.cong(M.Fd, M.Ps, f => M.close_dir(FM(f, w, fds3, F, m, un, gn), D2), M.fget(fds3, F), X, F3.FGA_EQ(fds2, X))
  +e3 = Equal.cong(Fs.Node, M.Ps, n => M.close_dir(FN(n, w, fds3, F, i, m, un, gn), D2), M.nget(Fs.nodes(w), i), Fs.NDir{im, iks}, hn)
  +e4 = F3.CLD(W2, M.fset(fds3, F, M.FdNone{}), D2)
  Equal.trans(M.Ps, M.close_dir(M.fin_open(M.openat(ps, D2, c, M.fl_dir(), 0), m, un, gn), D2), M.close_dir(M.fin_open(M.fd_new(ps, i, False{}), m, un, gn), D2), M.Ps{W2, F3.cl_fds(M.fset(fds3, F, M.FdNone{}), D2)}, e1,
  Equal.trans(M.Ps, M.close_dir(FM(M.fget(fds3, F), w, fds3, F, m, un, gn), D2), M.close_dir(FM(X, w, fds3, F, m, un, gn), D2), M.Ps{W2, F3.cl_fds(M.fset(fds3, F, M.FdNone{}), D2)}, e2,
  Equal.trans(M.Ps, M.close_dir(FN(M.nget(Fs.nodes(w), i), w, fds3, F, i, m, un, gn), D2), M.close_dir(FN(Fs.NDir{im, iks}, w, fds3, F, i, m, un, gn), D2), M.Ps{W2, F3.cl_fds(M.fset(fds3, F, M.FdNone{}), D2)}, e3, e4)))

def FIN.k(+cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +t: List<&2, M.Df>, +w: Fs.World, +fds: List<&2, M.Fd>, +p: Nat, +i: Nat, +im: Fs.Meta, +iks: List<&2, Fs.Kid>,
    +hl: {M.slast(cs) == M.slast(cs) : String}, +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), p)), M.slast(cs)) == Some{i} : Maybe<&2, Nat>}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(M.slast(cs)) == True{} : Bool},
    r: F3.CR(M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), w, fds, p, M.flen(fds)))
    -> Sigma<&1, &1, List<&2, M.Fd>, fds4 => {M.x_fin(M.Df{cs, m, un, gn} <> t, M.Ps{w, fds}) == M.x_fin(t, M.Ps{dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks}), fds4}) : M.Ps}>:
  match r:
    case (+fds2, r1):
      match r1:
        case (+D2, r2):
          match r2:
            case (+he, r3):
              match r3:
                case (+hd, fr):
                  +c = M.slast(cs)
                  +W2 = dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks})
                  +fds4 = F3.cl_fds(M.fset(M.fadd(fds2, M.FdOpen{i, False{}, 0n}), M.flen(fds2), M.FdNone{}), D2)
                  (fds4, Equal.trans(M.Ps, M.x_fin(t, M.fin_ch(M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), c, m, un, gn)), M.x_fin(t, M.fin_ch(M.ChOk{M.Ps{w, fds2}, D2}, c, m, un, gn)), M.x_fin(t, M.Ps{W2, fds4}),
                    Equal.cong(M.Ch, M.Ps, z => M.x_fin(t, M.fin_ch(z, c, m, un, gn)), M.chain(M.sinit(cs), M.ChOk{M.Ps{w, fds}, M.DCwd{}}, False{}), M.ChOk{M.Ps{w, fds2}, D2}, he),
                    Equal.cong(M.Ps, M.Ps, q => M.x_fin(t, q), M.fin_ch(M.ChOk{M.Ps{w, fds2}, D2}, c, m, un, gn), M.Ps{W2, fds4}, FIN.o(w, fds2, D2, p, c, i, im, iks, m, un, gn, hd, hk, hn, hc))))

# FIN1: the last deferred directory (named slast(cs) in the directory
# sinit(cs) leads to): its metadata set (fchown as root, fchmod, futimens)
def FIN1(+cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +t: List<&2, M.Df>, +w: Fs.World, +fds: List<&2, M.Fd>, +p: Nat, +i: Nat, +im: Fs.Meta, +iks: List<&2, Fs.Kid>,
    hp: F3.CP(M.sinit(cs), Fs.nodes(w), Fs.cwd(w), p), +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), p)), M.slast(cs)) == Some{i} : Maybe<&2, Nat>}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NDir{im, iks} : Fs.Node}, +hc: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> Sigma<&1, &1, List<&2, M.Fd>, fds4 => {M.x_fin(M.Df{cs, m, un, gn} <> t, M.Ps{w, fds}) == M.x_fin(t, M.Ps{dset(w, i, Fs.NDir{F4.xm(w, m, un, gn, True{}, im), iks}), fds4}) : M.Ps}>:
  +N = M.flen(fds)
  FIN.k(cs, m, un, gn, t, w, fds, p, i, im, iks, {==}, hk, hn, hc, F3.CHAIN(M.sinit(cs), w, fds, M.DCwd{}, Fs.cwd(w), p, False{}, N, {==}, F3.NLT_REFL(N), {==}, hp))
