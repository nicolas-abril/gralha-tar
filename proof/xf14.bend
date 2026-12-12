# bridge-xfile, layer 14: xf8's rq_ok for every request tar x issues in a
# TAME run over the archive's own world (bridge-xfile 4).
# tar x's fs requests (core fs_rq) are, by kind:
#   - opens with flags 49 (parents, hard-link targets' parents) and 33 (the
#     probe of "."): read-only, so op_ok holds whatever the name resolves
#     to (RQ_ORO, RQ_O49, RQ_O33);
#   - the member's open with flags 30 (wr|creat|excl|nofollow) and the
#     unlinks of the member's last name: in a TAME run (fsm39 tame_e: the
#     last name is absent from its parent td) the name resolves to VMiss,
#     so op_ok / ul_ok hold (RQ_OMISS, RQ_UMISS) -- rl7 S_UNL's hm is
#     exactly that resolution, and the open 30 resolves the same way
#     (fl_follow(m_fl 30) == False, the miss unlink changes nothing);
#   - every other request: rq_ok is True by computation.
# For a hit (non-TAME uses) RQ_UHN / RQ_UHD: the hit's name is not F, or
# its directory is not the cwd.
# RQS_*: XF8.MANS with rq_ok discharged (FX after the model's answer);
# RQSP_*: XF8.MANSP (m_omf's Bool.pick).
# XTAME: the producer for bridge-cli. The extraction world of tar_cli's
# file mode, clear(W1(w, F, m0, B), roots) (F still there), makes the
# roots' entries TAME: fsm40 TAME_RT at W1 (cl12 RT: rt_ok(W1, roots)),
# with cl11 ENT (entries(W1, roots) == entries(w, roots)). So no extra
# hypothesis on the members is needed: TAME at a world holding F already
# says no member's last name resolves to anything (in particular not to
# (cwd, F)), and no member's parent chain runs through F (tres needs
# directories).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../core.bend as Tar
import ./fsm39.bend as F39
import ./fsm40.bend as F40
import ./cl11.bend as C11
import ./cl12.bend as C12
import ./xf8.bend as XF8

# Opens that do not write
# -----------------------

def OPRO(rv: M.Rv, +rd: Bool, +cr: Bool, +ex: Bool, +nf: Bool, +dir: Bool, +iF: Nat) -> {XF8.op_ok(M.Fl{rd, False{}, cr, ex, nf, dir}, rv, iF) == True{} : Bool}:
  match rv:
    case M.VHit{d, n, i}:
      {==}
    case M.VMiss{d, n}:
      {==}
    case M.VErr{e}:
      {==}

def RQ_ORO(+ps: M.Ps, +d: M.Dir, +n: String, +rd: Bool, +cr: Bool, +ex: Bool, +nf: Bool, +dir: Bool, +md: U32, +F: String, +iF: Nat)
    -> {XF8.rq_ok(Ft.QOpen{d, n, M.Fl{rd, False{}, cr, ex, nf, dir}, md}, ps, F, iF) == True{} : Bool}:
  OPRO(M.at(ps, d, n, M.fl_follow(M.Fl{rd, False{}, cr, ex, nf, dir})), rd, cr, ex, nf, dir, iF)

# flags 49 (rd|nofollow|directory) and 33 (rd|directory), as fs_rq maps them
def RQ_O49(+ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat)
    -> {XF8.rq_ok(Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(49), md}, ps, F, iF) == True{} : Bool}:
  RQ_ORO(ps, Tar.m_dir(d), n, True{}, False{}, False{}, True{}, True{}, md, F, iF)

def RQ_O33(+ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat)
    -> {XF8.rq_ok(Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(33), md}, ps, F, iF) == True{} : Bool}:
  RQ_ORO(ps, Tar.m_dir(d), n, True{}, False{}, False{}, False{}, True{}, md, F, iF)

# Names that resolve to nothing
# -----------------------------

def RQ_OMISS(+ps: M.Ps, +d: M.Dir, +n: String, +fl: M.Fl, +md: U32, +F: String, +iF: Nat, +a: Nat, +b: String,
    +hm: {M.at(ps, d, n, M.fl_follow(fl)) == M.VMiss{a, b} : M.Rv})
    -> {XF8.rq_ok(Ft.QOpen{d, n, fl, md}, ps, F, iF) == True{} : Bool}:
  Equal.cong(M.Rv, Bool, z => XF8.op_ok(fl, z, iF), M.at(ps, d, n, M.fl_follow(fl)), M.VMiss{a, b}, hm)

# the member's open (flags 30), resolved as its unlink was (nofollow)
def RQ_O30(+ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat, +a: Nat, +b: String,
    +hm: {M.at(ps, Tar.m_dir(d), n, False{}) == M.VMiss{a, b} : M.Rv})
    -> {XF8.rq_ok(Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(30), md}, ps, F, iF) == True{} : Bool}:
  RQ_OMISS(ps, Tar.m_dir(d), n, Tar.m_fl(30), md, F, iF, a, b, hm)

def RQ_UMISS(+ps: M.Ps, +d: M.Dir, +n: String, +rm: Bool, +F: String, +iF: Nat, +a: Nat, +b: String,
    +hm: {M.at(ps, d, n, False{}) == M.VMiss{a, b} : M.Rv})
    -> {XF8.rq_ok(Ft.QUnlink{d, n, rm}, ps, F, iF) == True{} : Bool}:
  Equal.cong(M.Rv, Bool, z => XF8.ul_ok(z, Fs.cwd(M.ps_w(ps)), F), M.at(ps, d, n, False{}), M.VMiss{a, b}, hm)

# Hits that spare (cwd, F)
# ------------------------

def ULHN(a: Bool, +b: Bool, +h: {b == False{} : Bool}) -> {XF8.ulh(a, b) == True{} : Bool}:
  match a:
    case True{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), b, False{}, h)
    case False{}:
      {==}

def ULHD(a: Bool, +b: Bool, +h: {a == False{} : Bool}) -> {XF8.ulh(a, b) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => XF8.ulh(z, b), a, False{}, h)

def RQ_UHN(+ps: M.Ps, +d: M.Dir, +n: String, +rm: Bool, +F: String, +iF: Nat, +a: Nat, +b: String, +i: Nat,
    +hm: {M.at(ps, d, n, False{}) == M.VHit{a, b, i} : M.Rv}, +hn: {String.eq(b, F) == False{} : Bool})
    -> {XF8.rq_ok(Ft.QUnlink{d, n, rm}, ps, F, iF) == True{} : Bool}:
  Equal.trans(Bool, XF8.ul_ok(M.at(ps, d, n, False{}), Fs.cwd(M.ps_w(ps)), F), XF8.ul_ok(M.VHit{a, b, i}, Fs.cwd(M.ps_w(ps)), F), True{},
    Equal.cong(M.Rv, Bool, z => XF8.ul_ok(z, Fs.cwd(M.ps_w(ps)), F), M.at(ps, d, n, False{}), M.VHit{a, b, i}, hm),
    ULHN(Nat.is_eq(a, Fs.cwd(M.ps_w(ps))), String.eq(b, F), hn))

def RQ_UHD(+ps: M.Ps, +d: M.Dir, +n: String, +rm: Bool, +F: String, +iF: Nat, +a: Nat, +b: String, +i: Nat,
    +hm: {M.at(ps, d, n, False{}) == M.VHit{a, b, i} : M.Rv}, +hd: {Nat.is_eq(a, Fs.cwd(M.ps_w(ps))) == False{} : Bool})
    -> {XF8.rq_ok(Ft.QUnlink{d, n, rm}, ps, F, iF) == True{} : Bool}:
  Equal.trans(Bool, XF8.ul_ok(M.at(ps, d, n, False{}), Fs.cwd(M.ps_w(ps)), F), XF8.ul_ok(M.VHit{a, b, i}, Fs.cwd(M.ps_w(ps)), F), True{},
    Equal.cong(M.Rv, Bool, z => XF8.ul_ok(z, Fs.cwd(M.ps_w(ps)), F), M.at(ps, d, n, False{}), M.VHit{a, b, i}, hm),
    ULHD(Nat.is_eq(a, Fs.cwd(M.ps_w(ps))), String.eq(b, F), hd))

# FX after the model's answer (RQS: m_om; RQSP: m_omf's pick)
# -----------------------------------------------------------

def RQS_O49(+ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(Ft.ma_ps(Ft.mans(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(49), md})), F, iF, B):
  XF8.MANS(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(49), md}, F, iF, B, fx, RQ_O49(ps, d, n, md, F, iF))

def RQS_O33(+ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(Ft.ma_ps(Ft.mans(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(33), md})), F, iF, B):
  XF8.MANS(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(33), md}, F, iF, B, fx, RQ_O33(ps, d, n, md, F, iF))

def RQS_O30(+ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat, +B: List<&2, U32>, +a: Nat, +b: String,
    +hm: {M.at(ps, Tar.m_dir(d), n, False{}) == M.VMiss{a, b} : M.Rv}, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(Ft.ma_ps(Ft.mans(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(30), md})), F, iF, B):
  XF8.MANS(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(30), md}, F, iF, B, fx, RQ_O30(ps, d, n, md, F, iF, a, b, hm))

def RQS_UMISS(+ps: M.Ps, +d: M.Dir, +n: String, +rm: Bool, +F: String, +iF: Nat, +B: List<&2, U32>, +a: Nat, +b: String,
    +hm: {M.at(ps, d, n, False{}) == M.VMiss{a, b} : M.Rv}, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(Ft.ma_ps(Ft.mans(ps, Ft.QUnlink{d, n, rm})), F, iF, B):
  XF8.MANS(ps, Ft.QUnlink{d, n, rm}, F, iF, B, fx, RQ_UMISS(ps, d, n, rm, F, iF, a, b, hm))

def RQSP_O49(ok: Bool, +ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(Bool.pick(M.Ps, ok, Ft.ma_ps(Ft.mans(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(49), md})), ps), F, iF, B):
  XF8.MANSP(ok, ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(49), md}, F, iF, B, fx, RQ_O49(ps, d, n, md, F, iF))

def RQSP_O30(ok: Bool, +ps: M.Ps, +d: U32, +n: String, +md: U32, +F: String, +iF: Nat, +B: List<&2, U32>, +a: Nat, +b: String,
    +hm: {M.at(ps, Tar.m_dir(d), n, False{}) == M.VMiss{a, b} : M.Rv}, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(Bool.pick(M.Ps, ok, Ft.ma_ps(Ft.mans(ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(30), md})), ps), F, iF, B):
  XF8.MANSP(ok, ps, Ft.QOpen{Tar.m_dir(d), n, Tar.m_fl(30), md}, F, iF, B, fx, RQ_O30(ps, d, n, md, F, iF, a, b, hm))

# The producer: tar_cli's extraction world (F still there) is TAME for the roots' entries
# --------------------------------------------------------------------------------------

def XTAME(+w: Fs.World, +roots: List<&2, String>, +F: String, +m0: Fs.Meta, +B: List<&2, U32>, +h: {M.rt_ok(w, roots) == True{} : Bool},
    +hcF: {M.cname_ok(F) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool},
    +hm0: {M.meta_ok(m0) == True{} : Bool}, +hd0: {M.data_ok(B) == True{} : Bool})
    -> {F39.tame(M.entries(w, roots), M.clear(C11.W1(w, F, m0, B), roots)) == True{} : Bool}:
  Equal.trans(Bool, F39.tame(M.entries(w, roots), M.clear(C11.W1(w, F, m0, B), roots)), F39.tame(M.entries(C11.W1(w, F, m0, B), roots), M.clear(C11.W1(w, F, m0, B), roots)), True{},
    Equal.cong(List<&2, Fs.Xe>, Bool, z => F39.tame(z, M.clear(C11.W1(w, F, m0, B), roots)), M.entries(w, roots), M.entries(C11.W1(w, F, m0, B), roots),
      Equal.sym(List<&2, Fs.Xe>, M.entries(C11.W1(w, F, m0, B), roots), M.entries(w, roots), C11.ENT(w, roots, F, m0, B, h))),
    F40.TAME_RT(C11.W1(w, F, m0, B), roots, C12.RT(w, roots, F, m0, B, h, hcF, hf, hm0, hd0)))
