# tar_safe on the real machine, layer 10: past the descriptor limit.
#
# core.bend's m_om fails an open whose model descriptor does not fit the
# machine's word (Tar.fd_fits) and keeps the machine's world; the replay
# (fst.bend xrun, which ignores answers) still applies that open, so from
# then on the machine's model state and the replay's differ. They never
# need to agree again: the model's descriptors are never reused, so once
# flen(fds) does not fit, every later open of the machine fails and flen
# stays as it is (mode B of the run invariant, see bridge-state.md).
#
# FLQ: every request but an open keeps the model's descriptor count.
# OSH_DIR / OSH_NEW: tar x's opens (O_DIRECTORY|O_NOFOLLOW, and
# O_CREAT|O_EXCL|O_NOFOLLOW 0600) either fail keeping the count or give
# descriptor flen(fds). MB_OPEN: past the limit, the machine's answer to
# such an open is a failure (kind not 0) and its count is unchanged;
# MB_OTHER: any other request keeps the machine's count.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ./fst4.bend as G
import ./sx9.bend as S9
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

def fdn(ps: M.Ps) -> Nat:
  M.flen(M.ps_fds(ps))

# Calls that keep the descriptors
# -------------------------------

def FD_NEWAT(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +n: Fs.Node) -> {M.ps_fds(M.pr_ps(M.new_at(rv, M.Ps{w, fds}, n))) == fds : List<&2, M.Fd>}:
  match rv:
    case M.VHit{d, nm, i}:
      {==}
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def FD_MKNOD(dn: Bool, rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +n: Fs.Node) -> {M.ps_fds(M.pr_ps(M.mknod_go(dn, rv, M.Ps{w, fds}, n))) == fds : List<&2, M.Fd>}:
  match dn:
    case True{}:
      {==}
    case False{}:
      FD_NEWAT(rv, w, fds, n)

def FD_UNLN(rm: Bool, n: Fs.Node, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +nm: String) -> {M.ps_fds(M.pr_ps(M.unl_node(rm, n, M.Ps{w, fds}, d, nm))) == fds : List<&2, M.Fd>}:
  match rm, n:
    case True{}, Fs.NDir{m, Nil{}}:
      {==}
    case True{}, Fs.NDir{m, Con{k, ks}}:
      {==}
    case True{}, Fs.NReg{m, x}:
      {==}
    case True{}, Fs.NSym{m, t}:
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
      {==}
    case False{}, Fs.NSym{m, t}:
      {==}
    case False{}, Fs.NFifo{m}:
      {==}
    case False{}, Fs.NDev{m, b, x, y}:
      {==}
    case False{}, Fs.NFree{}:
      {==}

def FD_UNLH(dots: Bool, +rm: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +d: Nat, +nm: String, +i: Nat) -> {M.ps_fds(M.pr_ps(M.unl_hit(dots, rm, M.Ps{w, fds}, d, nm, i))) == fds : List<&2, M.Fd>}:
  match dots:
    case True{}:
      {==}
    case False{}:
      FD_UNLN(rm, M.nget(Fs.nodes(w), i), w, fds, d, nm)

def FD_UNL(rv: M.Rv, +rm: Bool, +w: Fs.World, +fds: List<&2, M.Fd>) -> {M.ps_fds(M.pr_ps(M.unl_rv(rv, rm, M.Ps{w, fds}))) == fds : List<&2, M.Fd>}:
  match rv:
    case M.VHit{+d, +nm, +i}:
      FD_UNLH(Bool.or(M.is_dot(nm), M.is_dotdot(nm)), rm, w, fds, d, nm, i)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def FD_LNKN(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat) -> {M.ps_fds(M.pr_ps(M.lnk_new(rv, M.Ps{w, fds}, i))) == fds : List<&2, M.Fd>}:
  match rv:
    case M.VHit{d, nm, x}:
      {==}
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def FD_LNKO(isdir: Bool, +rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat) -> {M.ps_fds(M.pr_ps(M.lnk_old(isdir, rv, M.Ps{w, fds}, i))) == fds : List<&2, M.Fd>}:
  match isdir:
    case True{}:
      {==}
    case False{}:
      FD_LNKN(rv, w, fds, i)

def FD_LNK(ov: M.Rv, +nv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>) -> {M.ps_fds(M.pr_ps(M.lnk_rv(ov, nv, M.Ps{w, fds}))) == fds : List<&2, M.Fd>}:
  match ov:
    case M.VHit{d, nm, +i}:
      FD_LNKO(M.is_dir(M.nget(Fs.nodes(w), i)), nv, w, fds, i)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def FD_LM(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>, +ch: Bool, +u: U32, +g: U32, +cm: Bool, +md: U32, +t: U64.U64, +x: U32) -> {M.ps_fds(M.pr_ps(M.lm_rv(rv, M.Ps{w, fds}, ch, u, g, cm, md, t, x))) == fds : List<&2, M.Fd>}:
  match rv:
    case M.VHit{d, nm, i}:
      {==}
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def FD_FM(f: M.Fd, +w: Fs.World, +fds: List<&2, M.Fd>, +ch: Bool, +u: U32, +g: U32, +md: U32, +t: U64.U64, +x: U32) -> {M.ps_fds(M.pr_ps(M.fm_fd(f, M.Ps{w, fds}, ch, u, g, md, t, x))) == fds : List<&2, M.Fd>}:
  match f:
    case M.FdOpen{i, wr, off}:
      {==}
    case M.FdNone{}:
      {==}

def FL_WR(f: M.Fd, +w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +bs: List<&2, U32>) -> {M.flen(M.ps_fds(M.pr_ps(M.wr_fd(f, M.Ps{w, fds}, fd, bs)))) == M.flen(fds) : Nat}:
  match f:
    case M.FdOpen{+i, wr, +off}:
      match wr:
        case True{}:
          F3.FLS(fds, fd, M.FdOpen{i, True{}, Nat.add(off, List.length(&2, U32, bs))})
        case False{}:
          {==}
    case M.FdNone{}:
      {==}

# a model result's descriptor count, through fst's answer
def MPSN(P0: M.Pr, +n: Nat, +h: {M.flen(M.ps_fds(M.pr_ps(P0))) == n : Nat}) -> {M.flen(M.ps_fds(T.ma_ps(T.ma_pr(P0)))) == n : Nat}:
  match P0:
    case M.Pr{ps, r}:
      h

def MPSF(P0: M.Pr, +fds: List<&2, M.Fd>, +h: {M.ps_fds(M.pr_ps(P0)) == fds : List<&2, M.Fd>}) -> {M.flen(M.ps_fds(T.ma_ps(T.ma_pr(P0)))) == M.flen(fds) : Nat}:
  MPSN(P0, M.flen(fds), Equal.cong(List<&2, M.Fd>, Nat, l => M.flen(l), M.ps_fds(M.pr_ps(P0)), fds, h))

def is_open(q: T.Rq) -> Bool:
  match q:
    case T.QOpen{d, n, fl, md}:
      True{}
    case _:
      False{}

# every request but an open keeps the count
def FLQ(q: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +hq: {is_open(q) == False{} : Bool}) -> {M.flen(M.ps_fds(T.ma_ps(T.mans(M.Ps{w, fds}, q)))) == M.flen(fds) : Nat}:
  match q:
    case T.QOpen{+d, +n, +fl, +md}:
      Arr.C1.Bool.clash.ft({M.flen(M.ps_fds(T.ma_ps(T.mans(M.Ps{w, fds}, T.QOpen{d, n, fl, md})))) == M.flen(fds) : Nat}, Equal.sym(Bool, True{}, False{}, hq))
    case T.QMkdir{+d, +n, +md}:
      MPSF(M.mkdirat(M.Ps{w, fds}, d, n, md), fds, FD_NEWAT(M.at(M.Ps{w, fds}, d, n, False{}), w, fds, Fs.NDir{M.new_meta(w, md), []}))
    case T.QUnlink{+d, +n, +rm}:
      MPSF(M.unlinkat(M.Ps{w, fds}, d, n, rm), fds, FD_UNL(M.at(M.Ps{w, fds}, d, n, False{}), rm, w, fds))
    case T.QSymlink{+t, +d, +n}:
      MPSF(M.symlinkat(M.Ps{w, fds}, t, d, n), fds, FD_NEWAT(M.at(M.Ps{w, fds}, d, n, False{}), w, fds, Fs.NSym{Fs.Meta{511, Fs.now(w), 0, Fs.euid(w), Fs.egid(w)}, t}))
    case T.QLink{+od, +on, +d, +n}:
      MPSF(M.linkat(M.Ps{w, fds}, od, on, d, n), fds, FD_LNK(M.at(M.Ps{w, fds}, od, on, False{}), M.at(M.Ps{w, fds}, d, n, False{}), w, fds))
    case T.QMknod{+d, +n, +k, +md, +x, +y}:
      MPSF(M.mknodat(M.Ps{w, fds}, d, n, k, md, x, y), fds, FD_MKNOD(Bool.and(M.nk_dev(k), Bool.not(M.is_root(w))), M.at(M.Ps{w, fds}, d, n, False{}), w, fds, M.nk_node(k, M.new_meta(w, md), x, y)))
    case T.QWrite{+fd, +bs}:
      MPSN(M.write(M.Ps{w, fds}, fd, bs), M.flen(fds), FL_WR(M.fget(fds, fd), w, fds, fd, bs))
    case T.QClose{+fd}:
      MPSN(M.close(M.Ps{w, fds}, fd), M.flen(fds), F3.FLS(fds, fd, M.FdNone{}))
    case T.QFMeta{+fd, +ch, +u, +g, +md, +t, +x}:
      MPSF(M.fmeta(M.Ps{w, fds}, fd, ch, u, g, md, t, x), fds, FD_FM(M.fget(fds, fd), w, fds, ch, u, g, md, t, x))
    case T.QLMeta{+d, +n, +ch, +u, +g, +cm, +md, +t, +x}:
      MPSF(M.lmetaat(M.Ps{w, fds}, d, n, ch, u, g, cm, md, t, x), fds, FD_LM(M.at(M.Ps{w, fds}, d, n, False{}), w, fds, ch, u, g, cm, md, t, x))
    case T.QWho{}:
      {==}
    case T.QUid{+n}:
      {==}
    case T.QGid{+n}:
      {==}

# tar x's opens: a failure keeps the count, a success is descriptor flen
# ------------------------------------------------------------------------

def osh(P0: M.Pr, +n: Nat) -> Bool:
  match P0:
    case M.Pr{ps, M.ROk{v}}:
      Nat.is_eq(v, n)
    case M.Pr{ps, M.RErr{e}}:
      Nat.is_eq(fdn(ps), n)

def OS.n(n: Fs.Node, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat) -> {osh(M.op_hit(M.Ps{w, fds}, M.fl_dir(), n, i), M.flen(fds)) == True{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      Pk.eq.refl(M.flen(fds))
    case Fs.NReg{m, d}:
      Pk.eq.refl(M.flen(fds))
    case Fs.NSym{m, t}:
      Pk.eq.refl(M.flen(fds))
    case Fs.NFifo{m}:
      Pk.eq.refl(M.flen(fds))
    case Fs.NDev{m, b, x, y}:
      Pk.eq.refl(M.flen(fds))
    case Fs.NFree{}:
      Pk.eq.refl(M.flen(fds))

def OS.rv(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>) -> {osh(M.op_rv(M.Ps{w, fds}, M.fl_dir(), rv, 0), M.flen(fds)) == True{} : Bool}:
  match rv:
    case M.VHit{dd, nn, +i}:
      OS.n(M.nget(Fs.nodes(w), i), w, fds, i)
    case M.VMiss{dd, nn}:
      Pk.eq.refl(M.flen(fds))
    case M.VErr{e}:
      Pk.eq.refl(M.flen(fds))

def OSH_DIR(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String) -> {osh(M.openat(M.Ps{w, fds}, d, c, M.fl_dir(), 0), M.flen(fds)) == True{} : Bool}:
  OS.rv(M.at(M.Ps{w, fds}, d, c, M.fl_follow(M.fl_dir())), w, fds)

def ON.rv(rv: M.Rv, +w: Fs.World, +fds: List<&2, M.Fd>) -> {osh(M.op_rv(M.Ps{w, fds}, M.fl_new(), rv, 384), M.flen(fds)) == True{} : Bool}:
  match rv:
    case M.VHit{dd, nn, i}:
      Pk.eq.refl(M.flen(fds))
    case M.VMiss{dd, nn}:
      Pk.eq.refl(M.flen(fds))
    case M.VErr{e}:
      Pk.eq.refl(M.flen(fds))

def OSH_NEW(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String) -> {osh(M.openat(M.Ps{w, fds}, d, c, M.fl_new(), 384), M.flen(fds)) == True{} : Bool}:
  ON.rv(M.at(M.Ps{w, fds}, d, c, M.fl_follow(M.fl_new())), w, fds)

# a successful open's descriptor is the count osh promised
def OSV(P0: M.Pr, +n: Nat, +v: Nat, +h: {osh(P0, n) == True{} : Bool}, +hv: {T.a_rs(T.ma_a(T.ma_pr(P0))) == M.ROk{v} : M.Rs}) -> {v == n : Nat}:
  match P0:
    case M.Pr{ps, M.ROk{+x}}:
      Equal.trans(Nat, v, x, n, Equal.sym(Nat, x, v, Equal.cong(M.Rs, Nat, r => S9.rs_v(r), M.ROk{x}, M.ROk{v}, hv)), Pk.eq.true(x, n, h))
    case M.Pr{ps, M.RErr{+e}}:
      S9.ERR_OK(e, v, {v == n : Nat}, hv)

# The machine past the limit
# --------------------------

def ans_fail(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AKv{k, v}:
      Bool.not(U32.is_eq(k, 0))
    case _:
      False{}

def mr_ps(r: Tar.Mr) -> M.Ps:
  match r:
    case Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, stop}:
      ps

# the answer is a failure and the count is n
def mrb(r: Tar.Mr, +n: Nat) -> Bool:
  match r:
    case Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, stop}:
      Bool.and(ans_fail(a), Nat.is_eq(fdn(ps), n))

def MB.f(ok: Bool, +ps2: M.Ps, +fa: T.Ans, +q: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +he: {ok == False{} : Bool}) -> {mrb(Tar.m_omf(ok, ps2, fa, q, M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}:
  match ok:
    case True{}:
      Arr.C1.Bool.clash.ft({mrb(Tar.m_omf(True{}, ps2, fa, q, M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, he))
    case False{}:
      Pk.eq.refl(M.flen(fds))

def MB.e(e: M.Er, +x: Bool, +h: {x == True{} : Bool}) -> {Bool.and(Bool.not(U32.is_eq(Tar.er_kind(e), 0)), x) == True{} : Bool}:
  match e:
    case M.ENoEnt{}:
      h
    case M.EExist{}:
      h
    case M.ENotDir{}:
      h
    case M.ENotEmpty{}:
      h
    case M.EIsDir{}:
      h
    case M.EOther{}:
      h

# an open answered by the model past the limit (h: its result's shape)
def MB_OPEN(P0: M.Pr, +w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +fl: M.Fl, +md: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +h: {osh(P0, M.flen(fds)) == True{} : Bool}, +hn: {Tar.fd_fits(M.flen(fds)) == False{} : Bool}) -> {mrb(Tar.m_om(T.ma_pr(P0), T.QOpen{d, c, fl, md}, M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}:
  match P0:
    case M.Pr{+ps2, M.ROk{+v}}:
      +hv = Pk.eq.true(v, M.flen(fds), h)
      +he = Equal.trans(Bool, Tar.fd_fits(v), Tar.fd_fits(M.flen(fds)), False{}, Equal.cong(Nat, Bool, z => Tar.fd_fits(z), v, M.flen(fds), hv), hn)
      MB.f(Tar.fd_fits(v), ps2, T.ARs{M.ROk{v}}, T.QOpen{d, c, fl, md}, w, fds, inp, out, th, tr, ms, log, he)
    case M.Pr{+ps2, M.RErr{+e}}:
      MB.e(e, Nat.is_eq(fdn(ps2), M.flen(fds)), h)

def MB_DIR(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hn: {Tar.fd_fits(M.flen(fds)) == False{} : Bool}) -> {mrb(Tar.m_om(T.mans(M.Ps{w, fds}, T.QOpen{d, c, M.fl_dir(), 0}), T.QOpen{d, c, M.fl_dir(), 0}, M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}:
  MB_OPEN(M.openat(M.Ps{w, fds}, d, c, M.fl_dir(), 0), w, fds, d, c, M.fl_dir(), 0, inp, out, th, tr, ms, log, OSH_DIR(w, fds, d, c), hn)

def MB_NEW(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hn: {Tar.fd_fits(M.flen(fds)) == False{} : Bool}) -> {mrb(Tar.m_om(T.mans(M.Ps{w, fds}, T.QOpen{d, c, M.fl_new(), 384}), T.QOpen{d, c, M.fl_new(), 384}, M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}:
  MB_OPEN(M.openat(M.Ps{w, fds}, d, c, M.fl_new(), 384), w, fds, d, c, M.fl_new(), 384, inp, out, th, tr, ms, log, OSH_NEW(w, fds, d, c), hn)

# any other request: the machine's count is the model's, unchanged
def MBX.q(q: T.Rq, +ps2: M.Ps, +fa: T.Ans, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hq: {is_open(q) == False{} : Bool}, +h: {fdn(ps2) == M.flen(fds) : Nat}) -> {fdn(mr_ps(Tar.m_omf(Tar.m_fits(q, fa), ps2, fa, q, M.Ps{w, fds}, inp, out, th, tr, ms, log))) == M.flen(fds) : Nat}:
  match q:
    case T.QOpen{d, n, fl, md}:
      Arr.C1.Bool.clash.ft({fdn(mr_ps(Tar.m_omf(Tar.m_fits(T.QOpen{d, n, fl, md}, fa), ps2, fa, T.QOpen{d, n, fl, md}, M.Ps{w, fds}, inp, out, th, tr, ms, log))) == M.flen(fds) : Nat}, Equal.sym(Bool, True{}, False{}, hq))
    case T.QMkdir{d, n, md}:
      h
    case T.QUnlink{d, n, rm}:
      h
    case T.QSymlink{t, d, n}:
      h
    case T.QLink{od, on, d, n}:
      h
    case T.QMknod{d, n, k, md, x, y}:
      h
    case T.QWrite{fd, bs}:
      h
    case T.QClose{fd}:
      h
    case T.QFMeta{fd, ch, u, g, md, t, x}:
      h
    case T.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      h
    case T.QWho{}:
      h
    case T.QUid{n}:
      h
    case T.QGid{n}:
      h

def MBX.m(mn: T.Man, +q: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hq: {is_open(q) == False{} : Bool}, +h: {M.flen(M.ps_fds(T.ma_ps(mn))) == M.flen(fds) : Nat}) -> {fdn(mr_ps(Tar.m_om(mn, q, M.Ps{w, fds}, inp, out, th, tr, ms, log))) == M.flen(fds) : Nat}:
  match mn:
    case T.Man{+ps2, +fa}:
      MBX.q(q, ps2, fa, w, fds, inp, out, th, tr, ms, log, hq, h)

def MB_OTHER(+q: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +hq: {is_open(q) == False{} : Bool}) -> {fdn(mr_ps(Tar.m_om(T.mans(M.Ps{w, fds}, q), q, M.Ps{w, fds}, inp, out, th, tr, ms, log))) == M.flen(fds) : Nat}:
  MBX.m(T.mans(M.Ps{w, fds}, q), q, w, fds, inp, out, th, tr, ms, log, hq, FLQ(q, w, fds, hq))

# A -> B: an open whose descriptor did not fit leaves a count that does not fit
def AB(P0: M.Pr, +fds: List<&2, M.Fd>, +v: Nat, +h: {osh(P0, M.flen(fds)) == True{} : Bool}, +hv: {T.a_rs(T.ma_a(T.ma_pr(P0))) == M.ROk{v} : M.Rs}, +hf: {Tar.fd_fits(v) == False{} : Bool}) -> {Tar.fd_fits(M.flen(fds)) == False{} : Bool}:
  %OSV(P0, M.flen(fds), v, h, hv) : {Tar.fd_fits(_) == False{} : Bool}
  hf
