# tar_safe on the real machine, layer 12: the run against the model (OqM),
# one request at a time.
#
# A run Mt{st, Mr{a, Mw{os, ps, .., tr, ..}, s}} is fine (ui) when the
# model answers (OqM), its process is in one of the two modes over the
# replay xr = xrun(tr, w0) (md: A, the machine's ps IS the replay's; B,
# past the descriptor limit: the machine's descriptor count does not fit
# the word), and st holds its invariant (sx11.nxg) over xr with a's view.
#
# Per request r the model answers (Tar.m_om, m_omw, m_other), with the
# Go's invariant for every view (h): the run is fine again (MP). The
# trace logs Ev{r, _}, so the replay takes xstep(xr, r) whatever the
# answer logged; the mode: A stays A when the model's descriptor fits
# (the machine's ps is the model's ps2 = the replay's: XST), A becomes B
# when it does not (AB: the open's descriptor is the count); B stays B
# (MB_OPEN: the open fails, count kept; FLQ: other calls keep the count).
# The answer's fact (sx11.aoko): a kind-0 open answer exists only in mode
# A with a fitting descriptor, and is the replay's ROk{n}.
#
# OM_O: an fs call that is no open; OM_P: tar x's two opens (b: True,
# O_DIRECTORY|O_NOFOLLOW mode 0; False, O_CREAT|O_EXCL|O_WRONLY|O_NOFOLLOW
# mode 384); OMW: a data write; PACK: the run rebuilt from the facts.
import Base
import ../../bend2-libs/u64/u64.bend as U64
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./fst6.bend as X6
import ./sx2.bend as X
import ./sx7.bend as S7
import ./sx10.bend as S10
import ./sx11.bend as X11
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

# The run's invariant
# -------------------

def oqm(os: Tar.Oq) -> Bool:
  match os:
    case Tar.OqM{}:
      True{}
    case Tar.OqL{as}:
      False{}
    case Tar.OqY{n}:
      False{}

def mdb(b: Bool, +a: M.Ps, +p: M.Ps) -> Type:
  match b:
    case True{}:
      {a == p : M.Ps}
    case False{}:
      {Tar.fd_fits(S10.fdn(a)) == False{} : Bool}

def md(+a: M.Ps, +xr: T.Xr) -> Type:
  Sigma<&1, &1, Bool, b => mdb(b, a, X6.xps(xr))>

def uir(+w0: Fs.World, st: Tar.St, r: Tar.Mr) -> Type:
  match r:
    case Tar.Mr{a, mw, s}:
      match mw:
        case Tar.Mw{os, +ps, inp, out, th, +tr, ms, log}:
          Sigma<&1, &1, {oqm(os) == True{} : Bool}, _ => Sigma<&1, &1, md(ps, T.xrun(tr, w0)), _ => X11.nxg(T.xrun(tr, w0), st, X.view(a))>>

def ui(+w0: Fs.World, t: Tar.Mt) -> Type:
  match t:
    case Tar.Mt{st, r}:
      uir(w0, st, r)

def MP(+w0: Fs.World, t: Tar.Mt) -> Type:
  Sigma<&1, &1, Tar.Mt, y => Sigma<&1, &1, {t == y : Tar.Mt}, _ => ui(w0, y)>>

def mps(r: Tar.Mr) -> M.Ps:
  match r:
    case Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}:
      ps

def man(r: Tar.Mr) -> Tar.Ans:
  match r:
    case Tar.Mr{a, mw, s}:
      a

# The run rebuilt
# ---------------

def PACK.b(-A: Tar.Av -> Type, -a0: Tar.Ans, c: S7.VWT(a0), os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, s: Bool,
    st: Tar.St, +w0: Fs.World, +xr2: T.Xr, +eo: {oqm(os) == True{} : Bool}, +et: {T.xrun(tr, w0) == xr2 : T.Xr}, hm: md(ps, xr2), ha: A(X.view(a0)),
    h: @+v: Tar.Av -> A(v) -> X11.nxg(xr2, st, v)) -> MP(w0, Tar.Mt{st, Tar.Mr{a0, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}}):
  match c:
    case (b, q1):
      match q1:
        case (+v, q2):
          match q2:
            case (+e, +ev):
              ha2 = S7.TR(Tar.Av, A, X.view(b), v, ev, S7.TR(Tar.Ans, z => A(X.view(z)), a0, b, e, ha))
              hn = S7.TR(Tar.Av, z => X11.nxg(xr2, st, z), v, X.view(b), Equal.sym(Tar.Av, X.view(b), v, ev), h(v, ha2))
              +et2 = Equal.sym(T.Xr, T.xrun(tr, w0), xr2, et)
              %Equal.sym(Tar.Ans, a0, b, e) : MP(w0, Tar.Mt{st, Tar.Mr{_, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}})
              (Tar.Mt{st, Tar.Mr{b, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, s}}, ({==}, (eo,
                (S7.TR(T.Xr, z => md(ps, z), xr2, T.xrun(tr, w0), et2, hm), S7.TR(T.Xr, z => X11.nxg(z, st, X.view(b)), xr2, T.xrun(tr, w0), et2, hn)))))

def PACK(-A: Tar.Av -> Type, R: Tar.Mr, st: Tar.St, +w0: Fs.World, +xr2: T.Xr, +eo: {oqm(S7.mos(R)) == True{} : Bool}, +et: {T.xrun(S7.mtr(R), w0) == xr2 : T.Xr},
    hm: md(mps(R), xr2), ha: A(X.view(man(R))), h: @+v: Tar.Av -> A(v) -> X11.nxg(xr2, st, v)) -> MP(w0, Tar.Mt{st, R}):
  match R:
    case Tar.Mr{a, mw, s}:
      match mw:
        case Tar.Mw{os, +ps, +inp, +out, +th, +tr, +ms, +log}:
          PACK.b(A, a, S7.VW(a), os, ps, inp, out, th, tr, ms, log, s, st, w0, xr2, eo, et, hm, ha, h)

# Small facts
# -----------

def MV(m: T.Man) -> Sigma<&1, &1, M.Ps, p => Sigma<&1, &1, T.Ans, a => {m == T.Man{p, a} : T.Man}>>:
  match m:
    case T.Man{+p, +a}:
      (p, (a, {==}))

def RS(r: M.Rs) -> Sigma<&1, &1, M.Rs, y => {r == y : M.Rs}>:
  match r:
    case M.ROk{+n}:
      (M.ROk{n}, {==})
    case M.RErr{+e}:
      (M.RErr{e}, {==})

# the replay's state after any request is the model's
def XPS(q: T.Rq, +r: M.Rs, +ps: M.Ps, +ps2: M.Ps, +gs: List<&2, T.Gh>, +ms: List<&2, Fs.Mut>) -> {X6.xps(T.xnext(q, r, ps, ps2, gs, ms)) == ps2 : M.Ps}:
  match q:
    case T.QOpen{d, n, fl, md}:
      {==}
    case T.QMkdir{d, n, md}:
      {==}
    case T.QUnlink{d, n, rm}:
      {==}
    case T.QSymlink{t, d, n}:
      {==}
    case T.QLink{od, on, d, n}:
      {==}
    case T.QMknod{d, n, k, md, x, y}:
      {==}
    case T.QWrite{fd, bs}:
      {==}
    case T.QClose{fd}:
      {==}
    case T.QFMeta{fd, ch, u, g, md, t, x}:
      {==}
    case T.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      {==}
    case T.QWho{}:
      {==}
    case T.QUid{n}:
      {==}
    case T.QGid{n}:
      {==}

# mode A: the model's state after r (mans(psm, r) = Man{ps2, fa}) is the
# replay's
def XST(xr: T.Xr, +r: T.Rq, +psm: M.Ps, +ps2: M.Ps, +fa: T.Ans, +hb: {psm == X6.xps(xr) : M.Ps}, +eM: {T.mans(psm, r) == T.Man{ps2, fa} : T.Man}) -> {ps2 == X6.xps(T.xstep(xr, r)) : M.Ps}:
  match xr:
    case T.Xr{+ps, +gs, +ms}:
      +e1 = Equal.cong(T.Man, M.Ps, z => T.ma_ps(z), T.mans(psm, r), T.Man{ps2, fa}, eM)
      +e2 = Equal.cong(M.Ps, M.Ps, z => T.ma_ps(T.mans(z, r)), ps, psm, Equal.sym(M.Ps, psm, ps, hb))
      +e3 = XPS(r, T.a_rs(T.ma_a(T.mans(ps, r))), ps, T.ma_ps(T.mans(ps, r)), gs, ms)
      Equal.sym(M.Ps, X6.xps(T.xstep(T.Xr{ps, gs, ms}, r)), ps2, Equal.trans(M.Ps, X6.xps(T.xstep(T.Xr{ps, gs, ms}, r)), T.ma_ps(T.mans(ps, r)), ps2, e3,
        Equal.trans(M.Ps, T.ma_ps(T.mans(ps, r)), T.ma_ps(T.mans(psm, r)), ps2, e2, e1)))

# mode B: a call that is no open keeps the count
def FDO(+r: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +ps2: M.Ps, +fa: T.Ans, +hq: {S10.is_open(r) == False{} : Bool}, +eM: {T.mans(M.Ps{w, fds}, r) == T.Man{ps2, fa} : T.Man}) -> {S10.fdn(ps2) == M.flen(fds) : Nat}:
  +e1 = Equal.cong(T.Man, Nat, z => S10.fdn(T.ma_ps(z)), T.mans(M.Ps{w, fds}, r), T.Man{ps2, fa}, eM)
  Equal.trans(Nat, S10.fdn(ps2), S10.fdn(T.ma_ps(T.mans(M.Ps{w, fds}, r))), M.flen(fds), Equal.sym(Nat, S10.fdn(T.ma_ps(T.mans(M.Ps{w, fds}, r))), S10.fdn(ps2), e1), S10.FLQ(r, w, fds, hq))

def NF(+n: Nat, +a: Nat, +h: {n == a : Nat}, +hf: {Tar.fd_fits(a) == False{} : Bool}) -> {Tar.fd_fits(n) == False{} : Bool}:
  Equal.trans(Bool, Tar.fd_fits(n), Tar.fd_fits(a), False{}, Equal.cong(Nat, Bool, z => Tar.fd_fits(z), n, a, h), hf)

def MFO(q: T.Rq, +fa: T.Ans, +hq: {S10.is_open(q) == False{} : Bool}) -> {Tar.m_fits(q, fa) == True{} : Bool}:
  match q:
    case T.QOpen{+d, +n, +fl, +md}:
      Arr.C1.Bool.clash.ft({Tar.m_fits(T.QOpen{d, n, fl, md}, fa) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hq))
    case T.QMkdir{d, n, md}:
      {==}
    case T.QUnlink{d, n, rm}:
      {==}
    case T.QSymlink{t, d, n}:
      {==}
    case T.QLink{od, on, d, n}:
      {==}
    case T.QMknod{d, n, k, md, x, y}:
      {==}
    case T.QWrite{fd, bs}:
      {==}
    case T.QClose{fd}:
      {==}
    case T.QFMeta{fd, ch, u, g, md, t, x}:
      {==}
    case T.QLMeta{d, n, ch, u, g, cm, md, t, x}:
      {==}
    case T.QWho{}:
      {==}
    case T.QUid{n}:
      {==}
    case T.QGid{n}:
      {==}

# a call that is no open: the mode after it
def OMOD.b(b: Bool, +r: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +ps2: M.Ps, +fa: T.Ans, +xr: T.Xr, +hq: {S10.is_open(r) == False{} : Bool},
    +eM: {T.mans(M.Ps{w, fds}, r) == T.Man{ps2, fa} : T.Man}, hb: mdb(b, M.Ps{w, fds}, X6.xps(xr))) -> md(ps2, T.xstep(xr, r)):
  match b:
    case True{}:
      (True{}, XST(xr, r, M.Ps{w, fds}, ps2, fa, hb, eM))
    case False{}:
      (False{}, NF(S10.fdn(ps2), M.flen(fds), FDO(r, w, fds, ps2, fa, hq, eM), hb))

def OMOD(+r: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +ps2: M.Ps, +fa: T.Ans, +xr: T.Xr, +hq: {S10.is_open(r) == False{} : Bool},
    +eM: {T.mans(M.Ps{w, fds}, r) == T.Man{ps2, fa} : T.Man}, hm: md(M.Ps{w, fds}, xr)) -> md(ps2, T.xstep(xr, r)):
  match hm:
    case (b, hb):
      OMOD.b(b, r, w, fds, ps2, fa, xr, hq, eM, hb)

# An fs call that is no open
# --------------------------

def mvt(-m: T.Man) -> Type:
  Sigma<&1, &1, M.Ps, p => Sigma<&1, &1, T.Ans, a => {m == T.Man{p, a} : T.Man}>>

def OM_O.m(+r: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, c: mvt(T.mans(M.Ps{w, fds}, r)),
    st: Tar.St, +w0: Fs.World, +xr: T.Xr, +hq: {S10.is_open(r) == False{} : Bool}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr},
    h: @+v: Tar.Av -> Unit -> X11.nxg(T.xstep(xr, r), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_om(T.mans(M.Ps{w, fds}, r), r, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match c:
    case (+ps2, q1):
      match q1:
        case (+fa, +eM):
          %Equal.sym(T.Man, T.mans(M.Ps{w, fds}, r), T.Man{ps2, fa}, eM) : MP(w0, Tar.Mt{st, Tar.m_om(_, r, M.Ps{w, fds}, inp, out, th, tr, ms, log)})
          %Equal.sym(Bool, Tar.m_fits(r, fa), True{}, MFO(r, fa, hq)) : MP(w0, Tar.Mt{st, Tar.m_omf(_, ps2, fa, r, M.Ps{w, fds}, inp, out, th, tr, ms, log)})
          PACK(v => Unit, Tar.m_omf(True{}, ps2, fa, r, M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, T.xstep(xr, r), {==},
            Equal.cong(T.Xr, T.Xr, z => T.xstep(z, r), T.xrun(tr, w0), xr, ht), OMOD(r, w, fds, ps2, fa, xr, hq, eM, hm), Unit{}, h)

def OM_O(+r: T.Rq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    st: Tar.St, +w0: Fs.World, +xr: T.Xr, +hq: {S10.is_open(r) == False{} : Bool}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr},
    h: @+v: Tar.Av -> Unit -> X11.nxg(T.xstep(xr, r), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_om(T.mans(M.Ps{w, fds}, r), r, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  OM_O.m(r, w, fds, inp, out, th, tr, ms, log, MV(T.mans(M.Ps{w, fds}, r)), st, w0, xr, hq, hm, ht, h)

# Tar x's two opens
# -----------------

def flb(b: Bool) -> M.Fl:
  Bool.pick(M.Fl, b, M.fl_dir(), M.fl_new())

def mdv(b: Bool) -> U32:
  Bool.pick(U32, b, 0, 384)

def ro(+b: Bool, +D: M.Dir, +nm: String) -> T.Rq:
  T.QOpen{D, nm, flb(b), mdv(b)}

def OSHB(b: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +D: M.Dir, +nm: String) -> {S10.osh(M.openat(M.Ps{w, fds}, D, nm, flb(b), mdv(b)), M.flen(fds)) == True{} : Bool}:
  match b:
    case True{}:
      S10.OSH_DIR(w, fds, D, nm)
    case False{}:
      S10.OSH_NEW(w, fds, D, nm)

# a failed call's answer has a kind that is not 0
def AKE(e: M.Er, +fd: U32, +r: T.Rq, +xr: T.Xr) -> X11.ak(U32.is_eq(Tar.er_kind(e), 0), fd, r, xr):
  match e:
    case M.ENoEnt{}:
      Unit{}
    case M.EExist{}:
      Unit{}
    case M.ENotDir{}:
      Unit{}
    case M.ENotEmpty{}:
      Unit{}
    case M.EIsDir{}:
      Unit{}
    case M.EOther{}:
      Unit{}

# the model's open failed
def HAE(+b: Bool, +D: M.Dir, +nm: String, +fa: T.Ans, +xr: T.Xr, +e: M.Er, +er: {T.a_rs(fa) == M.RErr{e} : M.Rs}, +w: Fs.World) -> X11.aoko(ro(b, D, nm), xr, X.view(Tar.m_ans(ro(b, D, nm), fa, w))):
  %Equal.sym(M.Rs, T.a_rs(fa), M.RErr{e}, er) : X11.aoko(ro(b, D, nm), xr, X.view(Tar.rs_kv(_)))
  AKE(e, Tar.er_no(e), ro(b, D, nm), xr)

def MDE.f(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ps2: M.Ps, +fa: T.Ans, +e: M.Er, +er: {T.a_rs(fa) == M.RErr{e} : M.Rs},
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, +hn: {Tar.fd_fits(M.flen(fds)) == False{} : Bool}) -> {Tar.fd_fits(S10.fdn(ps2)) == False{} : Bool}:
  mb1 = S10.MB_OPEN(M.openat(M.Ps{w, fds}, D, nm, flb(b), mdv(b)), w, fds, D, nm, flb(b), mdv(b), inp, out, th, tr, ms, log, OSHB(b, w, fds, D, nm), hn)
  mb2 = S7.TR(T.Man, z => {S10.mrb(Tar.m_om(z, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}, T.mans(M.Ps{w, fds}, ro(b, D, nm)), T.Man{ps2, fa}, eM, mb1)
  mb3 = S7.TR(M.Rs, z => {S10.mrb(Tar.m_omf(Tar.rs_fits(z), ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log), M.flen(fds)) == True{} : Bool}, T.a_rs(fa), M.RErr{e}, er, mb2)
  he = F1.andr(S10.ans_fail(Tar.m_ans(ro(b, D, nm), fa, M.ps_w(ps2))), Nat.is_eq(S10.fdn(ps2), M.flen(fds)), mb3)
  NF(S10.fdn(ps2), M.flen(fds), Pk.eq.true(S10.fdn(ps2), M.flen(fds), he), hn)

def MDE.b(mb: Bool, +b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ps2: M.Ps, +fa: T.Ans, +xr: T.Xr, +e: M.Er, +er: {T.a_rs(fa) == M.RErr{e} : M.Rs},
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, hb: mdb(mb, M.Ps{w, fds}, X6.xps(xr))) -> md(ps2, T.xstep(xr, ro(b, D, nm))):
  match mb:
    case True{}:
      (True{}, XST(xr, ro(b, D, nm), M.Ps{w, fds}, ps2, fa, hb, eM))
    case False{}:
      (False{}, MDE.f(b, D, nm, w, fds, inp, out, th, tr, ms, log, ps2, fa, e, er, eM, hb))

def MDE(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ps2: M.Ps, +fa: T.Ans, +xr: T.Xr, +e: M.Er, +er: {T.a_rs(fa) == M.RErr{e} : M.Rs},
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, hm: md(M.Ps{w, fds}, xr)) -> md(ps2, T.xstep(xr, ro(b, D, nm))):
  match hm:
    case (mb, hb):
      MDE.b(mb, b, D, nm, w, fds, inp, out, th, tr, ms, log, ps2, fa, xr, e, er, eM, hb)

# the model's open gave n, which fits: mode A goes on (mode B cannot be)
def EQA(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +ps2: M.Ps, +fa: T.Ans, +xr: T.Xr, +n: Nat, +er: {T.a_rs(fa) == M.ROk{n} : M.Rs},
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, +hb: {M.Ps{w, fds} == X6.xps(xr) : M.Ps}) -> {T.a_rs(T.ma_a(T.mans(X6.xps(xr), ro(b, D, nm)))) == M.ROk{n} : M.Rs}:
  +e1 = Equal.cong(M.Ps, M.Rs, z => T.a_rs(T.ma_a(T.mans(z, ro(b, D, nm)))), X6.xps(xr), M.Ps{w, fds}, Equal.sym(M.Ps, M.Ps{w, fds}, X6.xps(xr), hb))
  Equal.trans(M.Rs, T.a_rs(T.ma_a(T.mans(X6.xps(xr), ro(b, D, nm)))), T.a_rs(T.ma_a(T.mans(M.Ps{w, fds}, ro(b, D, nm)))), M.ROk{n}, e1, Equal.trans(M.Rs, T.a_rs(T.ma_a(T.mans(M.Ps{w, fds}, ro(b, D, nm)))), T.a_rs(fa), M.ROk{n}, Equal.cong(T.Man, M.Rs, z => T.a_rs(T.ma_a(z)), T.mans(M.Ps{w, fds}, ro(b, D, nm)), T.Man{ps2, fa}, eM), er))

def HAO(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +ps2: M.Ps, +fa: T.Ans, +xr: T.Xr, +n: Nat, +er: {T.a_rs(fa) == M.ROk{n} : M.Rs},
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, +hb: {M.Ps{w, fds} == X6.xps(xr) : M.Ps}, +ef: {Tar.fd_fits(n) == True{} : Bool}, +w2: Fs.World)
    -> X11.aoko(ro(b, D, nm), xr, X.view(Tar.m_ans(ro(b, D, nm), fa, w2))):
  %Equal.sym(M.Rs, T.a_rs(fa), M.ROk{n}, er) : X11.aoko(ro(b, D, nm), xr, X.view(Tar.rs_kv(_)))
  (n, ({==}, (EQA(b, D, nm, w, fds, ps2, fa, xr, n, er, eM, hb), ef)))

def OPA(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ps2: M.Ps, +fa: T.Ans, +n: Nat, +ef: {Tar.fd_fits(n) == True{} : Bool},
    +er: {T.a_rs(fa) == M.ROk{n} : M.Rs}, +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, +hb: {M.Ps{w, fds} == X6.xps(xr) : M.Ps}, +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_omf(True{}, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  PACK(v => X11.aoko(ro(b, D, nm), xr, v), Tar.m_omf(True{}, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, T.xstep(xr, ro(b, D, nm)), {==}, Equal.cong(T.Xr, T.Xr, z => T.xstep(z, ro(b, D, nm)), T.xrun(tr, w0), xr, ht),
    (True{}, XST(xr, ro(b, D, nm), M.Ps{w, fds}, ps2, fa, hb, eM)), HAO(b, D, nm, w, fds, ps2, fa, xr, n, er, eM, hb, ef, M.ps_w(ps2)), h)

def OPB(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +ps2: M.Ps, +fa: T.Ans, +n: Nat, +ef: {Tar.fd_fits(n) == True{} : Bool},
    +er: {T.a_rs(fa) == M.ROk{n} : M.Rs}, +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, +hn: {Tar.fd_fits(M.flen(fds)) == False{} : Bool}) -> {False{} == True{} : Bool}:
  +hf = NF(n, M.flen(fds), S10.OSV(M.openat(M.Ps{w, fds}, D, nm, flb(b), mdv(b)), M.flen(fds), n, OSHB(b, w, fds, D, nm), Equal.trans(M.Rs, T.a_rs(T.ma_a(T.mans(M.Ps{w, fds}, ro(b, D, nm)))), T.a_rs(fa), M.ROk{n}, Equal.cong(T.Man, M.Rs, z => T.a_rs(T.ma_a(z)), T.mans(M.Ps{w, fds}, ro(b, D, nm)), T.Man{ps2, fa}, eM), er)), hn)
  Equal.trans(Bool, False{}, Tar.fd_fits(n), True{}, Equal.sym(Bool, Tar.fd_fits(n), False{}, hf), ef)

def OPT.b(mb: Bool, +b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ps2: M.Ps, +fa: T.Ans, +n: Nat, +ef: {Tar.fd_fits(n) == True{} : Bool},
    +er: {T.a_rs(fa) == M.ROk{n} : M.Rs}, +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, hb: mdb(mb, M.Ps{w, fds}, X6.xps(xr)), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_omf(True{}, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match mb:
    case True{}:
      OPA(b, D, nm, w, fds, inp, out, th, tr, ms, log, st, w0, xr, ps2, fa, n, ef, er, eM, hb, ht, h)
    case False{}:
      Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_omf(True{}, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}), OPB(b, D, nm, w, fds, ps2, fa, n, ef, er, eM, hb))

def OPF(ok: Bool, +b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ps2: M.Ps, +fa: T.Ans, +n: Nat, +ef: {Tar.fd_fits(n) == ok : Bool},
    +er: {T.a_rs(fa) == M.ROk{n} : M.Rs}, +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_omf(ok, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match ok:
    case True{}:
      match hm:
        case (mb, hb):
          OPT.b(mb, b, D, nm, w, fds, inp, out, th, tr, ms, log, st, w0, xr, ps2, fa, n, ef, er, eM, hb, ht, h)
    case False{}:
      PACK(v => X11.aoko(ro(b, D, nm), xr, v), Tar.m_omf(False{}, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, T.xstep(xr, ro(b, D, nm)), {==}, Equal.cong(T.Xr, T.Xr, z => T.xstep(z, ro(b, D, nm)), T.xrun(tr, w0), xr, ht),
        (False{}, S10.AB(M.openat(M.Ps{w, fds}, D, nm, flb(b), mdv(b)), fds, n, OSHB(b, w, fds, D, nm), Equal.trans(M.Rs, T.a_rs(T.ma_a(T.mans(M.Ps{w, fds}, ro(b, D, nm)))), T.a_rs(fa), M.ROk{n}, Equal.cong(T.Man, M.Rs, z => T.a_rs(T.ma_a(z)), T.mans(M.Ps{w, fds}, ro(b, D, nm)), T.Man{ps2, fa}, eM), er), ef)), Unit{}, h)

def OPR(rs: M.Rs, +b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ps2: M.Ps, +fa: T.Ans, +er: {T.a_rs(fa) == rs : M.Rs},
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_omf(Tar.rs_fits(rs), ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match rs:
    case M.ROk{+n}:
      OPF(Tar.fd_fits(n), b, D, nm, w, fds, inp, out, th, tr, ms, log, st, w0, xr, ps2, fa, n, {==}, er, eM, hm, ht, h)
    case M.RErr{+e}:
      PACK(v => X11.aoko(ro(b, D, nm), xr, v), Tar.m_omf(True{}, ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, T.xstep(xr, ro(b, D, nm)), {==}, Equal.cong(T.Xr, T.Xr, z => T.xstep(z, ro(b, D, nm)), T.xrun(tr, w0), xr, ht),
        MDE(b, D, nm, w, fds, inp, out, th, tr, ms, log, ps2, fa, xr, e, er, eM, hm), HAE(b, D, nm, fa, xr, e, er, M.ps_w(ps2)), h)

def rst(-fa: T.Ans) -> Type:
  Sigma<&1, &1, M.Rs, y => {T.a_rs(fa) == y : M.Rs}>

def OPS(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +ps2: M.Ps, +fa: T.Ans, c1: rst(fa), st: Tar.St, +w0: Fs.World, +xr: T.Xr,
    +eM: {T.mans(M.Ps{w, fds}, ro(b, D, nm)) == T.Man{ps2, fa} : T.Man}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_omf(Tar.rs_fits(T.a_rs(fa)), ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match c1:
    case (+rs, +er):
      %Equal.sym(M.Rs, T.a_rs(fa), rs, er) : MP(w0, Tar.Mt{st, Tar.m_omf(Tar.rs_fits(_), ps2, fa, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)})
      OPR(rs, b, D, nm, w, fds, inp, out, th, tr, ms, log, st, w0, xr, ps2, fa, er, eM, hm, ht, h)

def OM_P.m(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, c: mvt(T.mans(M.Ps{w, fds}, ro(b, D, nm))), st: Tar.St, +w0: Fs.World, +xr: T.Xr, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_om(T.mans(M.Ps{w, fds}, ro(b, D, nm)), ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match c:
    case (+ps2, q1):
      match q1:
        case (+fa, +eM):
          %Equal.sym(T.Man, T.mans(M.Ps{w, fds}, ro(b, D, nm)), T.Man{ps2, fa}, eM) : MP(w0, Tar.Mt{st, Tar.m_om(_, ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)})
          OPS(b, D, nm, w, fds, inp, out, th, tr, ms, log, ps2, fa, RS(T.a_rs(fa)), st, w0, xr, eM, hm, ht, h)

# an open of tar x's (b: which), answered by the model
def OM_P(+b: Bool, +D: M.Dir, +nm: String, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_om(T.mans(M.Ps{w, fds}, ro(b, D, nm)), ro(b, D, nm), M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  OM_P.m(b, D, nm, w, fds, inp, out, th, tr, ms, log, MV(T.mans(M.Ps{w, fds}, ro(b, D, nm))), st, w0, xr, hm, ht, h)

# A data write; a file's size; an fs call that is no open, from the list
# --------------------------------------------------------------------

def OMW.m(a: Array<U32>, +r: T.Rq, +hq: {S10.is_open(r) == False{} : Bool}, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, c: mvt(T.mans(M.Ps{w, fds}, r)), st: Tar.St, +w0: Fs.World, +xr: T.Xr,
    hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> Unit -> X11.nxg(T.xstep(xr, r), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_omw(T.mans(M.Ps{w, fds}, r), a, r, inp, out, th, tr, ms, log)}):
  match c:
    case (+ps2, q1):
      match q1:
        case (+fa, +eM):
          %Equal.sym(T.Man, T.mans(M.Ps{w, fds}, r), T.Man{ps2, fa}, eM) : MP(w0, Tar.Mt{st, Tar.m_omw(_, a, r, inp, out, th, tr, ms, log)})
          PACK(v => Unit, Tar.m_omw(T.Man{ps2, fa}, a, r, inp, out, th, tr, ms, log), st, w0, T.xstep(xr, r), {==},
            Equal.cong(T.Xr, T.Xr, z => T.xstep(z, r), T.xrun(tr, w0), xr, ht), OMOD(r, w, fds, ps2, fa, xr, hq, eM, hm), Unit{}, h)

def OMW(rb: Tar.Rb, +fd: U32, os: Tar.Oq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ho: {oqm(os) == True{} : Bool}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr},
    h: @+v: Tar.Av -> Unit -> @+bs: List<&2, U32> -> X11.nxg(T.xstep(xr, T.QWrite{U32.to_nat(fd), bs}), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_q(Tar.fq_write(fd, rb), os, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match rb:
    case Tar.Rb{a, +o}:
      match os:
        case Tar.OqM{}:
          OMW.m(a, T.QWrite{U32.to_nat(fd), List.reverse(&2, U32, o)}, {==}, w, fds, inp, out, th, tr, ms, log, MV(T.mans(M.Ps{w, fds}, T.QWrite{U32.to_nat(fd), List.reverse(&2, U32, o)})), st, w0, xr, hm, ht,
            +v => u => h(v, u, List.reverse(&2, U32, o)))
        case Tar.OqL{as}:
          Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_q(Tar.fq_write(fd, Tar.Rb{a, o}), Tar.OqL{as}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), ho)
        case Tar.OqY{n}:
          Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_q(Tar.fq_write(fd, Tar.Rb{a, o}), Tar.OqY{n}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), ho)

def MSZ(f: Maybe<&2, List<&2, U32>>, os: Tar.Oq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ho: {oqm(os) == True{} : Bool}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr},
    h: @+v: Tar.Av -> Unit -> X11.nxg(xr, st, v)) -> MP(w0, Tar.Mt{st, Tar.m_size(f, os, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match f:
    case Some{bs}:
      PACK(v => Unit, Tar.m_size(Some{bs}, os, M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, xr, ho, ht, hm, Unit{}, h)
    case None{}:
      PACK(v => Unit, Tar.m_size(None{}, os, M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, xr, ho, ht, hm, Unit{}, h)

# a fill (tar c's QFill): the bytes all there or the run ends; the process state stays
def MGT(full: Bool, +bs: List<&2, U32>, a: Array<U32>, +start: U32, os: Tar.Oq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ho: {oqm(os) == True{} : Bool}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr},
    h: @+v: Tar.Av -> Unit -> X11.nxg(xr, st, v)) -> MP(w0, Tar.Mt{st, Tar.m_got(full, bs, a, start, os, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match full:
    case True{}:
      PACK(v => Unit, Tar.m_got(True{}, bs, a, start, os, M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, xr, ho, ht, hm, Unit{}, h)
    case False{}:
      PACK(v => Unit, Tar.m_got(False{}, bs, a, start, os, M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, xr, ho, ht, hm, Unit{}, h)

def MFL(f: Maybe<&2, List<&2, U32>>, +off: U64.U64, a: Array<U32>, +start: U32, +n: U32, os: Tar.Oq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ho: {oqm(os) == True{} : Bool}, hm: md(M.Ps{w, fds}, xr), +ht: {T.xrun(tr, w0) == xr : T.Xr},
    h: @+v: Tar.Av -> Unit -> X11.nxg(xr, st, v)) -> MP(w0, Tar.Mt{st, Tar.m_fill(f, off, a, start, n, os, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match f:
    case Some{+d}:
      +bs = List.take(&2, U32, List.drop(&2, U32, d, U64.to_nat(off)), U32.to_nat(n))
      MGT(U32.is_eq(Tar.llen(bs, 0), n), bs, a, start, os, w, fds, inp, out, th, tr, ms, log, st, w0, xr, ho, hm, ht, h)
    case None{}:
      PACK(v => Unit, Tar.m_fill(None{}, off, a, start, n, os, M.Ps{w, fds}, inp, out, th, tr, ms, log), st, w0, xr, ho, ht, hm, Unit{}, h)

def MQR(+r: T.Rq, +hq: {S10.is_open(r) == False{} : Bool}, os: Tar.Oq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ho: {oqm(os) == True{} : Bool}, hm: md(M.Ps{w, fds}, xr),
    +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> Unit -> X11.nxg(T.xstep(xr, r), st, v)) -> MP(w0, Tar.Mt{st, Tar.m_q(Tar.FqRq{r}, os, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match os:
    case Tar.OqM{}:
      OM_O(r, w, fds, inp, out, th, tr, ms, log, st, w0, xr, hq, hm, ht, h)
    case Tar.OqL{as}:
      Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_q(Tar.FqRq{r}, Tar.OqL{as}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), ho)
    case Tar.OqY{n}:
      Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_q(Tar.FqRq{r}, Tar.OqY{n}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), ho)

def MQO(+b: Bool, +D: M.Dir, +nm: String, os: Tar.Oq, +w: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, T.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, st: Tar.St, +w0: Fs.World, +xr: T.Xr, +ho: {oqm(os) == True{} : Bool}, hm: md(M.Ps{w, fds}, xr),
    +ht: {T.xrun(tr, w0) == xr : T.Xr}, h: @+v: Tar.Av -> X11.aoko(ro(b, D, nm), xr, v) -> X11.nxg(T.xstep(xr, ro(b, D, nm)), st, v))
    -> MP(w0, Tar.Mt{st, Tar.m_q(Tar.FqRq{ro(b, D, nm)}, os, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match os:
    case Tar.OqM{}:
      OM_P(b, D, nm, w, fds, inp, out, th, tr, ms, log, st, w0, xr, hm, ht, h)
    case Tar.OqL{as}:
      Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_q(Tar.FqRq{ro(b, D, nm)}, Tar.OqL{as}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), ho)
    case Tar.OqY{n}:
      Arr.C1.Bool.clash.ft(MP(w0, Tar.Mt{st, Tar.m_q(Tar.FqRq{ro(b, D, nm)}, Tar.OqY{n}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), ho)
