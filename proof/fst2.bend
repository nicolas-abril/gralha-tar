# The machine answered by the model is fs_apply (MODEL): each machine
# def, run on the model's oracle OM{ps}, projects (kps, kch, ktx) to the
# fsm.bend def it mirrors. One difference: the machine cleans names with
# T.tclean (NUL bytes rejected), fsm with M.clean; the lemma assumes they
# agree on the entries' names and link targets (ents_ok).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr

# Projections
# -----------

def kps(k: T.Kst) -> Maybe<&2, M.Ps>:
  match k:
    case T.Kst{T.OM{ps}, tr}:
      Some{ps}
    case T.Kst{T.OA{as}, tr}:
      None{}

def chok(m: Maybe<&2, M.Ps>, +d: M.Dir) -> Maybe<&2, M.Ch>:
  match m:
    case None{}:
      None{}
    case Some{ps}:
      Some{M.ChOk{ps, d}}

def chbad(m: Maybe<&2, M.Ps>) -> Maybe<&2, M.Ch>:
  match m:
    case None{}:
      None{}
    case Some{ps}:
      Some{M.ChBad{ps}}

def kch(t: T.Tch) -> Maybe<&2, M.Ch>:
  match t:
    case T.TOk{k, d}:
      chok(kps(k), d)
    case T.TBad{k}:
      chbad(kps(k))

def xsm(m: Maybe<&2, M.Ps>, +dfs: List<&2, M.Df>) -> Maybe<&2, M.Xs>:
  match m:
    case None{}:
      None{}
    case Some{ps}:
      Some{M.Xs{ps, dfs}}

def ktx(x: T.Tx) -> Maybe<&2, M.Xs>:
  match x:
    case T.Tx{k, dfs}:
      xsm(kps(k), dfs)

# what ask gives on the model
def kan_m(+ps: M.Ps, +q: T.Rq, +tr: List<&2, T.Ev>) -> T.Kan:
  T.Kan{T.Kst{T.OM{T.ma_ps(T.mans(ps, q))}, T.Ev{q, T.ma_a(T.mans(ps, q))} <> tr}, T.ma_a(T.mans(ps, q))}

# ... for a call's result p
def kan_p(+p: M.Pr, +tr: List<&2, T.Ev>) -> T.Kan:
  T.Kan{T.Kst{T.OM{T.ma_ps(T.ma_pr(p))}, tr}, T.ma_a(T.ma_pr(p))}

def ev_tr(+ps: M.Ps, +q: T.Rq, +tr: List<&2, T.Ev>) -> List<&2, T.Ev>:
  T.Ev{q, T.ma_a(T.mans(ps, q))} <> tr

# Maybe
# -----

def mis(-B: Data, m: Maybe<&2, B>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      True{}

def mget(-B: Data, m: Maybe<&2, B>, +d: B) -> B:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def NOS(-A: Type, -B: Data, +b: B, +h: {None{} == Some{b} : Maybe<&2, B>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, B>, Bool, m => mis(B, m), None{}, Some{b}, h))

def SI(-B: Data, +a: B, +b: B, +h: {Some{a} == Some{b} : Maybe<&2, B>}) -> {a == b : B}:
  Equal.cong(Maybe<&2, B>, B, m => mget(B, m, a), Some{a}, Some{b}, h)

def MPS(p: M.Pr) -> {T.ma_ps(T.ma_pr(p)) == M.pr_ps(p) : M.Ps}:
  match p:
    case M.Pr{ps, r}:
      {==}

def SMPS(+p: M.Pr) -> {Some{T.ma_ps(T.ma_pr(p))} == Some{M.pr_ps(p)} : Maybe<&2, M.Ps>}:
  Equal.cong(M.Ps, Maybe<&2, M.Ps>, z => Some{z}, T.ma_ps(T.ma_pr(p)), M.pr_ps(p), MPS(p))

def ASKE(k: T.Kst, +ps: M.Ps, +q: T.Rq, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {T.ask(k, q) == kan_m(ps, q, T.k_tr(k)) : T.Kan}:
  match k:
    case T.Kst{T.OA{as}, tr}:
      NOS({T.ask(T.Kst{T.OA{as}, tr}, q) == kan_m(ps, q, tr) : T.Kan}, M.Ps, ps, h)
    case T.Kst{T.OM{+p0}, +tr}:
      Equal.cong(M.Ps, T.Kan, z => kan_m(z, q, tr), p0, ps, SI(M.Ps, p0, ps, h))

def KPS(k: T.Kst, +ps: M.Ps, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {T.k_ps(k) == ps : M.Ps}:
  match k:
    case T.Kst{T.OA{as}, tr}:
      NOS({T.k_ps(T.Kst{T.OA{as}, tr}) == ps : M.Ps}, M.Ps, ps, h)
    case T.Kst{T.OM{+p0}, +tr}:
      SI(M.Ps, p0, ps, h)

# Names
# -----

def mseq(a: Maybe<&2, List<&2, String>>, b: Maybe<&2, List<&2, String>>) -> Bool:
  match a, b:
    case None{}, None{}:
      True{}
    case Some{x}, Some{y}:
      M.seq(x, y)
    case _, _:
      False{}

def same_cl(+p: String) -> Bool:
  mseq(T.tclean(p), M.clean(p))

def k_ok(e: Fs.EKind) -> Bool:
  match e:
    case Fs.ELink{to}:
      same_cl(to)
    case _:
      True{}

# every entry's name (and link target) cleans the same both ways
def ents_ok(xs: List<&2, Fs.Xe>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Fs.Xe{Fs.Ent{p, e}, un, gn}, t}:
      Bool.and(Bool.and(same_cl(p), k_ok(e)), ents_ok(t))

def SEQS(xs: List<&2, String>, ys: List<&2, String>, +h: {M.seq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, String>}:
  match xs, ys:
    case Nil{}, Nil{}:
      {==}
    case Nil{}, Con{b, u}:
      Arr.C1.Bool.clash.ft({[] == b <> u : List<&2, String>}, h)
    case Con{a, t}, Nil{}:
      Arr.C1.Bool.clash.ft({a <> t == [] : List<&2, String>}, h)
    case Con{+a, +t}, Con{+b, +u}:
      +ea = F1.seqs(a, b, F1.andl(String.eq(a, b), M.seq(t, u), h))
      +et = SEQS(t, u, F1.andr(String.eq(a, b), M.seq(t, u), h))
      Equal.trans(List<&2, String>, a <> t, b <> t, b <> u,
        Equal.cong(String, List<&2, String>, z => z <> t, a, b, ea),
        Equal.cong(List<&2, String>, List<&2, String>, z => b <> z, t, u, et))

def MSEQ(a: Maybe<&2, List<&2, String>>, b: Maybe<&2, List<&2, String>>, +h: {mseq(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, List<&2, String>>}:
  match a, b:
    case None{}, None{}:
      {==}
    case None{}, Some{y}:
      Arr.C1.Bool.clash.ft({None{} == Some{y} : Maybe<&2, List<&2, String>>}, h)
    case Some{x}, None{}:
      Arr.C1.Bool.clash.ft({Some{x} == None{} : Maybe<&2, List<&2, String>>}, h)
    case Some{+x}, Some{+y}:
      Equal.cong(List<&2, String>, Maybe<&2, List<&2, String>>, z => Some{z}, x, y, SEQS(x, y, h))

def SCL(+p: String, +h: {same_cl(p) == True{} : Bool}) -> {T.tclean(p) == M.clean(p) : Maybe<&2, List<&2, String>>}:
  MSEQ(T.tclean(p), M.clean(p), h)

# Closing, reaching a directory
# -----------------------------

def KCLOSE(+k: T.Kst, +ps: M.Ps, d: M.Dir, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.kclose_dir(k, d)) == Some{M.close_dir(ps, d)} : Maybe<&2, M.Ps>}:
  match d:
    case M.DCwd{}:
      h
    case M.DFd{+fd}:
      Equal.trans(Maybe<&2, M.Ps>, kps(T.ka_k(T.ask(k, T.QClose{fd}))), Some{T.ma_ps(T.ma_pr(M.close(ps, fd)))}, Some{M.pr_ps(M.close(ps, fd))},
        Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.ka_k(z)), T.ask(k, T.QClose{fd}), kan_m(ps, T.QClose{fd}, T.k_tr(k)), ASKE(k, ps, T.QClose{fd}, h)),
        SMPS(M.close(ps, fd)))

def ECH_RE(p: M.Pr, +tr: List<&2, T.Ev>, +d: M.Dir) -> {kch(T.tch_re(kan_p(p, tr), d)) == Some{M.ch_re(p, d)} : Maybe<&2, M.Ch>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{+fd}:
          Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, m => chok(m, M.DFd{fd}), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==}))
        case M.RErr{e}:
          Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, m => chbad(m), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==}))

def ECH_MK(p: M.Pr, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String) -> {kch(T.tch_mk(kan_p(p, tr), d, c)) == Some{M.ch_mk(p, d, c)} : Maybe<&2, M.Ch>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{v}:
          ECH_RE(M.openat(ps, d, c, M.fl_dir(), 0), ev_tr(ps, T.QOpen{d, c, M.fl_dir(), 0}, tr), d)
        case M.RErr{e}:
          Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, m => chbad(m), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==}))

def ECH_BAD(+ps: M.Ps, +tr: List<&2, T.Ev>, +d: M.Dir) -> {chbad(kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d))) == Some{M.ChBad{M.close_dir(ps, d)}} : Maybe<&2, M.Ch>}:
  Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, m => chbad(m), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==}))

def ECH_E(e: M.Er, mk: Bool, +ps: M.Ps, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String) -> {kch(T.tch_open_r(M.RErr{e}, T.Kst{T.OM{ps}, tr}, mk, d, c)) == Some{M.ch_open(M.Pr{ps, M.RErr{e}}, mk, d, c)} : Maybe<&2, M.Ch>}:
  match e, mk:
    case M.ENoEnt{}, True{}:
      ECH_MK(M.mkdirat(ps, d, c, 511), ev_tr(ps, T.QMkdir{d, c, 511}, tr), d, c)
    case M.ENoEnt{}, False{}:
      ECH_BAD(ps, tr, d)
    case M.EExist{}, True{}:
      ECH_BAD(ps, tr, d)
    case M.EExist{}, False{}:
      ECH_BAD(ps, tr, d)
    case M.ENotDir{}, True{}:
      ECH_BAD(ps, tr, d)
    case M.ENotDir{}, False{}:
      ECH_BAD(ps, tr, d)
    case M.ENotEmpty{}, True{}:
      ECH_BAD(ps, tr, d)
    case M.ENotEmpty{}, False{}:
      ECH_BAD(ps, tr, d)
    case M.EIsDir{}, True{}:
      ECH_BAD(ps, tr, d)
    case M.EIsDir{}, False{}:
      ECH_BAD(ps, tr, d)
    case M.EOther{}, True{}:
      ECH_BAD(ps, tr, d)
    case M.EOther{}, False{}:
      ECH_BAD(ps, tr, d)

def ECH_OPEN(p: M.Pr, mk: Bool, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String) -> {kch(T.tch_open(kan_p(p, tr), mk, d, c)) == Some{M.ch_open(p, mk, d, c)} : Maybe<&2, M.Ch>}:
  match p, mk:
    case M.Pr{+ps, M.ROk{+fd}}, True{}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, m => chok(m, M.DFd{fd}), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==}))
    case M.Pr{+ps, M.ROk{+fd}}, False{}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, m => chok(m, M.DFd{fd}), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==}))
    case M.Pr{+ps, M.RErr{+e}}, +m:
      ECH_E(e, m, ps, tr, d, c)

def mch(cs: List<&2, String>, m: Maybe<&2, M.Ch>, +mk: Bool) -> Maybe<&2, M.Ch>:
  match m:
    case None{}:
      None{}
    case Some{ch}:
      Some{M.chain(cs, ch, mk)}

def ECHAIN(cs: List<&2, String>, t: T.Tch, +mk: Bool, +ch: M.Ch, +h: {kch(t) == Some{ch} : Maybe<&2, M.Ch>}) -> {kch(T.tchain(cs, t, mk)) == Some{M.chain(cs, ch, mk)} : Maybe<&2, M.Ch>}:
  match cs, t:
    case Nil{}, T.TOk{k, d}:
      match ch:
        case M.ChOk{a, b}:
          h
        case M.ChBad{a}:
          h
    case Nil{}, T.TBad{k}:
      match ch:
        case M.ChOk{a, b}:
          h
        case M.ChBad{a}:
          h
    case Con{+c, +rest}, T.TOk{T.Kst{T.OA{as}, tr}, d}:
      NOS({kch(T.tchain(c <> rest, T.TOk{T.Kst{T.OA{as}, tr}, d}, mk)) == Some{M.chain(c <> rest, ch, mk)} : Maybe<&2, M.Ch>}, M.Ch, ch, h)
    case Con{+c, +rest}, T.TOk{T.Kst{T.OM{+ps}, +tr}, +d}:
      +q = {T.QOpen{d, c, M.fl_dir(), 0} : T.Rq}
      +o = M.openat(ps, d, c, M.fl_dir(), 0)
      +e1 = ECHAIN(rest, T.tch_open(kan_p(o, ev_tr(ps, q, tr)), mk, d, c), mk, M.ch_open(o, mk, d, c), ECH_OPEN(o, mk, ev_tr(ps, q, tr), d, c))
      Equal.trans(Maybe<&2, M.Ch>, kch(T.tchain(c <> rest, T.TOk{T.Kst{T.OM{ps}, tr}, d}, mk)), Some{M.chain(c <> rest, M.ChOk{ps, d}, mk)}, Some{M.chain(c <> rest, ch, mk)},
        e1,
        Equal.cong(M.Ch, Maybe<&2, M.Ch>, z => Some{M.chain(c <> rest, z, mk)}, M.ChOk{ps, d}, ch, SI(M.Ch, M.ChOk{ps, d}, ch, h)))
    case Con{+c, +rest}, T.TBad{T.Kst{T.OA{as}, tr}}:
      NOS({kch(T.tchain(c <> rest, T.TBad{T.Kst{T.OA{as}, tr}}, mk)) == Some{M.chain(c <> rest, ch, mk)} : Maybe<&2, M.Ch>}, M.Ch, ch, h)
    case Con{+c, +rest}, T.TBad{T.Kst{T.OM{+ps}, +tr}}:
      Equal.cong(M.Ch, Maybe<&2, M.Ch>, z => Some{M.chain(c <> rest, z, mk)}, M.ChBad{ps}, ch, SI(M.Ch, M.ChBad{ps}, ch, h))

# Metadata, files
# ---------------

def KFM(+k: T.Kst, +ps: M.Ps, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.tfmeta_x(k, fd, m, un, gn)) == Some{M.fmeta_x(ps, fd, m, un, gn)} : Maybe<&2, M.Ps>}:
  +w = M.ps_w(ps)
  +F = M.fmeta(ps, fd, M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), M.m_mode(m), M.m_mtime(m), M.m_ns(m))
  Equal.trans(Maybe<&2, M.Ps>, kps(T.tfmeta_x(k, fd, m, un, gn)), Some{T.ma_ps(T.ma_pr(M.close(T.ma_ps(T.ma_pr(F)), fd)))}, Some{M.fmeta_x(ps, fd, m, un, gn)},
    Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.tfm1(z, fd, m, un, gn)), T.ask(k, T.QWho{}), kan_m(ps, T.QWho{}, T.k_tr(k)), ASKE(k, ps, T.QWho{}, h)),
    Equal.trans(Maybe<&2, M.Ps>, Some{T.ma_ps(T.ma_pr(M.close(T.ma_ps(T.ma_pr(F)), fd)))}, Some{M.pr_ps(M.close(T.ma_ps(T.ma_pr(F)), fd))}, Some{M.pr_ps(M.close(M.pr_ps(F), fd))},
      SMPS(M.close(T.ma_ps(T.ma_pr(F)), fd)),
      Equal.cong(M.Ps, Maybe<&2, M.Ps>, z => Some{M.pr_ps(M.close(z, fd))}, T.ma_ps(T.ma_pr(F)), M.pr_ps(F), MPS(F))))

def ELM(p: M.Pr, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> {kps(T.tlmeta_x(kan_p(p, tr), d, c, chmod, m, un, gn)) == Some{M.lmeta_x(p, d, c, chmod, m, un, gn)} : Maybe<&2, M.Ps>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{v}:
          +w = M.ps_w(ps)
          SMPS(M.lmetaat(ps, d, c, M.is_root(w), M.x_uid(w, un, m), M.x_gid(w, gn, m), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m)))
        case M.RErr{e}:
          {==}

def EREG(p: M.Pr, +tr: List<&2, T.Ev>, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String) -> {kps(T.treg(kan_p(p, tr), data, m, un, gn)) == Some{M.x_reg_fd(p, data, m, un, gn)} : Maybe<&2, M.Ps>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{+fd}:
          +W = M.write(ps, fd, data)
          KFM(T.Kst{T.OM{T.ma_ps(T.ma_pr(W))}, ev_tr(ps, T.QWrite{fd, data}, tr)}, M.pr_ps(W), fd, m, un, gn, SMPS(W))
        case M.RErr{e}:
          {==}

def ERM(p: M.Pr, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String) -> {kps(T.trm_first(kan_p(p, tr), d, c)) == Some{M.rm_first(p, d, c)} : Maybe<&2, M.Ps>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{v}:
          {==}
        case M.RErr{e}:
          match e:
            case M.EIsDir{}:
              SMPS(M.unlinkat(ps, d, c, True{}))
            case M.ENoEnt{}:
              {==}
            case M.EExist{}:
              {==}
            case M.ENotDir{}:
              {==}
            case M.ENotEmpty{}:
              {==}
            case M.EOther{}:
              {==}

def KUNF(+k: T.Kst, +ps: M.Ps, +d: M.Dir, +c: String, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.tunlink_first(k, d, c)) == Some{M.unlink_first(ps, d, c)} : Maybe<&2, M.Ps>}:
  +q = {T.QUnlink{d, c, False{}} : T.Rq}
  Equal.trans(Maybe<&2, M.Ps>, kps(T.tunlink_first(k, d, c)), kps(T.trm_first(kan_m(ps, q, T.k_tr(k)), d, c)), Some{M.unlink_first(ps, d, c)},
    Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.trm_first(z, d, c)), T.ask(k, q), kan_m(ps, q, T.k_tr(k)), ASKE(k, ps, q, h)),
    ERM(M.unlinkat(ps, d, c, False{}), ev_tr(ps, q, T.k_tr(k)), d, c))

def ELINKCH(t: T.Tch, +ch: M.Ch, +tc: String, +d: M.Dir, +c: String, +h: {kch(t) == Some{ch} : Maybe<&2, M.Ch>}) -> {kps(T.tlink_ch(t, tc, d, c)) == Some{M.x_link_ch(ch, tc, d, c)} : Maybe<&2, M.Ps>}:
  match t:
    case T.TOk{T.Kst{T.OA{as}, tr}, td}:
      NOS({kps(T.tlink_ch(T.TOk{T.Kst{T.OA{as}, tr}, td}, tc, d, c)) == Some{M.x_link_ch(ch, tc, d, c)} : Maybe<&2, M.Ps>}, M.Ch, ch, h)
    case T.TOk{T.Kst{T.OM{+ps}, +tr}, +td}:
      +L = M.linkat(ps, td, tc, d, c)
      +k1 = {T.Kst{T.OM{T.ma_ps(T.ma_pr(L))}, ev_tr(ps, T.QLink{td, tc, d, c}, tr)} : T.Kst}
      Equal.trans(Maybe<&2, M.Ps>, kps(T.kclose_dir(k1, td)), Some{M.x_link_ch(M.ChOk{ps, td}, tc, d, c)}, Some{M.x_link_ch(ch, tc, d, c)},
        KCLOSE(k1, M.pr_ps(L), td, SMPS(L)),
        Equal.cong(M.Ch, Maybe<&2, M.Ps>, z => Some{M.x_link_ch(z, tc, d, c)}, M.ChOk{ps, td}, ch, SI(M.Ch, M.ChOk{ps, td}, ch, h)))
    case T.TBad{T.Kst{T.OA{as}, tr}}:
      NOS({kps(T.tlink_ch(T.TBad{T.Kst{T.OA{as}, tr}}, tc, d, c)) == Some{M.x_link_ch(ch, tc, d, c)} : Maybe<&2, M.Ps>}, M.Ch, ch, h)
    case T.TBad{T.Kst{T.OM{+ps}, tr}}:
      Equal.cong(M.Ch, Maybe<&2, M.Ps>, z => Some{M.x_link_ch(z, tc, d, c)}, M.ChBad{ps}, ch, SI(M.Ch, M.ChBad{ps}, ch, h))

def ELINKS(same: Bool, +tcs: List<&2, String>, +k: T.Kst, +ps: M.Ps, +d: M.Dir, +c: String, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.tlink_s(same, tcs, k, d, c)) == Some{Bool.pick(M.Ps, same, ps, M.x_link_ch(M.chain(M.sinit(tcs), M.ChOk{M.unlink_first(ps, d, c), M.DCwd{}}, False{}), M.slast(tcs), d, c))} : Maybe<&2, M.Ps>}:
  match same:
    case True{}:
      h
    case False{}:
      +t0 = {T.TOk{T.tunlink_first(k, d, c), M.DCwd{}} : T.Tch}
      +c0 = {M.ChOk{M.unlink_first(ps, d, c), M.DCwd{}} : M.Ch}
      +h0 = Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, z => chok(z, M.DCwd{}), kps(T.tunlink_first(k, d, c)), Some{M.unlink_first(ps, d, c)}, KUNF(k, ps, d, c, h))
      ELINKCH(T.tchain(M.sinit(tcs), t0, False{}), M.chain(M.sinit(tcs), c0, False{}), M.slast(tcs), d, c, ECHAIN(M.sinit(tcs), t0, False{}, c0, h0))

def ELINKT(t: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +k: T.Kst, +ps: M.Ps, +d: M.Dir, +c: String, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.tlink_t(t, cs, k, d, c)) == Some{M.x_link_t(t, cs, ps, d, c)} : Maybe<&2, M.Ps>}:
  match t:
    case None{}:
      h
    case Some{+tcs}:
      ELINKS(M.seq(tcs, cs), tcs, k, ps, d, c, h)

def EDEV(root: Bool, +k: T.Kst, +ps: M.Ps, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.tdev_r(root, k, d, c, nk, m, maj, min, un, gn)) == Some{M.x_dev(root, ps, d, c, nk, m, maj, min, un, gn)} : Maybe<&2, M.Ps>}:
  match root:
    case True{}:
      +u = T.tunlink_first(k, d, c)
      +pu = M.unlink_first(ps, d, c)
      +q = {T.QMknod{d, c, nk, 384, maj, min} : T.Rq}
      Equal.trans(Maybe<&2, M.Ps>, kps(T.tlmeta_x(T.ask(u, q), d, c, True{}, m, un, gn)), kps(T.tlmeta_x(kan_m(pu, q, T.k_tr(u)), d, c, True{}, m, un, gn)), Some{M.x_dev(True{}, ps, d, c, nk, m, maj, min, un, gn)},
        Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.tlmeta_x(z, d, c, True{}, m, un, gn)), T.ask(u, q), kan_m(pu, q, T.k_tr(u)), ASKE(u, pu, q, KUNF(k, ps, d, c, h))),
        ELM(M.mknodat(pu, d, c, nk, 384, maj, min), ev_tr(pu, q, T.k_tr(u)), d, c, True{}, m, un, gn))
    case False{}:
      h

def EFILE(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +ps: M.Ps, +d: M.Dir, +c: String, +un: String, +gn: String, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}, +hl: {k_ok(e) == True{} : Bool}) -> {kps(T.tfile(e, cs, k, d, c, un, gn)) == Some{M.x_file(e, cs, ps, d, c, un, gn)} : Maybe<&2, M.Ps>}:
  match e:
    case Fs.EReg{+m, +data}:
      +u = T.tunlink_first(k, d, c)
      +pu = M.unlink_first(ps, d, c)
      +q = {T.QOpen{d, c, M.fl_new(), 384} : T.Rq}
      Equal.trans(Maybe<&2, M.Ps>, kps(T.treg(T.ask(u, q), data, m, un, gn)), kps(T.treg(kan_m(pu, q, T.k_tr(u)), data, m, un, gn)), Some{M.x_file(Fs.EReg{m, data}, cs, ps, d, c, un, gn)},
        Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.treg(z, data, m, un, gn)), T.ask(u, q), kan_m(pu, q, T.k_tr(u)), ASKE(u, pu, q, KUNF(k, ps, d, c, h))),
        EREG(M.openat(pu, d, c, M.fl_new(), 384), ev_tr(pu, q, T.k_tr(u)), data, m, un, gn))
    case Fs.ESym{+m, +t}:
      +u = T.tunlink_first(k, d, c)
      +pu = M.unlink_first(ps, d, c)
      +q = {T.QSymlink{t, d, c} : T.Rq}
      Equal.trans(Maybe<&2, M.Ps>, kps(T.tlmeta_x(T.ask(u, q), d, c, False{}, m, un, gn)), kps(T.tlmeta_x(kan_m(pu, q, T.k_tr(u)), d, c, False{}, m, un, gn)), Some{M.x_file(Fs.ESym{m, t}, cs, ps, d, c, un, gn)},
        Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.tlmeta_x(z, d, c, False{}, m, un, gn)), T.ask(u, q), kan_m(pu, q, T.k_tr(u)), ASKE(u, pu, q, KUNF(k, ps, d, c, h))),
        ELM(M.symlinkat(pu, t, d, c), ev_tr(pu, q, T.k_tr(u)), d, c, False{}, m, un, gn))
    case Fs.EFifo{+m}:
      +u = T.tunlink_first(k, d, c)
      +pu = M.unlink_first(ps, d, c)
      +q = {T.QMknod{d, c, M.NkFifo{}, 384, 0, 0} : T.Rq}
      Equal.trans(Maybe<&2, M.Ps>, kps(T.tlmeta_x(T.ask(u, q), d, c, True{}, m, un, gn)), kps(T.tlmeta_x(kan_m(pu, q, T.k_tr(u)), d, c, True{}, m, un, gn)), Some{M.x_file(Fs.EFifo{m}, cs, ps, d, c, un, gn)},
        Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.tlmeta_x(z, d, c, True{}, m, un, gn)), T.ask(u, q), kan_m(pu, q, T.k_tr(u)), ASKE(u, pu, q, KUNF(k, ps, d, c, h))),
        ELM(M.mknodat(pu, d, c, M.NkFifo{}, 384, 0, 0), ev_tr(pu, q, T.k_tr(u)), d, c, True{}, m, un, gn))
    case Fs.EDev{+m, +b, +x, +y}:
      +q = {T.QWho{} : T.Rq}
      Equal.trans(Maybe<&2, M.Ps>, kps(T.tdev(T.ask(k, q), d, c, M.blk_nk(b), m, x, y, un, gn)), kps(T.tdev(kan_m(ps, q, T.k_tr(k)), d, c, M.blk_nk(b), m, x, y, un, gn)), Some{M.x_file(Fs.EDev{m, b, x, y}, cs, ps, d, c, un, gn)},
        Equal.cong(T.Kan, Maybe<&2, M.Ps>, z => kps(T.tdev(z, d, c, M.blk_nk(b), m, x, y, un, gn)), T.ask(k, q), kan_m(ps, q, T.k_tr(k)), ASKE(k, ps, q, h)),
        EDEV(M.is_root(M.ps_w(ps)), T.Kst{T.OM{ps}, ev_tr(ps, q, T.k_tr(k))}, ps, d, c, M.blk_nk(b), m, x, y, un, gn, {==}))
    case Fs.ELink{+to}:
      Equal.trans(Maybe<&2, M.Ps>, kps(T.tlink_t(T.tclean(to), cs, k, d, c)), Some{M.x_link_t(T.tclean(to), cs, ps, d, c)}, Some{M.x_link_t(M.clean(to), cs, ps, d, c)},
        ELINKT(T.tclean(to), cs, k, ps, d, c, h),
        Equal.cong(Maybe<&2, List<&2, String>>, Maybe<&2, M.Ps>, z => Some{M.x_link_t(z, cs, ps, d, c)}, T.tclean(to), M.clean(to), SCL(to, hl)))
    case Fs.EDir{m}:
      h

# Directories, entries, the run
# -----------------------------

def EDM2(p: M.Pr, +tr: List<&2, T.Ev>, +df: M.Df, +dfs: List<&2, M.Df>) -> {ktx(T.tdir_mk2(kan_p(p, tr), df, dfs)) == Some{M.x_dir_mk2(p, df, dfs)} : Maybe<&2, M.Xs>}:
  match p:
    case M.Pr{ps, r}:
      match r:
        case M.ROk{v}:
          {==}
        case M.RErr{e}:
          {==}

def EDEX(p: M.Pr, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>) -> {ktx(T.tdir_ex(kan_p(p, tr), d, c, df, dfs)) == Some{M.x_dir_ex(p, d, c, df, dfs)} : Maybe<&2, M.Xs>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{+fd}:
          +C = M.close(ps, fd)
          Equal.cong(M.Ps, Maybe<&2, M.Xs>, z => Some{M.Xs{z, df <> dfs}}, T.ma_ps(T.ma_pr(C)), M.pr_ps(C), MPS(C))
        case M.RErr{e}:
          +k = {T.Kst{T.OM{ps}, tr} : T.Kst}
          +u = T.tunlink_first(k, d, c)
          +pu = M.unlink_first(ps, d, c)
          +q = {T.QMkdir{d, c, 448} : T.Rq}
          Equal.trans(Maybe<&2, M.Xs>, ktx(T.tdir_mk2(T.ask(u, q), df, dfs)), ktx(T.tdir_mk2(kan_m(pu, q, T.k_tr(u)), df, dfs)), Some{M.x_dir_mk2(M.mkdirat(pu, d, c, 448), df, dfs)},
            Equal.cong(T.Kan, Maybe<&2, M.Xs>, z => ktx(T.tdir_mk2(z, df, dfs)), T.ask(u, q), kan_m(pu, q, T.k_tr(u)), ASKE(u, pu, q, KUNF(k, ps, d, c, {==}))),
            EDM2(M.mkdirat(pu, d, c, 448), ev_tr(pu, q, T.k_tr(u)), df, dfs))

def EDMK(p: M.Pr, +tr: List<&2, T.Ev>, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>) -> {ktx(T.tdir_mk(kan_p(p, tr), d, c, df, dfs)) == Some{M.x_dir_mk(p, d, c, df, dfs)} : Maybe<&2, M.Xs>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{v}:
          {==}
        case M.RErr{e}:
          match e:
            case M.EExist{}:
              EDEX(M.openat(ps, d, c, M.fl_dir(), 0), ev_tr(ps, T.QOpen{d, c, M.fl_dir(), 0}, tr), d, c, df, dfs)
            case M.ENoEnt{}:
              {==}
            case M.ENotDir{}:
              {==}
            case M.ENotEmpty{}:
              {==}
            case M.EIsDir{}:
              {==}
            case M.EOther{}:
              {==}

def ELAST(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +ps: M.Ps, +d: M.Dir, +un: String, +gn: String, +dfs: List<&2, M.Df>, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}, +hl: {k_ok(e) == True{} : Bool}) -> {ktx(T.tlast(e, cs, k, d, un, gn, dfs)) == Some{M.x_last(e, cs, ps, d, un, gn, dfs)} : Maybe<&2, M.Xs>}:
  match e:
    case Fs.EDir{+m}:
      +c = M.slast(cs)
      +q = {T.QMkdir{d, c, 448} : T.Rq}
      +df = {M.Df{cs, m, un, gn} : M.Df}
      Equal.trans(Maybe<&2, M.Xs>, ktx(T.tdir_mk(T.ask(k, q), d, c, df, dfs)), ktx(T.tdir_mk(kan_m(ps, q, T.k_tr(k)), d, c, df, dfs)), Some{M.x_dir_mk(M.mkdirat(ps, d, c, 448), d, c, df, dfs)},
        Equal.cong(T.Kan, Maybe<&2, M.Xs>, z => ktx(T.tdir_mk(z, d, c, df, dfs)), T.ask(k, q), kan_m(ps, q, T.k_tr(k)), ASKE(k, ps, q, h)),
        EDMK(M.mkdirat(ps, d, c, 448), ev_tr(ps, q, T.k_tr(k)), d, c, df, dfs))
    case Fs.EReg{+m, +data}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(T.tfile(Fs.EReg{m, data}, cs, k, d, M.slast(cs), un, gn)), Some{M.x_file(Fs.EReg{m, data}, cs, ps, d, M.slast(cs), un, gn)}, EFILE(Fs.EReg{m, data}, cs, k, ps, d, M.slast(cs), un, gn, h, hl))
    case Fs.ESym{+m, +t}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(T.tfile(Fs.ESym{m, t}, cs, k, d, M.slast(cs), un, gn)), Some{M.x_file(Fs.ESym{m, t}, cs, ps, d, M.slast(cs), un, gn)}, EFILE(Fs.ESym{m, t}, cs, k, ps, d, M.slast(cs), un, gn, h, hl))
    case Fs.EFifo{+m}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(T.tfile(Fs.EFifo{m}, cs, k, d, M.slast(cs), un, gn)), Some{M.x_file(Fs.EFifo{m}, cs, ps, d, M.slast(cs), un, gn)}, EFILE(Fs.EFifo{m}, cs, k, ps, d, M.slast(cs), un, gn, h, hl))
    case Fs.EDev{+m, +b, +x, +y}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(T.tfile(Fs.EDev{m, b, x, y}, cs, k, d, M.slast(cs), un, gn)), Some{M.x_file(Fs.EDev{m, b, x, y}, cs, ps, d, M.slast(cs), un, gn)}, EFILE(Fs.EDev{m, b, x, y}, cs, k, ps, d, M.slast(cs), un, gn, h, hl))
    case Fs.ELink{+to}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(T.tfile(Fs.ELink{to}, cs, k, d, M.slast(cs), un, gn)), Some{M.x_file(Fs.ELink{to}, cs, ps, d, M.slast(cs), un, gn)}, EFILE(Fs.ELink{to}, cs, k, ps, d, M.slast(cs), un, gn, h, hl))

def EXCLOSE(x: T.Tx, +xm: M.Xs, +d: M.Dir, +h: {ktx(x) == Some{xm} : Maybe<&2, M.Xs>}) -> {ktx(T.tx_close(x, d)) == Some{M.x_close(xm, d)} : Maybe<&2, M.Xs>}:
  match x:
    case T.Tx{T.Kst{T.OA{as}, tr}, dfs}:
      NOS({ktx(T.tx_close(T.Tx{T.Kst{T.OA{as}, tr}, dfs}, d)) == Some{M.x_close(xm, d)} : Maybe<&2, M.Xs>}, M.Xs, xm, h)
    case T.Tx{T.Kst{T.OM{+ps}, +tr}, +dfs}:
      Equal.trans(Maybe<&2, M.Xs>, ktx(T.tx_close(T.Tx{T.Kst{T.OM{ps}, tr}, dfs}, d)), Some{M.x_close(M.Xs{ps, dfs}, d)}, Some{M.x_close(xm, d)},
        Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(T.kclose_dir(T.Kst{T.OM{ps}, tr}, d)), Some{M.close_dir(ps, d)}, KCLOSE(T.Kst{T.OM{ps}, tr}, ps, d, {==})),
        Equal.cong(M.Xs, Maybe<&2, M.Xs>, z => Some{M.x_close(z, d)}, M.Xs{ps, dfs}, xm, SI(M.Xs, M.Xs{ps, dfs}, xm, h)))

def EXCH(t: T.Tch, +ch: M.Ch, +e: Fs.EKind, +cs: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +h: {kch(t) == Some{ch} : Maybe<&2, M.Ch>}, +hl: {k_ok(e) == True{} : Bool}) -> {ktx(T.tx_ch(t, e, cs, un, gn, dfs)) == Some{M.x_ch(ch, e, cs, un, gn, dfs)} : Maybe<&2, M.Xs>}:
  match t:
    case T.TOk{T.Kst{T.OA{as}, tr}, d}:
      NOS({ktx(T.tx_ch(T.TOk{T.Kst{T.OA{as}, tr}, d}, e, cs, un, gn, dfs)) == Some{M.x_ch(ch, e, cs, un, gn, dfs)} : Maybe<&2, M.Xs>}, M.Ch, ch, h)
    case T.TOk{T.Kst{T.OM{+ps}, +tr}, +d}:
      +k = {T.Kst{T.OM{ps}, tr} : T.Kst}
      Equal.trans(Maybe<&2, M.Xs>, ktx(T.tx_close(T.tlast(e, cs, k, d, un, gn, dfs), d)), Some{M.x_ch(M.ChOk{ps, d}, e, cs, un, gn, dfs)}, Some{M.x_ch(ch, e, cs, un, gn, dfs)},
        EXCLOSE(T.tlast(e, cs, k, d, un, gn, dfs), M.x_last(e, cs, ps, d, un, gn, dfs), d, ELAST(e, cs, k, ps, d, un, gn, dfs, {==}, hl)),
        Equal.cong(M.Ch, Maybe<&2, M.Xs>, z => Some{M.x_ch(z, e, cs, un, gn, dfs)}, M.ChOk{ps, d}, ch, SI(M.Ch, M.ChOk{ps, d}, ch, h)))
    case T.TBad{T.Kst{T.OA{as}, tr}}:
      NOS({ktx(T.tx_ch(T.TBad{T.Kst{T.OA{as}, tr}}, e, cs, un, gn, dfs)) == Some{M.x_ch(ch, e, cs, un, gn, dfs)} : Maybe<&2, M.Xs>}, M.Ch, ch, h)
    case T.TBad{T.Kst{T.OM{+ps}, tr}}:
      Equal.cong(M.Ch, Maybe<&2, M.Xs>, z => Some{M.x_ch(z, e, cs, un, gn, dfs)}, M.ChBad{ps}, ch, SI(M.Ch, M.ChBad{ps}, ch, h))

def EXCL(m: Maybe<&2, List<&2, String>>, +e: Fs.EKind, +un: String, +gn: String, +k: T.Kst, +ps: M.Ps, +dfs: List<&2, M.Df>, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}, +hl: {k_ok(e) == True{} : Bool}) -> {ktx(T.tx_clean(m, e, un, gn, k, dfs)) == Some{M.x_clean(m, e, un, gn, ps, dfs)} : Maybe<&2, M.Xs>}:
  match m:
    case None{}:
      Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Xs>, z => xsm(z, dfs), kps(k), Some{ps}, h)
    case Some{+cs}:
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      +c0 = {M.ChOk{ps, M.DCwd{}} : M.Ch}
      +h0 = Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, z => chok(z, M.DCwd{}), kps(k), Some{ps}, h)
      EXCH(T.tchain(M.sinit(cs), t0, True{}), M.chain(M.sinit(cs), c0, True{}), e, cs, un, gn, dfs, ECHAIN(M.sinit(cs), t0, True{}, c0, h0), hl)

def xpath(x: Fs.Xe) -> String:
  match x:
    case Fs.Xe{Fs.Ent{p, e}, un, gn}:
      p

def xkind(x: Fs.Xe) -> Fs.EKind:
  match x:
    case Fs.Xe{Fs.Ent{p, e}, un, gn}:
      e

def EXENT(x: Fs.Xe, st: T.Tx, +xm: M.Xs, +h: {ktx(st) == Some{xm} : Maybe<&2, M.Xs>}, +hl: {Bool.and(same_cl(xpath(x)), k_ok(xkind(x))) == True{} : Bool}) -> {ktx(T.tx_ent(x, st)) == Some{M.x_ent(x, xm)} : Maybe<&2, M.Xs>}:
  match x, st:
    case Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, T.Tx{T.Kst{T.OA{as}, tr}, dfs}:
      NOS({ktx(T.tx_ent(Fs.Xe{Fs.Ent{p, e}, un, gn}, T.Tx{T.Kst{T.OA{as}, tr}, dfs})) == Some{M.x_ent(Fs.Xe{Fs.Ent{p, e}, un, gn}, xm)} : Maybe<&2, M.Xs>}, M.Xs, xm, h)
    case Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, T.Tx{T.Kst{T.OM{+ps}, +tr}, +dfs}:
      +k = {T.Kst{T.OM{ps}, tr} : T.Kst}
      +x0 = {Fs.Xe{Fs.Ent{p, e}, un, gn} : Fs.Xe}
      Equal.trans(Maybe<&2, M.Xs>, ktx(T.tx_clean(T.tclean(p), e, un, gn, k, dfs)), Some{M.x_clean(T.tclean(p), e, un, gn, ps, dfs)}, Some{M.x_ent(x0, xm)},
        EXCL(T.tclean(p), e, un, gn, k, ps, dfs, {==}, F1.andr(same_cl(p), k_ok(e), hl)),
        Equal.trans(Maybe<&2, M.Xs>, Some{M.x_clean(T.tclean(p), e, un, gn, ps, dfs)}, Some{M.x_ent(x0, M.Xs{ps, dfs})}, Some{M.x_ent(x0, xm)},
          Equal.cong(Maybe<&2, List<&2, String>>, Maybe<&2, M.Xs>, z => Some{M.x_clean(z, e, un, gn, ps, dfs)}, T.tclean(p), M.clean(p), SCL(p, F1.andl(same_cl(p), k_ok(e), hl))),
          Equal.cong(M.Xs, Maybe<&2, M.Xs>, z => Some{M.x_ent(x0, z)}, M.Xs{ps, dfs}, xm, SI(M.Xs, M.Xs{ps, dfs}, xm, h))))

def EXALL(xs: List<&2, Fs.Xe>, +st: T.Tx, +xm: M.Xs, +h: {ktx(st) == Some{xm} : Maybe<&2, M.Xs>}, +hl: {ents_ok(xs) == True{} : Bool}) -> {ktx(T.tx_all(xs, st)) == Some{M.x_all(xs, xm)} : Maybe<&2, M.Xs>}:
  match xs:
    case Nil{}:
      h
    case Con{Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, +t}:
      +x0 = {Fs.Xe{Fs.Ent{p, e}, un, gn} : Fs.Xe}
      +a = Bool.and(same_cl(p), k_ok(e))
      EXALL(t, T.tx_ent(x0, st), M.x_ent(x0, xm), EXENT(x0, st, xm, h, F1.andl(a, ents_ok(t), hl)), F1.andr(a, ents_ok(t), hl))

def EFINO(p: M.Pr, +tr: List<&2, T.Ev>, +m: Fs.Meta, +un: String, +gn: String) -> {kps(T.tfin_open(kan_p(p, tr), m, un, gn)) == Some{M.fin_open(p, m, un, gn)} : Maybe<&2, M.Ps>}:
  match p:
    case M.Pr{+ps, r}:
      match r:
        case M.ROk{+fd}:
          KFM(T.Kst{T.OM{ps}, tr}, ps, fd, m, un, gn, {==})
        case M.RErr{e}:
          {==}

def EFINCH(t: T.Tch, +ch: M.Ch, +c: String, +m: Fs.Meta, +un: String, +gn: String, +h: {kch(t) == Some{ch} : Maybe<&2, M.Ch>}) -> {kps(T.tfin_ch(t, c, m, un, gn)) == Some{M.fin_ch(ch, c, m, un, gn)} : Maybe<&2, M.Ps>}:
  match t:
    case T.TOk{T.Kst{T.OA{as}, tr}, d}:
      NOS({kps(T.tfin_ch(T.TOk{T.Kst{T.OA{as}, tr}, d}, c, m, un, gn)) == Some{M.fin_ch(ch, c, m, un, gn)} : Maybe<&2, M.Ps>}, M.Ch, ch, h)
    case T.TOk{T.Kst{T.OM{+ps}, +tr}, +d}:
      +q = {T.QOpen{d, c, M.fl_dir(), 0} : T.Rq}
      +O = M.openat(ps, d, c, M.fl_dir(), 0)
      +f = T.tfin_open(kan_p(O, ev_tr(ps, q, tr)), m, un, gn)
      Equal.trans(Maybe<&2, M.Ps>, kps(T.kclose_dir(f, d)), Some{M.fin_ch(M.ChOk{ps, d}, c, m, un, gn)}, Some{M.fin_ch(ch, c, m, un, gn)},
        KCLOSE(f, M.fin_open(O, m, un, gn), d, EFINO(O, ev_tr(ps, q, tr), m, un, gn)),
        Equal.cong(M.Ch, Maybe<&2, M.Ps>, z => Some{M.fin_ch(z, c, m, un, gn)}, M.ChOk{ps, d}, ch, SI(M.Ch, M.ChOk{ps, d}, ch, h)))
    case T.TBad{T.Kst{T.OA{as}, tr}}:
      NOS({kps(T.tfin_ch(T.TBad{T.Kst{T.OA{as}, tr}}, c, m, un, gn)) == Some{M.fin_ch(ch, c, m, un, gn)} : Maybe<&2, M.Ps>}, M.Ch, ch, h)
    case T.TBad{T.Kst{T.OM{+ps}, tr}}:
      Equal.cong(M.Ch, Maybe<&2, M.Ps>, z => Some{M.fin_ch(z, c, m, un, gn)}, M.ChBad{ps}, ch, SI(M.Ch, M.ChBad{ps}, ch, h))

def EXFIN(dfs: List<&2, M.Df>, +k: T.Kst, +ps: M.Ps, +h: {kps(k) == Some{ps} : Maybe<&2, M.Ps>}) -> {kps(T.tx_fin(dfs, k)) == Some{M.x_fin(dfs, ps)} : Maybe<&2, M.Ps>}:
  match dfs:
    case Nil{}:
      h
    case Con{M.Df{+cs, +m, +un, +gn}, +t}:
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      +c0 = {M.ChOk{ps, M.DCwd{}} : M.Ch}
      +h0 = Equal.cong(Maybe<&2, M.Ps>, Maybe<&2, M.Ch>, z => chok(z, M.DCwd{}), kps(k), Some{ps}, h)
      +tc = T.tchain(M.sinit(cs), t0, False{})
      +cc = M.chain(M.sinit(cs), c0, False{})
      EXFIN(t, T.tfin_ch(tc, M.slast(cs), m, un, gn), M.fin_ch(cc, M.slast(cs), m, un, gn), EFINCH(tc, cc, M.slast(cs), m, un, gn, ECHAIN(M.sinit(cs), t0, False{}, c0, h0)))

def EXSFIN(x: T.Tx, +xm: M.Xs, +h: {ktx(x) == Some{xm} : Maybe<&2, M.Xs>}) -> {kps(T.txs_fin(x)) == Some{M.xs_fin(xm)} : Maybe<&2, M.Ps>}:
  match x:
    case T.Tx{T.Kst{T.OA{as}, tr}, dfs}:
      NOS({kps(T.txs_fin(T.Tx{T.Kst{T.OA{as}, tr}, dfs})) == Some{M.xs_fin(xm)} : Maybe<&2, M.Ps>}, M.Xs, xm, h)
    case T.Tx{T.Kst{T.OM{+ps}, +tr}, +dfs}:
      Equal.trans(Maybe<&2, M.Ps>, kps(T.tx_fin(dfs, T.Kst{T.OM{ps}, tr})), Some{M.xs_fin(M.Xs{ps, dfs})}, Some{M.xs_fin(xm)},
        EXFIN(dfs, T.Kst{T.OM{ps}, tr}, ps, {==}),
        Equal.cong(M.Xs, Maybe<&2, M.Ps>, z => Some{M.xs_fin(z)}, M.Xs{ps, dfs}, xm, SI(M.Xs, M.Xs{ps, dfs}, xm, h)))

# answered by the model, the machine is fs_apply (names cleaning the same)
def MODEL(+xs: List<&2, Fs.Xe>, +w: Fs.World, +hl: {ents_ok(xs) == True{} : Bool}) -> {T.fs_apply_m(xs, w) == M.fs_apply(xs, w) : Fs.World}:
  +st = {T.Tx{T.Kst{T.OM{M.Ps{w, []}}, []}, []} : T.Tx}
  +xm = {M.Xs{M.Ps{w, []}, []} : M.Xs}
  +r = T.fs_run(xs, T.OM{M.Ps{w, []}})
  +e = EXSFIN(T.tx_all(xs, st), M.x_all(xs, xm), EXALL(xs, st, xm, {==}, hl))
  Equal.cong(M.Ps, Fs.World, z => M.ps_w(z), T.k_ps(r), M.xs_fin(M.x_all(xs, xm)), KPS(r, M.xs_fin(M.x_all(xs, xm)), e))
