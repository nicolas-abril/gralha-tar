# Extraction as requests and answers, and what makes it safe.
#
# fsm.bend's fs_apply makes its *at() calls on the model directly. Here
# the same algorithm is a machine that emits requests (the primitive
# calls, with their directory argument, name and flags) and reads each
# answer from an oracle: the model itself (OM: the call's result there),
# or ANY list of answers (OA: a hostile or racing filesystem; a missing
# or ill-kinded answer reads as an error). Every request and its answer
# go to a trace (last first).
#
# trace_ok(trace): every *at() request names its directory by DCwd or by a
# descriptor the trace got from an O_DIRECTORY|O_NOFOLLOW open (still
# open), and a safe single component (not empty, no '/', no NUL, not '.'
# or '..'); every open has O_NOFOLLOW; data is written only to a
# descriptor got from an O_CREAT|O_EXCL open (still open). The calls
# linkat and the metadata-by-name call never follow a symlink (the
# requests have no follow flag: the C effects pass 0 / AT_SYMLINK_NOFOLLOW).
#
# unpriv(trace): no request changes an owner, none makes a device.
import Base
import ./fs.bend as Fs
import ./fsm.bend as M
import ../bend2-libs/u64/u64.bend as U64

# Requests and answers
# --------------------

type Rq is Data:
  QOpen{d: M.Dir, name: String, fl: M.Fl, mode: U32}
  QMkdir{d: M.Dir, name: String, mode: U32}
  QUnlink{d: M.Dir, name: String, rmdir: Bool}
  QSymlink{target: String, d: M.Dir, name: String}
  QLink{od: M.Dir, oname: String, d: M.Dir, name: String}
  QMknod{d: M.Dir, name: String, k: M.Nk, mode: U32, maj: U32, min: U32}
  QWrite{fd: Nat, data: List<&2, U32>}
  QClose{fd: Nat}
  QFMeta{fd: Nat, chown: Bool, uid: U32, gid: U32, mode: U32, mtime: U64.U64, ns: U32}
  QLMeta{d: M.Dir, name: String, chown: Bool, uid: U32, gid: U32, chmod: Bool, mode: U32, mtime: U64.U64, ns: U32}
  QWho{}
  QUid{name: String}
  QGid{name: String}

# a call's result; whether euid is 0; a user's (group's) id by name
type Ans is Data:
  ARs{r: M.Rs}
  AWho{root: Bool}
  AId{id: Maybe<&2, U32>}

type Ev is Data:
  Ev{q: Rq, a: Ans}

def a_rs(a: Ans) -> M.Rs:
  match a:
    case ARs{r}:
      r
    case _:
      M.RErr{M.EOther{}}

def a_root(a: Ans) -> Bool:
  match a:
    case AWho{b}:
      b
    case _:
      False{}

def a_id(a: Ans) -> Maybe<&2, U32>:
  match a:
    case AId{m}:
      m
    case _:
      None{}

# The oracles
# -----------

# the model's answer: the new process state and the answer
type Man is Data:
  Man{ps: M.Ps, a: Ans}

def ma_pr(p: M.Pr) -> Man:
  match p:
    case M.Pr{ps, r}:
      Man{ps, ARs{r}}

def ma_ps(m: Man) -> M.Ps:
  match m:
    case Man{ps, a}:
      ps

def ma_a(m: Man) -> Ans:
  match m:
    case Man{ps, a}:
      a

# a request done on the model
def mans(+ps: M.Ps, q: Rq) -> Man:
  match q:
    case QOpen{d, n, fl, md}:
      ma_pr(M.openat(ps, d, n, fl, md))
    case QMkdir{d, n, md}:
      ma_pr(M.mkdirat(ps, d, n, md))
    case QUnlink{d, n, rm}:
      ma_pr(M.unlinkat(ps, d, n, rm))
    case QSymlink{t, d, n}:
      ma_pr(M.symlinkat(ps, t, d, n))
    case QLink{od, on, d, n}:
      ma_pr(M.linkat(ps, od, on, d, n))
    case QMknod{d, n, k, md, x, y}:
      ma_pr(M.mknodat(ps, d, n, k, md, x, y))
    case QWrite{fd, bs}:
      ma_pr(M.write(ps, fd, bs))
    case QClose{fd}:
      ma_pr(M.close(ps, fd))
    case QFMeta{fd, ch, u, g, md, t, x}:
      ma_pr(M.fmeta(ps, fd, ch, u, g, md, t, x))
    case QLMeta{d, n, ch, u, g, cm, md, t, x}:
      ma_pr(M.lmetaat(ps, d, n, ch, u, g, cm, md, t, x))
    case QWho{}:
      Man{ps, AWho{M.is_root(M.ps_w(ps))}}
    case QUid{n}:
      Man{ps, AId{M.acct_id(Fs.users(M.ps_w(ps)), n)}}
    case QGid{n}:
      Man{ps, AId{M.acct_id(Fs.groups(M.ps_w(ps)), n)}}

type Orc is Data:
  OM{ps: M.Ps}
  OA{as: List<&2, Ans>}

type Oan is Data:
  Oan{o: Orc, a: Ans}

def a_head(as: List<&2, Ans>) -> Ans:
  match as:
    case Nil{}:
      ARs{M.RErr{M.EOther{}}}
    case Con{a, t}:
      a

def a_tail(as: List<&2, Ans>) -> List<&2, Ans>:
  match as:
    case Nil{}:
      []
    case Con{a, t}:
      t

def ask_o(o: Orc, +q: Rq) -> Oan:
  match o:
    case OM{+ps}:
      +m = mans(ps, q)
      Oan{OM{ma_ps(m)}, ma_a(m)}
    case OA{+as}:
      Oan{OA{a_tail(as)}, a_head(as)}

def oa_o(x: Oan) -> Orc:
  match x:
    case Oan{o, a}:
      o

def oa_a(x: Oan) -> Ans:
  match x:
    case Oan{o, a}:
      a

# The machine
# -----------

# the oracle and the trace so far (last first)
type Kst is Data:
  Kst{o: Orc, tr: List<&2, Ev>}

type Kan is Data:
  Kan{k: Kst, a: Ans}

def ask(k: Kst, +q: Rq) -> Kan:
  match k:
    case Kst{o, tr}:
      +x = ask_o(o, q)
      Kan{Kst{oa_o(x), Ev{q, oa_a(x)} <> tr}, oa_a(x)}

def ka_k(x: Kan) -> Kst:
  match x:
    case Kan{k, a}:
      k

def k_tr(k: Kst) -> List<&2, Ev>:
  match k:
    case Kst{o, tr}:
      tr

def kclose_dir(+k: Kst, d: M.Dir) -> Kst:
  match d:
    case M.DCwd{}:
      k
    case M.DFd{+fd}:
      ka_k(ask(k, QClose{fd}))

# reaching a directory
type Tch is Data:
  TOk{k: Kst, d: M.Dir}
  TBad{k: Kst}

def tch_re_r(r: M.Rs, +k: Kst, +d: M.Dir) -> Tch:
  match r:
    case M.ROk{fd}:
      TOk{kclose_dir(k, d), M.DFd{fd}}
    case M.RErr{e}:
      TBad{kclose_dir(k, d)}

def tch_re(x: Kan, +d: M.Dir) -> Tch:
  match x:
    case Kan{+k, a}:
      tch_re_r(a_rs(a), k, d)

def tch_mk_r(r: M.Rs, +k: Kst, +d: M.Dir, +c: String) -> Tch:
  match r:
    case M.ROk{v}:
      tch_re(ask(k, QOpen{d, c, M.fl_dir(), 0}), d)
    case M.RErr{e}:
      TBad{kclose_dir(k, d)}

def tch_mk(x: Kan, +d: M.Dir, +c: String) -> Tch:
  match x:
    case Kan{+k, a}:
      tch_mk_r(a_rs(a), k, d, c)

def tch_open_r(r: M.Rs, +k: Kst, +mk: Bool, +d: M.Dir, +c: String) -> Tch:
  match r, mk:
    case M.ROk{fd}, m:
      TOk{kclose_dir(k, d), M.DFd{fd}}
    case M.RErr{M.ENoEnt{}}, True{}:
      tch_mk(ask(k, QMkdir{d, c, 511}), d, c)
    case M.RErr{e}, m:
      TBad{kclose_dir(k, d)}

def tch_open(x: Kan, +mk: Bool, +d: M.Dir, +c: String) -> Tch:
  match x:
    case Kan{+k, a}:
      tch_open_r(a_rs(a), k, mk, d, c)

# the components cs from the directory reached so far (mk: make missing ones)
def tchain(cs: List<&2, String>, t: Tch, +mk: Bool) -> Tch:
  match cs, t:
    case Nil{}, x:
      x
    case Con{+c, t}, TOk{+k, +d}:
      tchain(t, tch_open(ask(k, QOpen{d, c, M.fl_dir(), 0}), mk, d, c), mk)
    case Con{c, t}, TBad{k}:
      TBad{k}

# a safe component: not empty, no '/' or NUL, not '.' or '..'
def nslnul(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, t}:
      Bool.and(Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47))), nslnul(t))

def safe_c(+s: String) -> Bool:
  Bool.and(Bool.and(Bool.not(String.is_empty(s)), nslnul(s)), Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s))))

def all_safe(cs: List<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, t}:
      Bool.and(safe_c(c), all_safe(t))

# components fit for a name: some, each safe
def cs_ok(+cs: List<&2, String>) -> Bool:
  Bool.and(Bool.not(List.is_empty(&2, String, cs)), all_safe(cs))

def tclean_go(ok: Bool, +cs: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match ok:
    case True{}:
      Some{cs}
    case False{}:
      None{}

# a member's name as components ('.' and empty ones dropped), none if
# nothing is left or a component is unsafe ('..', a NUL byte)
def tclean(+path: String) -> Maybe<&2, List<&2, String>>:
  +cs = M.no_dots(M.comps(path))
  tclean_go(cs_ok(cs), cs)

type Tx is Data:
  Tx{k: Kst, dfs: List<&2, M.Df>}

# fchown (as root), fchmod, futimens on fd, then close; owners: the id
# of the entry's user (group) name when there is one, else its number
def tfm3(x: Kan, +root: Bool, +uid: U32, +fd: Nat, +m: Fs.Meta) -> Kst:
  match x:
    case Kan{+k, a}:
      ka_k(ask(ka_k(ask(k, QFMeta{fd, root, uid, M.own_id(a_id(a), M.m_gid(m)), M.m_mode(m), M.m_mtime(m), M.m_ns(m)})), QClose{fd}))

def tfm2(x: Kan, +root: Bool, +fd: Nat, +m: Fs.Meta, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tfm3(ask(k, QGid{gn}), root, M.own_id(a_id(a), M.m_uid(m)), fd, m)

def tfm1(x: Kan, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tfm2(ask(k, QUid{un}), a_root(a), fd, m, gn)

def tfmeta_x(+k: Kst, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  tfm1(ask(k, QWho{}), fd, m, un, gn)

# the same by name, not following (chmod: set the mode too)
def tlm3(x: Kan, +root: Bool, +uid: U32, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta) -> Kst:
  match x:
    case Kan{+k, a}:
      ka_k(ask(k, QLMeta{d, c, root, uid, M.own_id(a_id(a), M.m_gid(m)), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m)}))

def tlm2(x: Kan, +root: Bool, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tlm3(ask(k, QGid{gn}), root, M.own_id(a_id(a), M.m_uid(m)), d, c, chmod, m)

def tlm1(x: Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tlm2(ask(k, QUid{un}), a_root(a), d, c, chmod, m, gn)

def tlmeta_r(r: M.Rs, +k: Kst, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match r:
    case M.ROk{v}:
      tlm1(ask(k, QWho{}), d, c, chmod, m, un, gn)
    case M.RErr{e}:
      k

def tlmeta_x(x: Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tlmeta_r(a_rs(a), k, d, c, chmod, m, un, gn)

def treg_r(r: M.Rs, +k: Kst, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match r:
    case M.ROk{+fd}:
      tfmeta_x(ka_k(ask(k, QWrite{fd, data})), fd, m, un, gn)
    case M.RErr{e}:
      k

def treg(x: Kan, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      treg_r(a_rs(a), k, data, m, un, gn)

# an existing name removed first (a directory with rmdir)
def trm_r(r: M.Rs, +k: Kst, +d: M.Dir, +c: String) -> Kst:
  match r:
    case M.RErr{M.EIsDir{}}:
      ka_k(ask(k, QUnlink{d, c, True{}}))
    case M.RErr{e}:
      k
    case M.ROk{v}:
      k

def trm_first(x: Kan, +d: M.Dir, +c: String) -> Kst:
  match x:
    case Kan{+k, a}:
      trm_r(a_rs(a), k, d, c)

def tunlink_first(+k: Kst, +d: M.Dir, +c: String) -> Kst:
  trm_first(ask(k, QUnlink{d, c, False{}}), d, c)

def tlink_ch(t: Tch, +tc: String, +d: M.Dir, +c: String) -> Kst:
  match t:
    case TOk{+k, +td}:
      kclose_dir(ka_k(ask(k, QLink{td, tc, d, c})), td)
    case TBad{k}:
      k

def tlink_s(same: Bool, +tcs: List<&2, String>, +k: Kst, +d: M.Dir, +c: String) -> Kst:
  match same:
    case True{}:
      k
    case False{}:
      tlink_ch(tchain(M.sinit(tcs), TOk{tunlink_first(k, d, c), M.DCwd{}}, False{}), M.slast(tcs), d, c)

def tlink_t(t: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +k: Kst, +d: M.Dir, +c: String) -> Kst:
  match t:
    case None{}:
      k
    case Some{+tcs}:
      tlink_s(M.seq(tcs, cs), tcs, k, d, c)

def tdev_r(root: Bool, +k: Kst, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String) -> Kst:
  match root:
    case True{}:
      tlmeta_x(ask(tunlink_first(k, d, c), QMknod{d, c, nk, 384, maj, min}), d, c, True{}, m, un, gn)
    case False{}:
      k

def tdev(x: Kan, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tdev_r(a_root(a), k, d, c, nk, m, maj, min, un, gn)

# a non-directory's last component, in directory d
def tfile(e: Fs.EKind, +cs: List<&2, String>, +k: Kst, +d: M.Dir, +c: String, +un: String, +gn: String) -> Kst:
  match e:
    case Fs.EReg{+m, +data}:
      treg(ask(tunlink_first(k, d, c), QOpen{d, c, M.fl_new(), 384}), data, m, un, gn)
    case Fs.ESym{+m, +t}:
      tlmeta_x(ask(tunlink_first(k, d, c), QSymlink{t, d, c}), d, c, False{}, m, un, gn)
    case Fs.EFifo{+m}:
      tlmeta_x(ask(tunlink_first(k, d, c), QMknod{d, c, M.NkFifo{}, 384, 0, 0}), d, c, True{}, m, un, gn)
    case Fs.EDev{+m, b, +x, +y}:
      tdev(ask(k, QWho{}), d, c, M.blk_nk(b), m, x, y, un, gn)
    case Fs.ELink{+to}:
      tlink_t(tclean(to), cs, k, d, c)
    case Fs.EDir{m}:
      k

def tdir_mk2_r(r: M.Rs, +k: Kst, +df: M.Df, +dfs: List<&2, M.Df>) -> Tx:
  match r:
    case M.ROk{v}:
      Tx{k, df <> dfs}
    case M.RErr{e}:
      Tx{k, dfs}

def tdir_mk2(x: Kan, +df: M.Df, +dfs: List<&2, M.Df>) -> Tx:
  match x:
    case Kan{+k, a}:
      tdir_mk2_r(a_rs(a), k, df, dfs)

def tdir_ex_r(r: M.Rs, +k: Kst, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>) -> Tx:
  match r:
    case M.ROk{+fd}:
      Tx{ka_k(ask(k, QClose{fd})), df <> dfs}
    case M.RErr{e}:
      tdir_mk2(ask(tunlink_first(k, d, c), QMkdir{d, c, 448}), df, dfs)

def tdir_ex(x: Kan, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>) -> Tx:
  match x:
    case Kan{+k, a}:
      tdir_ex_r(a_rs(a), k, d, c, df, dfs)

def tdir_mk_r(r: M.Rs, +k: Kst, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>) -> Tx:
  match r:
    case M.ROk{v}:
      Tx{k, df <> dfs}
    case M.RErr{M.EExist{}}:
      tdir_ex(ask(k, QOpen{d, c, M.fl_dir(), 0}), d, c, df, dfs)
    case M.RErr{e}:
      Tx{k, dfs}

def tdir_mk(x: Kan, +d: M.Dir, +c: String, +df: M.Df, +dfs: List<&2, M.Df>) -> Tx:
  match x:
    case Kan{+k, a}:
      tdir_mk_r(a_rs(a), k, d, c, df, dfs)

def tlast(e: Fs.EKind, +cs: List<&2, String>, +k: Kst, +d: M.Dir, +un: String, +gn: String, +dfs: List<&2, M.Df>) -> Tx:
  match e:
    case Fs.EDir{+m}:
      +c = M.slast(cs)
      tdir_mk(ask(k, QMkdir{d, c, 448}), d, c, M.Df{cs, m, un, gn}, dfs)
    case +o:
      Tx{tfile(o, cs, k, d, M.slast(cs), un, gn), dfs}

def tx_close(x: Tx, +d: M.Dir) -> Tx:
  match x:
    case Tx{k, dfs}:
      Tx{kclose_dir(k, d), dfs}

def tx_ch(t: Tch, +e: Fs.EKind, +cs: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>) -> Tx:
  match t:
    case TOk{+k, +d}:
      tx_close(tlast(e, cs, k, d, un, gn, dfs), d)
    case TBad{k}:
      Tx{k, dfs}

def tx_clean(m: Maybe<&2, List<&2, String>>, +e: Fs.EKind, +un: String, +gn: String, +k: Kst, +dfs: List<&2, M.Df>) -> Tx:
  match m:
    case None{}:
      Tx{k, dfs}
    case Some{+cs}:
      tx_ch(tchain(M.sinit(cs), TOk{k, M.DCwd{}}, True{}), e, cs, un, gn, dfs)

# one entry
def tx_ent(x: Fs.Xe, st: Tx) -> Tx:
  match x, st:
    case Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, Tx{+k, +dfs}:
      tx_clean(tclean(p), e, un, gn, k, dfs)

def tx_all(xs: List<&2, Fs.Xe>, st: Tx) -> Tx:
  match xs:
    case Nil{}:
      st
    case Con{x, t}:
      tx_all(t, tx_ent(x, st))

def tfin_r(r: M.Rs, +k: Kst, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match r:
    case M.ROk{+fd}:
      tfmeta_x(k, fd, m, un, gn)
    case M.RErr{e}:
      k

def tfin_open(x: Kan, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match x:
    case Kan{+k, a}:
      tfin_r(a_rs(a), k, m, un, gn)

def tfin_ch(t: Tch, +c: String, +m: Fs.Meta, +un: String, +gn: String) -> Kst:
  match t:
    case TOk{+k, +d}:
      kclose_dir(tfin_open(ask(k, QOpen{d, c, M.fl_dir(), 0}), m, un, gn), d)
    case TBad{k}:
      k

# the deferred directories' metadata, last first
def tx_fin(dfs: List<&2, M.Df>, +k: Kst) -> Kst:
  match dfs:
    case Nil{}:
      k
    case Con{M.Df{+cs, +m, +un, +gn}, t}:
      tx_fin(t, tfin_ch(tchain(M.sinit(cs), TOk{k, M.DCwd{}}, False{}), M.slast(cs), m, un, gn))

def txs_fin(x: Tx) -> Kst:
  match x:
    case Tx{k, dfs}:
      tx_fin(dfs, k)

# the machine run over entries xs with oracle o, from an empty trace
def fs_run(xs: List<&2, Fs.Xe>, o: Orc) -> Kst:
  txs_fin(tx_all(xs, Tx{Kst{o, []}, []}))

# the requests of tar x of xs (and their answers, last first), whatever
# the answers are
def fs_apply_tr(xs: List<&2, Fs.Xe>, as: List<&2, Ans>) -> List<&2, Ev>:
  k_tr(fs_run(xs, OA{as}))

# the same answered by the model, from world w
def fs_apply_trw(xs: List<&2, Fs.Xe>, +w: Fs.World) -> List<&2, Ev>:
  k_tr(fs_run(xs, OM{M.Ps{w, []}}))

def k_ps(k: Kst) -> M.Ps:
  match k:
    case Kst{OM{ps}, tr}:
      ps
    case Kst{OA{as}, tr}:
      M.Ps{Fs.World{[], 0n, 0n, [], [], 0, 0, 0, U64.zero()}, []}

# the world the machine leaves when the model answers
def fs_apply_m(xs: List<&2, Fs.Xe>, +w: Fs.World) -> Fs.World:
  M.ps_w(k_ps(fs_run(xs, OM{M.Ps{w, []}})))

# The trace's safety
# ------------------

# an open descriptor as the trace knows it: from an O_DIRECTORY|
# O_NOFOLLOW open, from an O_CREAT|O_EXCL open
type Hd is Data:
  Hd{fd: Nat, dir: Bool, wr: Bool}

def hdir(hs: List<&2, Hd>, +x: Nat) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{Hd{f, dr, wr}, t}:
      Bool.or(Bool.and(Nat.is_eq(f, x), dr), hdir(t, x))

def hwr(hs: List<&2, Hd>, +x: Nat) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{Hd{f, dr, wr}, t}:
      Bool.or(Bool.and(Nat.is_eq(f, x), wr), hwr(t, x))

# a close: the descriptor's latest handle dropped
def hrm(hs: List<&2, Hd>, +x: Nat) -> List<&2, Hd>:
  match hs:
    case Nil{}:
      []
    case Con{Hd{+f, +dr, +wr}, +t}:
      Bool.pick(List<&2, Hd>, Nat.is_eq(f, x), t, Hd{f, dr, wr} <> hrm(t, x))

def dok(d: M.Dir, +hs: List<&2, Hd>) -> Bool:
  match d:
    case M.DCwd{}:
      True{}
    case M.DFd{x}:
      hdir(hs, x)

def at_ok(d: M.Dir, +n: String, +hs: List<&2, Hd>) -> Bool:
  Bool.and(dok(d, hs), safe_c(n))

def fl_nf(fl: M.Fl) -> Bool:
  match fl:
    case M.Fl{rd, wr, cr, ex, nf, dr}:
      nf

def h_open(fl: M.Fl, r: M.Rs, +hs: List<&2, Hd>) -> List<&2, Hd>:
  match fl, r:
    case M.Fl{rd, wr, cr, ex, nf, dr}, M.ROk{fd}:
      Hd{fd, Bool.and(dr, nf), Bool.and(cr, ex)} <> hs
    case M.Fl{rd, wr, cr, ex, nf, dr}, M.RErr{e}:
      hs

def ck(ok: Bool, +hs: List<&2, Hd>) -> Maybe<&2, List<&2, Hd>>:
  match ok:
    case True{}:
      Some{hs}
    case False{}:
      None{}

# one request with its answer: allowed? and the descriptors after it
def step(q: Rq, +a: Ans, +hs: List<&2, Hd>) -> Maybe<&2, List<&2, Hd>>:
  match q:
    case QOpen{d, +n, +fl, md}:
      ck(Bool.and(at_ok(d, n, hs), fl_nf(fl)), h_open(fl, a_rs(a), hs))
    case QMkdir{d, +n, md}:
      ck(at_ok(d, n, hs), hs)
    case QUnlink{d, +n, rm}:
      ck(at_ok(d, n, hs), hs)
    case QSymlink{t, d, +n}:
      ck(at_ok(d, n, hs), hs)
    case QLink{od, +on, d, +n}:
      ck(Bool.and(at_ok(od, on, hs), at_ok(d, n, hs)), hs)
    case QMknod{d, +n, k, md, x, y}:
      ck(at_ok(d, n, hs), hs)
    case QWrite{+fd, bs}:
      ck(hwr(hs, fd), hs)
    case QClose{+fd}:
      Some{hrm(hs, fd)}
    case QFMeta{fd, ch, u, g, md, t, x}:
      Some{hs}
    case QLMeta{d, +n, ch, u, g, cm, md, t, x}:
      ck(at_ok(d, n, hs), hs)
    case QWho{}:
      Some{hs}
    case QUid{n}:
      Some{hs}
    case QGid{n}:
      Some{hs}

def tbind(m: Maybe<&2, List<&2, Hd>>, e: Ev) -> Maybe<&2, List<&2, Hd>>:
  match m, e:
    case None{}, e:
      None{}
    case Some{+hs}, Ev{q, +a}:
      step(q, a, hs)

# the descriptors after a trace (last first), none if a request was unsafe
def tstate(tr: List<&2, Ev>) -> Maybe<&2, List<&2, Hd>>:
  match tr:
    case Nil{}:
      Some{[]}
    case Con{e, t}:
      tbind(tstate(t), e)

def is_some(m: Maybe<&2, List<&2, Hd>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      True{}

def trace_ok(tr: List<&2, Ev>) -> Bool:
  is_some(tstate(tr))

# Unprivileged
# ------------

def q_priv(q: Rq) -> Bool:
  match q:
    case QFMeta{fd, ch, u, g, md, t, x}:
      ch
    case QLMeta{d, n, ch, u, g, cm, md, t, x}:
      ch
    case QMknod{d, n, k, md, x, y}:
      M.nk_dev(k)
    case _:
      False{}

# no chown, no device
def unpriv(tr: List<&2, Ev>) -> Bool:
  match tr:
    case Nil{}:
      True{}
    case Con{Ev{q, a}, t}:
      Bool.and(Bool.not(q_priv(q)), unpriv(t))

# Inside
# ------

# every change made in a directory reached from the current one through
# real directories, no symlink followed (the log's producer, from the
# model's run, decides inside and followed: see fssafety-state.md)
def all_inside(ms: List<&2, Fs.Mut>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{Fs.Mut{d, n, ins, fol}, t}:
      Bool.and(Bool.and(ins, Bool.not(fol)), all_inside(t))

# The change log of a run answered by the model
# ---------------------------------------------
#
# The trace is replayed on the model from the starting world (oldest
# request first; the trace's own answers are not read). Each directory
# descriptor that an O_DIRECTORY|O_NOFOLLOW open gave carries a ghost
# path: its names from the current directory, last first (the open's dir
# argument's path, then the name). Every successful call that changes a
# name (mkdirat, unlinkat, symlinkat, linkat's new name, mknodat, an
# O_CREAT openat, the metadata-by-name call) logs a Mut: dir = the dir
# argument's inode; inside = the dir argument's path walks, in the world
# of the call, from the current directory through real directories (one
# kid name at a time) to that inode; followed = the call may have
# followed a symlink (a name that is not one safe component, or a last
# component the call follows).

# a directory descriptor and its path (last name first)
type Gh is Data:
  Gh{fd: Nat, path: List<&2, String>}

# the replay: process state, ghost handles (newest first), log (last first)
type Xr is Data:
  Xr{ps: M.Ps, gs: List<&2, Gh>, ms: List<&2, Fs.Mut>}

def wstep(m: Maybe<&2, Nat>, +ns: List<&2, Fs.Node>, +c: String) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{i}:
      M.kfind(M.kids_of(M.nget(ns, i)), c)

# where the names p (last first) lead from directory cw
def walk(p: List<&2, String>, +ns: List<&2, Fs.Node>, +cw: Nat) -> Maybe<&2, Nat>:
  match p:
    case Nil{}:
      Some{cw}
    case Con{c, t}:
      wstep(walk(t, ns, cw), ns, c)

def meq(m: Maybe<&2, Nat>, +e: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{i}:
      Nat.is_eq(i, e)

# path p walks from the current directory to the directory dr
def gok(+p: List<&2, String>, +w: Fs.World, dr: M.Dr) -> Bool:
  match dr:
    case M.DOk{e}:
      meq(walk(p, Fs.nodes(w), Fs.cwd(w)), e)
    case M.DBad{x}:
      False{}

def gnot(gs: List<&2, Gh>, +x: Nat) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Gh{f, p}, t}:
      Bool.and(Bool.not(Nat.is_eq(f, x)), gnot(t, x))

# every ghost handle's path walks to its descriptor's directory (and no
# descriptor has two ghost handles)
def gw(gs: List<&2, Gh>, +ps: M.Ps) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{Gh{+f, +p}, +t}:
      Bool.and(Bool.and(gok(p, M.ps_w(ps), M.dres(ps, M.DFd{f})), gnot(t, f)), gw(t, ps))

def gfind(gs: List<&2, Gh>, +x: Nat) -> Maybe<&2, List<&2, String>>:
  match gs:
    case Nil{}:
      None{}
    case Con{Gh{f, +p}, t}:
      Bool.pick(Maybe<&2, List<&2, String>>, Nat.is_eq(f, x), Some{p}, gfind(t, x))

def grm(gs: List<&2, Gh>, +x: Nat) -> List<&2, Gh>:
  match gs:
    case Nil{}:
      []
    case Con{Gh{+f, +p}, +t}:
      Bool.pick(List<&2, Gh>, Nat.is_eq(f, x), t, Gh{f, p} <> grm(t, x))

def gpath(d: M.Dir, +gs: List<&2, Gh>) -> Maybe<&2, List<&2, String>>:
  match d:
    case M.DCwd{}:
      Some{[]}
    case M.DFd{x}:
      gfind(gs, x)

def ins(gp: Maybe<&2, List<&2, String>>, +ps: M.Ps, +d: M.Dir) -> Bool:
  match gp:
    case None{}:
      False{}
    case Some{+p}:
      gok(p, M.ps_w(ps), M.dres(ps, d))

def dr_ino(r: M.Dr) -> Nat:
  match r:
    case M.DOk{e}:
      e
    case M.DBad{x}:
      0n

# the change of name n at directory argument d (fol: the call follows a
# last symlink)
def xmut(+ps: M.Ps, +gs: List<&2, Gh>, +d: M.Dir, +n: String, +fol: Bool) -> Fs.Mut:
  Fs.Mut{dr_ino(M.dres(ps, d)), n, ins(gpath(d, gs), ps, d), Bool.or(Bool.not(safe_c(n)), fol)}

def xlog(r: M.Rs, +m: Fs.Mut, +ms: List<&2, Fs.Mut>) -> List<&2, Fs.Mut>:
  match r:
    case M.ROk{v}:
      m <> ms
    case M.RErr{e}:
      ms

def fl_cr(fl: M.Fl) -> Bool:
  match fl:
    case M.Fl{rd, wr, cr, ex, nf, dr}:
      cr

def fl_dh(fl: M.Fl) -> Bool:
  match fl:
    case M.Fl{rd, wr, cr, ex, nf, dr}:
      Bool.and(dr, nf)

def xlog_if(b: Bool, +r: M.Rs, +m: Fs.Mut, +ms: List<&2, Fs.Mut>) -> List<&2, Fs.Mut>:
  match b:
    case True{}:
      xlog(r, m, ms)
    case False{}:
      ms

# a descriptor from an O_DIRECTORY|O_NOFOLLOW open: its ghost handle
def gopen(b: Bool, r: M.Rs, gp: Maybe<&2, List<&2, String>>, +n: String, +gs: List<&2, Gh>) -> List<&2, Gh>:
  match b, r, gp:
    case True{}, M.ROk{+fd}, Some{+p}:
      Gh{fd, n <> p} <> gs
    case b, r, gp:
      gs

# one request replayed: ps the state before, r and ps2 the model's answer
# and state after
def xnext(q: Rq, +r: M.Rs, +ps: M.Ps, +ps2: M.Ps, +gs: List<&2, Gh>, +ms: List<&2, Fs.Mut>) -> Xr:
  match q:
    case QOpen{+d, +n, +fl, md}:
      Xr{ps2, gopen(fl_dh(fl), r, gpath(d, gs), n, gs), xlog_if(fl_cr(fl), r, xmut(ps, gs, d, n, M.fl_follow(fl)), ms)}
    case QMkdir{+d, +n, md}:
      Xr{ps2, gs, xlog(r, xmut(ps, gs, d, n, False{}), ms)}
    case QUnlink{+d, +n, rm}:
      Xr{ps2, gs, xlog(r, xmut(ps, gs, d, n, False{}), ms)}
    case QSymlink{t, +d, +n}:
      Xr{ps2, gs, xlog(r, xmut(ps, gs, d, n, False{}), ms)}
    case QLink{od, on, +d, +n}:
      Xr{ps2, gs, xlog(r, xmut(ps, gs, d, n, False{}), ms)}
    case QMknod{+d, +n, k, md, x, y}:
      Xr{ps2, gs, xlog(r, xmut(ps, gs, d, n, False{}), ms)}
    case QClose{+fd}:
      Xr{ps2, grm(gs, fd), ms}
    case QLMeta{+d, +n, ch, u, g, cm, md, t, x}:
      Xr{ps2, gs, xlog(r, xmut(ps, gs, d, n, False{}), ms)}
    case _:
      Xr{ps2, gs, ms}

def xstep(x: Xr, +q: Rq) -> Xr:
  match x:
    case Xr{+ps, +gs, +ms}:
      +m = mans(ps, q)
      xnext(q, a_rs(ma_a(m)), ps, ma_ps(m), gs, ms)

# the replay of a trace (last first) from world w
def xrun(tr: List<&2, Ev>, +w: Fs.World) -> Xr:
  match tr:
    case Nil{}:
      Xr{M.Ps{w, []}, [], []}
    case Con{Ev{+q, a}, t}:
      xstep(xrun(t, w), q)

def xr_ms(x: Xr) -> List<&2, Fs.Mut>:
  match x:
    case Xr{ps, gs, ms}:
      ms

# the changes of a trace answered by the model from world w (last first)
def extract_muts(tr: List<&2, Ev>, +w: Fs.World) -> List<&2, Fs.Mut>:
  xr_ms(xrun(tr, w))
