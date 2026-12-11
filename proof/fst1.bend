# tar_safe_any's core: whatever the answers (any oracle), the machine's
# trace is safe (T.trace_ok). Invariant: the trace's open descriptors
# (tstate) are R below the directory the machine holds (dpush(d, R)); an
# entry, and the deferred directories' pass, end where they began.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

def tsk(k: T.Kst) -> Maybe<&2, List<&2, T.Hd>>:
  T.tstate(T.k_tr(k))

def ka_a(x: T.Kan) -> T.Ans:
  match x:
    case T.Kan{k, a}:
      a

def dpush(d: M.Dir, +R: List<&2, T.Hd>) -> List<&2, T.Hd>:
  match d:
    case M.DCwd{}:
      R
    case M.DFd{x}:
      T.Hd{x, True{}, False{}} <> R

def tch_k(t: T.Tch) -> T.Kst:
  match t:
    case T.TOk{k, d}:
      k
    case T.TBad{k}:
      k

def tch_h(t: T.Tch, +R: List<&2, T.Hd>) -> List<&2, T.Hd>:
  match t:
    case T.TOk{k, d}:
      dpush(d, R)
    case T.TBad{k}:
      R

def mok(m: Maybe<&2, List<&2, String>>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{cs}:
      T.cs_ok(cs)

def dfs_ok(dfs: List<&2, M.Df>) -> Bool:
  match dfs:
    case Nil{}:
      True{}
    case Con{M.Df{cs, m, un, gn}, t}:
      Bool.and(T.cs_ok(cs), dfs_ok(t))

type Pp is Data:
  Pp{m: Maybe<&2, List<&2, T.Hd>>, b: Bool}

def pp(x: T.Tx) -> Pp:
  match x:
    case T.Tx{k, dfs}:
      Pp{tsk(k), dfs_ok(dfs)}

def pp_m(p: Pp) -> Maybe<&2, List<&2, T.Hd>>:
  match p:
    case Pp{m, b}:
      m

def pp_b(p: Pp) -> Bool:
  match p:
    case Pp{m, b}:
      b

# Bool, handles
# -------------

def or_t(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def AND(a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(False{}, b) == True{} : Bool}, ha)

# the held directory is allowed
def DOK(d: M.Dir, +R: List<&2, T.Hd>) -> {T.dok(d, dpush(d, R)) == True{} : Bool}:
  match d:
    case M.DCwd{}:
      {==}
    case M.DFd{+x}:
      Equal.cong(Bool, Bool, b => Bool.or(Bool.and(b, True{}), T.hdir(R, x)), Nat.is_eq(x, x), True{}, Pk.eq.refl(x))

# ... and stays allowed below another
def DOKW(d: M.Dir, e: M.Dir, +H: List<&2, T.Hd>, +h: {T.dok(d, H) == True{} : Bool}) -> {T.dok(d, dpush(e, H)) == True{} : Bool}:
  match d, e:
    case M.DCwd{}, e:
      {==}
    case M.DFd{+x}, M.DCwd{}:
      h
    case M.DFd{+x}, M.DFd{+y}:
      Equal.trans(Bool, Bool.or(Bool.and(Nat.is_eq(y, x), True{}), T.hdir(H, x)), Bool.or(Bool.and(Nat.is_eq(y, x), True{}), True{}), True{},
        Equal.cong(Bool, Bool, b => Bool.or(Bool.and(Nat.is_eq(y, x), True{}), b), T.hdir(H, x), True{}, h),
        or_t(Bool.and(Nat.is_eq(y, x), True{})))

def RMH(+x: Nat, +dr: Bool, +wr: Bool, +R: List<&2, T.Hd>) -> {T.hrm(T.Hd{x, dr, wr} <> R, x) == R : List<&2, T.Hd>}:
  Equal.cong(Bool, List<&2, T.Hd>, b => Bool.pick(List<&2, T.Hd>, b, R, T.Hd{x, dr, wr} <> T.hrm(R, x)), Nat.is_eq(x, x), True{}, Pk.eq.refl(x))

def RMC.go(b: Bool, +x: Nat, +y: Nat, +R: List<&2, T.Hd>, +hb: {Nat.is_eq(y, x) == b : Bool}) -> {Bool.pick(List<&2, T.Hd>, b, T.Hd{x, True{}, False{}} <> R, T.Hd{y, True{}, False{}} <> T.hrm(T.Hd{x, True{}, False{}} <> R, x)) == T.Hd{y, True{}, False{}} <> R : List<&2, T.Hd>}:
  match b:
    case True{}:
      Equal.cong(Nat, List<&2, T.Hd>, z => T.Hd{z, True{}, False{}} <> R, x, y, Equal.sym(Nat, y, x, Pk.eq.true(y, x, hb)))
    case False{}:
      Equal.cong(List<&2, T.Hd>, List<&2, T.Hd>, l => T.Hd{y, True{}, False{}} <> l, T.hrm(T.Hd{x, True{}, False{}} <> R, x), R, RMH(x, True{}, False{}, R))

# closing the held directory under a newer one
def RMC(+x: Nat, +y: Nat, +R: List<&2, T.Hd>) -> {T.hrm(T.Hd{y, True{}, False{}} <> T.Hd{x, True{}, False{}} <> R, x) == T.Hd{y, True{}, False{}} <> R : List<&2, T.Hd>}:
  RMC.go(Nat.is_eq(y, x), x, y, R, {==})

# Steps
# -----

def STEP(k: T.Kst, +q: T.Rq, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.ka_k(T.ask(k, q))) == T.step(q, ka_a(T.ask(k, q)), H) : Maybe<&2, List<&2, T.Hd>>}:
  match k:
    case T.Kst{+o, +tr}:
      Equal.cong(Maybe<&2, List<&2, T.Hd>>, Maybe<&2, List<&2, T.Hd>>, m => T.tbind(m, T.Ev{q, T.oa_a(T.ask_o(o, q))}), T.tstate(tr), Some{H}, h)

def ATOK(+d: M.Dir, +c: String, +H: List<&2, T.Hd>, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {T.at_ok(d, c, H) == True{} : Bool}:
  Equal.trans(Bool, Bool.and(T.dok(d, H), T.safe_c(c)), Bool.and(True{}, T.safe_c(c)), True{},
    Equal.cong(Bool, Bool, b => Bool.and(b, T.safe_c(c)), T.dok(d, H), True{}, hd), hc)

def CKAT(+d: M.Dir, +c: String, +H: List<&2, T.Hd>, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {T.ck(T.at_ok(d, c, H), H) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.cong(Bool, Maybe<&2, List<&2, T.Hd>>, b => T.ck(b, H), T.at_ok(d, c, H), True{}, ATOK(d, c, H, hd, hc))

def S_MKDIR(+k: T.Kst, +d: M.Dir, +c: String, +md: U32, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.ka_k(T.ask(k, T.QMkdir{d, c, md}))) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QMkdir{d, c, md}))), T.ck(T.at_ok(d, c, H), H), Some{H}, STEP(k, T.QMkdir{d, c, md}, H, h), CKAT(d, c, H, hd, hc))

def S_UNLINK(+k: T.Kst, +d: M.Dir, +c: String, +rm: Bool, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.ka_k(T.ask(k, T.QUnlink{d, c, rm}))) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QUnlink{d, c, rm}))), T.ck(T.at_ok(d, c, H), H), Some{H}, STEP(k, T.QUnlink{d, c, rm}, H, h), CKAT(d, c, H, hd, hc))

def S_SYM(+k: T.Kst, +t: String, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.ka_k(T.ask(k, T.QSymlink{t, d, c}))) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QSymlink{t, d, c}))), T.ck(T.at_ok(d, c, H), H), Some{H}, STEP(k, T.QSymlink{t, d, c}, H, h), CKAT(d, c, H, hd, hc))

def S_MKNOD(+k: T.Kst, +d: M.Dir, +c: String, +nk: M.Nk, +md: U32, +x: U32, +y: U32, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.ka_k(T.ask(k, T.QMknod{d, c, nk, md, x, y}))) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QMknod{d, c, nk, md, x, y}))), T.ck(T.at_ok(d, c, H), H), Some{H}, STEP(k, T.QMknod{d, c, nk, md, x, y}, H, h), CKAT(d, c, H, hd, hc))

def S_OPEN(+k: T.Kst, +d: M.Dir, +c: String, +fl: M.Fl, +md: U32, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +hf: {T.fl_nf(fl) == True{} : Bool}) -> {tsk(T.ka_k(T.ask(k, T.QOpen{d, c, fl, md}))) == Some{T.h_open(fl, T.a_rs(ka_a(T.ask(k, T.QOpen{d, c, fl, md}))), H)} : Maybe<&2, List<&2, T.Hd>>}:
  +X = T.h_open(fl, T.a_rs(ka_a(T.ask(k, T.QOpen{d, c, fl, md}))), H)
  +ha = Equal.trans(Bool, Bool.and(T.at_ok(d, c, H), T.fl_nf(fl)), Bool.and(True{}, T.fl_nf(fl)), True{},
    Equal.cong(Bool, Bool, b => Bool.and(b, T.fl_nf(fl)), T.at_ok(d, c, H), True{}, ATOK(d, c, H, hd, hc)), hf)
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QOpen{d, c, fl, md}))), T.ck(Bool.and(T.at_ok(d, c, H), T.fl_nf(fl)), X), Some{X},
    STEP(k, T.QOpen{d, c, fl, md}, H, h),
    Equal.cong(Bool, Maybe<&2, List<&2, T.Hd>>, b => T.ck(b, X), Bool.and(T.at_ok(d, c, H), T.fl_nf(fl)), True{}, ha))

def S_WRITE(+k: T.Kst, +fd: Nat, +data: List<&2, U32>, +dr: Bool, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{T.Hd{fd, dr, True{}} <> H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.ka_k(T.ask(k, T.QWrite{fd, data}))) == Some{T.Hd{fd, dr, True{}} <> H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QWrite{fd, data}))), T.ck(Bool.or(Bool.and(Nat.is_eq(fd, fd), True{}), T.hwr(H, fd)), T.Hd{fd, dr, True{}} <> H), Some{T.Hd{fd, dr, True{}} <> H},
    STEP(k, T.QWrite{fd, data}, T.Hd{fd, dr, True{}} <> H, h),
    Equal.cong(Bool, Maybe<&2, List<&2, T.Hd>>, b => T.ck(Bool.or(Bool.and(b, True{}), T.hwr(H, fd)), T.Hd{fd, dr, True{}} <> H), Nat.is_eq(fd, fd), True{}, Pk.eq.refl(fd)))

def S_CLOSE(+k: T.Kst, +fd: Nat, +dr: Bool, +wr: Bool, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{T.Hd{fd, dr, wr} <> H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.ka_k(T.ask(k, T.QClose{fd}))) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QClose{fd}))), Some{T.hrm(T.Hd{fd, dr, wr} <> H, fd)}, Some{H},
    STEP(k, T.QClose{fd}, T.Hd{fd, dr, wr} <> H, h),
    Equal.cong(List<&2, T.Hd>, Maybe<&2, List<&2, T.Hd>>, l => Some{l}, T.hrm(T.Hd{fd, dr, wr} <> H, fd), H, RMH(fd, dr, wr, H)))

# closing the held directory
def CLOSE(+k: T.Kst, d: M.Dir, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{dpush(d, R)} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.kclose_dir(k, d)) == Some{R} : Maybe<&2, List<&2, T.Hd>>}:
  match d:
    case M.DCwd{}:
      h
    case M.DFd{+x}:
      S_CLOSE(k, x, True{}, False{}, R, h)

# ... under a newer one
def CLOSE2(+k: T.Kst, d: M.Dir, +fd: Nat, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{T.Hd{fd, True{}, False{}} <> dpush(d, R)} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.kclose_dir(k, d)) == Some{T.Hd{fd, True{}, False{}} <> R} : Maybe<&2, List<&2, T.Hd>>}:
  match d:
    case M.DCwd{}:
      h
    case M.DFd{+x}:
      Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QClose{x}))), Some{T.hrm(T.Hd{fd, True{}, False{}} <> T.Hd{x, True{}, False{}} <> R, x)}, Some{T.Hd{fd, True{}, False{}} <> R},
        STEP(k, T.QClose{x}, T.Hd{fd, True{}, False{}} <> T.Hd{x, True{}, False{}} <> R, h),
        Equal.cong(List<&2, T.Hd>, Maybe<&2, List<&2, T.Hd>>, l => Some{l}, T.hrm(T.Hd{fd, True{}, False{}} <> T.Hd{x, True{}, False{}} <> R, x), T.Hd{fd, True{}, False{}} <> R, RMC(x, fd, R)))

# Components
# ----------

def SINIT(cs: List<&2, String>, +h: {T.all_safe(cs) == True{} : Bool}) -> {T.all_safe(M.sinit(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, Nil{}}:
      {==}
    case Con{+c, Con{+a, +b}}:
      AND(T.safe_c(c), T.all_safe(M.sinit(Con{a, b})), F1.andl(T.safe_c(c), T.all_safe(Con{a, b}), h), SINIT(Con{a, b}, F1.andr(T.safe_c(c), T.all_safe(Con{a, b}), h)))

def SLAST.go(t: List<&2, String>, +c: String, +h: {T.all_safe(Con{c, t}) == True{} : Bool}) -> {T.safe_c(M.slast(Con{c, t})) == True{} : Bool}:
  match t:
    case Nil{}:
      F1.andl(T.safe_c(c), True{}, h)
    case Con{+a, +b}:
      SLAST.go(b, a, F1.andr(T.safe_c(c), T.all_safe(Con{a, b}), h))

def SLAST(cs: List<&2, String>, +h: {T.cs_ok(cs) == True{} : Bool}) -> {T.safe_c(M.slast(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({T.safe_c(M.slast([])) == True{} : Bool}, h)
    case Con{+c, +t}:
      SLAST.go(t, c, h)

def SAFE(cs: List<&2, String>, +h: {T.cs_ok(cs) == True{} : Bool}) -> {T.all_safe(cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({T.all_safe([]) == True{} : Bool}, h)
    case Con{+c, +t}:
      h

def TCL.go(b: Bool, +cs: List<&2, String>, +hb: {T.cs_ok(cs) == b : Bool}) -> {mok(T.tclean_go(b, cs)) == True{} : Bool}:
  match b:
    case True{}:
      hb
    case False{}:
      {==}

def TCL(+p: String) -> {mok(T.tclean(p)) == True{} : Bool}:
  TCL.go(T.cs_ok(M.no_dots(M.comps(p))), M.no_dots(M.comps(p)), {==})

# Reaching a directory
# --------------------

def CHR_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{T.h_open(M.fl_dir(), r, dpush(d, R))} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(tch_k(T.tch_re_r(r, k, d))) == Some{tch_h(T.tch_re_r(r, k, d), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match r:
    case M.ROk{+fd}:
      CLOSE2(k, d, fd, R, h)
    case M.RErr{e}:
      CLOSE(k, d, R, h)

def CHR(x: T.Kan, +d: M.Dir, +R: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.h_open(M.fl_dir(), T.a_rs(ka_a(x)), dpush(d, R))} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(tch_k(T.tch_re(x, d))) == Some{tch_h(T.tch_re(x, d), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      CHR_R(T.a_rs(a), k, d, R, h)

def CHM_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{dpush(d, R)} : Maybe<&2, List<&2, T.Hd>>}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(tch_k(T.tch_mk_r(r, k, d, c))) == Some{tch_h(T.tch_mk_r(r, k, d, c), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match r:
    case M.ROk{v}:
      CHR(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), d, R, S_OPEN(k, d, c, M.fl_dir(), 0, dpush(d, R), h, DOK(d, R), hc, {==}))
    case M.RErr{e}:
      CLOSE(k, d, R, h)

def CHM(x: T.Kan, +d: M.Dir, +c: String, +R: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{dpush(d, R)} : Maybe<&2, List<&2, T.Hd>>}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(tch_k(T.tch_mk(x, d, c))) == Some{tch_h(T.tch_mk(x, d, c), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      CHM_R(T.a_rs(a), k, d, c, R, h, hc)

def CHO_E(e: M.Er, mk: Bool, +k: T.Kst, +d: M.Dir, +c: String, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{dpush(d, R)} : Maybe<&2, List<&2, T.Hd>>}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(tch_k(T.tch_open_r(M.RErr{e}, k, mk, d, c))) == Some{tch_h(T.tch_open_r(M.RErr{e}, k, mk, d, c), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match e, mk:
    case M.ENoEnt{}, True{}:
      CHM(T.ask(k, T.QMkdir{d, c, 511}), d, c, R, S_MKDIR(k, d, c, 511, dpush(d, R), h, DOK(d, R), hc), hc)
    case M.ENoEnt{}, False{}:
      CLOSE(k, d, R, h)
    case M.EExist{}, True{}:
      CLOSE(k, d, R, h)
    case M.EExist{}, False{}:
      CLOSE(k, d, R, h)
    case M.ENotDir{}, True{}:
      CLOSE(k, d, R, h)
    case M.ENotDir{}, False{}:
      CLOSE(k, d, R, h)
    case M.ENotEmpty{}, True{}:
      CLOSE(k, d, R, h)
    case M.ENotEmpty{}, False{}:
      CLOSE(k, d, R, h)
    case M.EIsDir{}, True{}:
      CLOSE(k, d, R, h)
    case M.EIsDir{}, False{}:
      CLOSE(k, d, R, h)
    case M.EOther{}, True{}:
      CLOSE(k, d, R, h)
    case M.EOther{}, False{}:
      CLOSE(k, d, R, h)

def CHO_R(r: M.Rs, mk: Bool, +k: T.Kst, +d: M.Dir, +c: String, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{T.h_open(M.fl_dir(), r, dpush(d, R))} : Maybe<&2, List<&2, T.Hd>>}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(tch_k(T.tch_open_r(r, k, mk, d, c))) == Some{tch_h(T.tch_open_r(r, k, mk, d, c), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match r, mk:
    case M.ROk{+fd}, True{}:
      CLOSE2(k, d, fd, R, h)
    case M.ROk{+fd}, False{}:
      CLOSE2(k, d, fd, R, h)
    case M.RErr{+e}, +m:
      CHO_E(e, m, k, d, c, R, h, hc)

def CHO(x: T.Kan, +mk: Bool, +d: M.Dir, +c: String, +R: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.h_open(M.fl_dir(), T.a_rs(ka_a(x)), dpush(d, R))} : Maybe<&2, List<&2, T.Hd>>}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(tch_k(T.tch_open(x, mk, d, c))) == Some{tch_h(T.tch_open(x, mk, d, c), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      CHO_R(T.a_rs(a), mk, k, d, c, R, h, hc)

# a chain of safe components keeps the invariant
def CH(cs: List<&2, String>, t: T.Tch, +mk: Bool, +R: List<&2, T.Hd>, +h: {tsk(tch_k(t)) == Some{tch_h(t, R)} : Maybe<&2, List<&2, T.Hd>>}, +hs: {T.all_safe(cs) == True{} : Bool}) -> {tsk(tch_k(T.tchain(cs, t, mk))) == Some{tch_h(T.tchain(cs, t, mk), R)} : Maybe<&2, List<&2, T.Hd>>}:
  match cs, t:
    case Nil{}, T.TOk{k, d}:
      h
    case Nil{}, T.TBad{k}:
      h
    case Con{+c, +rest}, T.TOk{+k, +d}:
      +hc = F1.andl(T.safe_c(c), T.all_safe(rest), hs)
      CH(rest, T.tch_open(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), mk, d, c), mk, R,
        CHO(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), mk, d, c, R, S_OPEN(k, d, c, M.fl_dir(), 0, dpush(d, R), h, DOK(d, R), hc, {==}), hc),
        F1.andr(T.safe_c(c), T.all_safe(rest), hs))
    case Con{c, rest}, T.TBad{k}:
      h

# Metadata, unlinking, files
# --------------------------

def FM3(x: T.Kan, +root: Bool, +uid: U32, +fd: Nat, +m: Fs.Meta, +dr: Bool, +wr: Bool, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.Hd{fd, dr, wr} <> H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.tfm3(x, root, uid, fd, m)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      +q = {T.QFMeta{fd, root, uid, M.own_id(T.a_id(a), M.m_gid(m)), M.m_mode(m), M.m_mtime(m), M.m_ns(m)} : T.Rq}
      S_CLOSE(T.ka_k(T.ask(k, q)), fd, dr, wr, H, STEP(k, q, T.Hd{fd, dr, wr} <> H, h))

def FM2(x: T.Kan, +root: Bool, +fd: Nat, +m: Fs.Meta, +gn: String, +dr: Bool, +wr: Bool, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.Hd{fd, dr, wr} <> H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.tfm2(x, root, fd, m, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      FM3(T.ask(k, T.QGid{gn}), root, M.own_id(T.a_id(a), M.m_uid(m)), fd, m, dr, wr, H, STEP(k, T.QGid{gn}, T.Hd{fd, dr, wr} <> H, h))

def FM1(x: T.Kan, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +dr: Bool, +wr: Bool, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.Hd{fd, dr, wr} <> H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.tfm1(x, fd, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      FM2(T.ask(k, T.QUid{un}), T.a_root(a), fd, m, gn, dr, wr, H, STEP(k, T.QUid{un}, T.Hd{fd, dr, wr} <> H, h))

# fchown/fchmod/futimens then close: the descriptor's handle dropped
def FMX(+k: T.Kst, +fd: Nat, +m: Fs.Meta, +un: String, +gn: String, +dr: Bool, +wr: Bool, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{T.Hd{fd, dr, wr} <> H} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.tfmeta_x(k, fd, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  FM1(T.ask(k, T.QWho{}), fd, m, un, gn, dr, wr, H, STEP(k, T.QWho{}, T.Hd{fd, dr, wr} <> H, h))

def LM3(x: T.Kan, +root: Bool, +uid: U32, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tlm3(x, root, uid, d, c, chmod, m)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      +q = {T.QLMeta{d, c, root, uid, M.own_id(T.a_id(a), M.m_gid(m)), chmod, M.m_mode(m), M.m_mtime(m), M.m_ns(m)} : T.Rq}
      Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, q))), T.ck(T.at_ok(d, c, H), H), Some{H}, STEP(k, q, H, h), CKAT(d, c, H, hd, hc))

def LM2(x: T.Kan, +root: Bool, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tlm2(x, root, d, c, chmod, m, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      LM3(T.ask(k, T.QGid{gn}), root, M.own_id(T.a_id(a), M.m_uid(m)), d, c, chmod, m, H, STEP(k, T.QGid{gn}, H, h), hd, hc)

def LM1(x: T.Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tlm1(x, d, c, chmod, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      LM2(T.ask(k, T.QUid{un}), T.a_root(a), d, c, chmod, m, gn, H, STEP(k, T.QUid{un}, H, h), hd, hc)

def LMR(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tlmeta_r(r, k, d, c, chmod, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match r:
    case M.ROk{v}:
      LM1(T.ask(k, T.QWho{}), d, c, chmod, m, un, gn, H, STEP(k, T.QWho{}, H, h), hd, hc)
    case M.RErr{e}:
      h

def LMX(x: T.Kan, +d: M.Dir, +c: String, +chmod: Bool, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tlmeta_x(x, d, c, chmod, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      LMR(T.a_rs(a), k, d, c, chmod, m, un, gn, H, h, hd, hc)

def TRM_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.trm_r(r, k, d, c)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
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
      S_UNLINK(k, d, c, True{}, H, h, hd, hc)
    case M.RErr{M.EOther{}}:
      h

def TRM(x: T.Kan, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.trm_first(x, d, c)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      TRM_R(T.a_rs(a), k, d, c, H, h, hd, hc)

def UNF(+k: T.Kst, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tunlink_first(k, d, c)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  TRM(T.ask(k, T.QUnlink{d, c, False{}}), d, c, H, S_UNLINK(k, d, c, False{}, H, h, hd, hc), hd, hc)

def TREG_R(r: M.Rs, +k: T.Kst, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{T.h_open(M.fl_new(), r, H)} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.treg_r(r, k, data, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match r:
    case M.ROk{+fd}:
      FMX(T.ka_k(T.ask(k, T.QWrite{fd, data})), fd, m, un, gn, False{}, True{}, H, S_WRITE(k, fd, data, False{}, H, h))
    case M.RErr{e}:
      h

def TREG(x: T.Kan, +data: List<&2, U32>, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.h_open(M.fl_new(), T.a_rs(ka_a(x)), H)} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.treg(x, data, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      TREG_R(T.a_rs(a), k, data, m, un, gn, H, h)

def TDEV_R(root: Bool, +k: T.Kst, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tdev_r(root, k, d, c, nk, m, maj, min, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match root:
    case True{}:
      +u = T.tunlink_first(k, d, c)
      LMX(T.ask(u, T.QMknod{d, c, nk, 384, maj, min}), d, c, True{}, m, un, gn, H, S_MKNOD(u, d, c, nk, 384, maj, min, H, UNF(k, d, c, H, h, hd, hc), hd, hc), hd, hc)
    case False{}:
      h

def TDEV(x: T.Kan, +d: M.Dir, +c: String, +nk: M.Nk, +m: Fs.Meta, +maj: U32, +min: U32, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tdev(x, d, c, nk, m, maj, min, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      TDEV_R(T.a_root(a), k, d, c, nk, m, maj, min, un, gn, H, h, hd, hc)

def TLINK_CH(t: T.Tch, +tc: String, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(tch_k(t)) == Some{tch_h(t, H)} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +htc: {T.safe_c(tc) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tlink_ch(t, tc, d, c)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match t:
    case T.TOk{+k, +td}:
      +G = dpush(td, H)
      +ha = AND(T.at_ok(td, tc, G), T.at_ok(d, c, G), ATOK(td, tc, G, DOK(td, H), htc), ATOK(d, c, G, DOKW(d, td, H, hd), hc))
      +h1 = Equal.trans(Maybe<&2, List<&2, T.Hd>>, tsk(T.ka_k(T.ask(k, T.QLink{td, tc, d, c}))), T.ck(Bool.and(T.at_ok(td, tc, G), T.at_ok(d, c, G)), G), Some{G},
        STEP(k, T.QLink{td, tc, d, c}, G, h),
        Equal.cong(Bool, Maybe<&2, List<&2, T.Hd>>, b => T.ck(b, G), Bool.and(T.at_ok(td, tc, G), T.at_ok(d, c, G)), True{}, ha))
      CLOSE(T.ka_k(T.ask(k, T.QLink{td, tc, d, c})), td, H, h1)
    case T.TBad{k}:
      h

def TLINK_S(same: Bool, +tcs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +ht: {T.cs_ok(tcs) == True{} : Bool}) -> {tsk(T.tlink_s(same, tcs, k, d, c)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match same:
    case True{}:
      h
    case False{}:
      +u = T.tunlink_first(k, d, c)
      +t0 = {T.TOk{u, M.DCwd{}} : T.Tch}
      TLINK_CH(T.tchain(M.sinit(tcs), t0, False{}), M.slast(tcs), d, c, H, CH(M.sinit(tcs), t0, False{}, H, UNF(k, d, c, H, h, hd, hc), SINIT(tcs, SAFE(tcs, ht))), hd, SLAST(tcs, ht), hc)

def TLINK_T(t: Maybe<&2, List<&2, String>>, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +ht: {mok(t) == True{} : Bool}) -> {tsk(T.tlink_t(t, cs, k, d, c)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match t:
    case None{}:
      h
    case Some{+tcs}:
      TLINK_S(M.seq(tcs, cs), tcs, k, d, c, H, h, hd, hc, ht)

# a non-directory: every request safe, no handle left
def TFILE(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +c: String, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tfile(e, cs, k, d, c, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match e:
    case Fs.EReg{+m, +data}:
      +u = T.tunlink_first(k, d, c)
      TREG(T.ask(u, T.QOpen{d, c, M.fl_new(), 384}), data, m, un, gn, H, S_OPEN(u, d, c, M.fl_new(), 384, H, UNF(k, d, c, H, h, hd, hc), hd, hc, {==}))
    case Fs.ESym{+m, +t}:
      +u = T.tunlink_first(k, d, c)
      LMX(T.ask(u, T.QSymlink{t, d, c}), d, c, False{}, m, un, gn, H, S_SYM(u, t, d, c, H, UNF(k, d, c, H, h, hd, hc), hd, hc), hd, hc)
    case Fs.EFifo{+m}:
      +u = T.tunlink_first(k, d, c)
      LMX(T.ask(u, T.QMknod{d, c, M.NkFifo{}, 384, 0, 0}), d, c, True{}, m, un, gn, H, S_MKNOD(u, d, c, M.NkFifo{}, 384, 0, 0, H, UNF(k, d, c, H, h, hd, hc), hd, hc), hd, hc)
    case Fs.EDev{+m, +b, +x, +y}:
      TDEV(T.ask(k, T.QWho{}), d, c, M.blk_nk(b), m, x, y, un, gn, H, STEP(k, T.QWho{}, H, h), hd, hc)
    case Fs.ELink{+to}:
      TLINK_T(T.tclean(to), cs, k, d, c, H, h, hd, hc, TCL(to))
    case Fs.EDir{m}:
      h

# Directories, entries
# --------------------

def PP(+k: T.Kst, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.Tx{k, dfs}) == Pp{Some{H}, True{}} : Pp}:
  Equal.trans(Pp, Pp{tsk(k), dfs_ok(dfs)}, Pp{Some{H}, dfs_ok(dfs)}, Pp{Some{H}, True{}},
    Equal.cong(Maybe<&2, List<&2, T.Hd>>, Pp, m => Pp{m, dfs_ok(dfs)}, tsk(k), Some{H}, h),
    Equal.cong(Bool, Pp, b => Pp{Some{H}, b}, dfs_ok(dfs), True{}, hd))

def PPC(+k: T.Kst, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.Tx{k, M.Df{cs, m, un, gn} <> dfs}) == Pp{Some{H}, True{}} : Pp}:
  PP(k, M.Df{cs, m, un, gn} <> dfs, H, h, AND(T.cs_ok(cs), dfs_ok(dfs), hcs, hd))

def TDM2_R(r: M.Rs, +k: T.Kst, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tdir_mk2_r(r, k, M.Df{cs, m, un, gn}, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match r:
    case M.ROk{v}:
      PPC(k, cs, m, un, gn, dfs, H, h, hcs, hd)
    case M.RErr{e}:
      PP(k, dfs, H, h, hd)

def TDM2(x: T.Kan, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tdir_mk2(x, M.Df{cs, m, un, gn}, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match x:
    case T.Kan{+k, +a}:
      TDM2_R(T.a_rs(a), k, cs, m, un, gn, dfs, H, h, hcs, hd)

def TDEX_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{T.h_open(M.fl_dir(), r, H)} : Maybe<&2, List<&2, T.Hd>>}, +hdd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tdir_ex_r(r, k, d, c, M.Df{cs, m, un, gn}, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match r:
    case M.ROk{+fd}:
      PPC(T.ka_k(T.ask(k, T.QClose{fd})), cs, m, un, gn, dfs, H, S_CLOSE(k, fd, True{}, False{}, H, h), hcs, hd)
    case M.RErr{e}:
      +u = T.tunlink_first(k, d, c)
      TDM2(T.ask(u, T.QMkdir{d, c, 448}), cs, m, un, gn, dfs, H, S_MKDIR(u, d, c, 448, H, UNF(k, d, c, H, h, hdd, hc), hdd, hc), hcs, hd)

def TDEX(x: T.Kan, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.h_open(M.fl_dir(), T.a_rs(ka_a(x)), H)} : Maybe<&2, List<&2, T.Hd>>}, +hdd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tdir_ex(x, d, c, M.Df{cs, m, un, gn}, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match x:
    case T.Kan{+k, +a}:
      TDEX_R(T.a_rs(a), k, d, c, cs, m, un, gn, dfs, H, h, hdd, hc, hcs, hd)

def TDMK_R(r: M.Rs, +k: T.Kst, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hdd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tdir_mk_r(r, k, d, c, M.Df{cs, m, un, gn}, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match r:
    case M.ROk{v}:
      PPC(k, cs, m, un, gn, dfs, H, h, hcs, hd)
    case M.RErr{M.EExist{}}:
      TDEX(T.ask(k, T.QOpen{d, c, M.fl_dir(), 0}), d, c, cs, m, un, gn, dfs, H, S_OPEN(k, d, c, M.fl_dir(), 0, H, h, hdd, hc, {==}), hdd, hc, hcs, hd)
    case M.RErr{M.ENoEnt{}}:
      PP(k, dfs, H, h, hd)
    case M.RErr{M.ENotDir{}}:
      PP(k, dfs, H, h, hd)
    case M.RErr{M.ENotEmpty{}}:
      PP(k, dfs, H, h, hd)
    case M.RErr{M.EIsDir{}}:
      PP(k, dfs, H, h, hd)
    case M.RErr{M.EOther{}}:
      PP(k, dfs, H, h, hd)

def TDMK(x: T.Kan, +d: M.Dir, +c: String, +cs: List<&2, String>, +m: Fs.Meta, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hdd: {T.dok(d, H) == True{} : Bool}, +hc: {T.safe_c(c) == True{} : Bool}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tdir_mk(x, d, c, M.Df{cs, m, un, gn}, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match x:
    case T.Kan{+k, +a}:
      TDMK_R(T.a_rs(a), k, d, c, cs, m, un, gn, dfs, H, h, hdd, hc, hcs, hd)

def TLAST.go(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hdd: {T.dok(d, H) == True{} : Bool}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}, +hc: {T.safe_c(M.slast(cs)) == True{} : Bool}) -> {pp(T.tlast(e, cs, k, d, un, gn, dfs)) == Pp{Some{H}, True{}} : Pp}:
  match e:
    case Fs.EDir{+m}:
      TDMK(T.ask(k, T.QMkdir{d, M.slast(cs), 448}), d, M.slast(cs), cs, m, un, gn, dfs, H, S_MKDIR(k, d, M.slast(cs), 448, H, h, hdd, hc), hdd, hc, hcs, hd)
    case Fs.EReg{+m, +data}:
      PP(T.tfile(Fs.EReg{m, data}, cs, k, d, M.slast(cs), un, gn), dfs, H, TFILE(Fs.EReg{m, data}, cs, k, d, M.slast(cs), un, gn, H, h, hdd, hc), hd)
    case Fs.ESym{+m, +t}:
      PP(T.tfile(Fs.ESym{m, t}, cs, k, d, M.slast(cs), un, gn), dfs, H, TFILE(Fs.ESym{m, t}, cs, k, d, M.slast(cs), un, gn, H, h, hdd, hc), hd)
    case Fs.EFifo{+m}:
      PP(T.tfile(Fs.EFifo{m}, cs, k, d, M.slast(cs), un, gn), dfs, H, TFILE(Fs.EFifo{m}, cs, k, d, M.slast(cs), un, gn, H, h, hdd, hc), hd)
    case Fs.EDev{+m, +b, +x, +y}:
      PP(T.tfile(Fs.EDev{m, b, x, y}, cs, k, d, M.slast(cs), un, gn), dfs, H, TFILE(Fs.EDev{m, b, x, y}, cs, k, d, M.slast(cs), un, gn, H, h, hdd, hc), hd)
    case Fs.ELink{+to}:
      PP(T.tfile(Fs.ELink{to}, cs, k, d, M.slast(cs), un, gn), dfs, H, TFILE(Fs.ELink{to}, cs, k, d, M.slast(cs), un, gn, H, h, hdd, hc), hd)

def TLAST(e: Fs.EKind, +cs: List<&2, String>, +k: T.Kst, +d: M.Dir, +un: String, +gn: String, +dfs: List<&2, M.Df>, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{H} : Maybe<&2, List<&2, T.Hd>>}, +hdd: {T.dok(d, H) == True{} : Bool}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tlast(e, cs, k, d, un, gn, dfs)) == Pp{Some{H}, True{}} : Pp}:
  TLAST.go(e, cs, k, d, un, gn, dfs, H, h, hdd, hcs, hd, SLAST(cs, hcs))

def TXCLOSE(x: T.Tx, +d: M.Dir, +R: List<&2, T.Hd>, +h: {pp(x) == Pp{Some{dpush(d, R)}, True{}} : Pp}) -> {pp(T.tx_close(x, d)) == Pp{Some{R}, True{}} : Pp}:
  match x:
    case T.Tx{+k, +dfs}:
      +hm = Equal.cong(Pp, Maybe<&2, List<&2, T.Hd>>, p => pp_m(p), pp(T.Tx{k, dfs}), Pp{Some{dpush(d, R)}, True{}}, h)
      +hb = Equal.cong(Pp, Bool, p => pp_b(p), pp(T.Tx{k, dfs}), Pp{Some{dpush(d, R)}, True{}}, h)
      PP(T.kclose_dir(k, d), dfs, R, CLOSE(k, d, R, hm), hb)

def TXCH(t: T.Tch, +e: Fs.EKind, +cs: List<&2, String>, +un: String, +gn: String, +dfs: List<&2, M.Df>, +R: List<&2, T.Hd>, +h: {tsk(tch_k(t)) == Some{tch_h(t, R)} : Maybe<&2, List<&2, T.Hd>>}, +hcs: {T.cs_ok(cs) == True{} : Bool}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tx_ch(t, e, cs, un, gn, dfs)) == Pp{Some{R}, True{}} : Pp}:
  match t:
    case T.TOk{+k, +d}:
      TXCLOSE(T.tlast(e, cs, k, d, un, gn, dfs), d, R, TLAST(e, cs, k, d, un, gn, dfs, dpush(d, R), h, DOK(d, R), hcs, hd))
    case T.TBad{+k}:
      PP(k, dfs, R, h, hd)

def TXCL(m: Maybe<&2, List<&2, String>>, +e: Fs.EKind, +un: String, +gn: String, +k: T.Kst, +dfs: List<&2, M.Df>, +R: List<&2, T.Hd>, +hm: {mok(m) == True{} : Bool}, +h: {tsk(k) == Some{R} : Maybe<&2, List<&2, T.Hd>>}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {pp(T.tx_clean(m, e, un, gn, k, dfs)) == Pp{Some{R}, True{}} : Pp}:
  match m:
    case None{}:
      PP(k, dfs, R, h, hd)
    case Some{+cs}:
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      TXCH(T.tchain(M.sinit(cs), t0, True{}), e, cs, un, gn, dfs, R, CH(M.sinit(cs), t0, True{}, R, h, SINIT(cs, SAFE(cs, hm))), hm, hd)

# an entry leaves the trace's descriptors as they were
def TXENT(x: Fs.Xe, st: T.Tx, +R: List<&2, T.Hd>, +h: {pp(st) == Pp{Some{R}, True{}} : Pp}) -> {pp(T.tx_ent(x, st)) == Pp{Some{R}, True{}} : Pp}:
  match x, st:
    case Fs.Xe{Fs.Ent{+p, +e}, +un, +gn}, T.Tx{+k, +dfs}:
      +hm = Equal.cong(Pp, Maybe<&2, List<&2, T.Hd>>, q => pp_m(q), pp(T.Tx{k, dfs}), Pp{Some{R}, True{}}, h)
      +hb = Equal.cong(Pp, Bool, q => pp_b(q), pp(T.Tx{k, dfs}), Pp{Some{R}, True{}}, h)
      TXCL(T.tclean(p), e, un, gn, k, dfs, R, TCL(p), hm, hb)

def TXALL(xs: List<&2, Fs.Xe>, +st: T.Tx, +R: List<&2, T.Hd>, +h: {pp(st) == Pp{Some{R}, True{}} : Pp}) -> {pp(T.tx_all(xs, st)) == Pp{Some{R}, True{}} : Pp}:
  match xs:
    case Nil{}:
      h
    case Con{+x, t}:
      TXALL(t, T.tx_ent(x, st), R, TXENT(x, st, R, h))

# The deferred directories, the run
# ---------------------------------

def TFIN_R(r: M.Rs, +k: T.Kst, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(k) == Some{T.h_open(M.fl_dir(), r, H)} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.tfin_r(r, k, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match r:
    case M.ROk{+fd}:
      FMX(k, fd, m, un, gn, True{}, False{}, H, h)
    case M.RErr{e}:
      h

def TFIN_OPEN(x: T.Kan, +m: Fs.Meta, +un: String, +gn: String, +H: List<&2, T.Hd>, +h: {tsk(T.ka_k(x)) == Some{T.h_open(M.fl_dir(), T.a_rs(ka_a(x)), H)} : Maybe<&2, List<&2, T.Hd>>}) -> {tsk(T.tfin_open(x, m, un, gn)) == Some{H} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Kan{+k, +a}:
      TFIN_R(T.a_rs(a), k, m, un, gn, H, h)

def TFIN_CH(t: T.Tch, +c: String, +m: Fs.Meta, +un: String, +gn: String, +R: List<&2, T.Hd>, +h: {tsk(tch_k(t)) == Some{tch_h(t, R)} : Maybe<&2, List<&2, T.Hd>>}, +hc: {T.safe_c(c) == True{} : Bool}) -> {tsk(T.tfin_ch(t, c, m, un, gn)) == Some{R} : Maybe<&2, List<&2, T.Hd>>}:
  match t:
    case T.TOk{+k, +d}:
      +x = T.ask(k, T.QOpen{d, c, M.fl_dir(), 0})
      CLOSE(T.tfin_open(x, m, un, gn), d, R, TFIN_OPEN(x, m, un, gn, dpush(d, R), S_OPEN(k, d, c, M.fl_dir(), 0, dpush(d, R), h, DOK(d, R), hc, {==})))
    case T.TBad{k}:
      h

def TXFIN(dfs: List<&2, M.Df>, +k: T.Kst, +R: List<&2, T.Hd>, +h: {tsk(k) == Some{R} : Maybe<&2, List<&2, T.Hd>>}, +hd: {dfs_ok(dfs) == True{} : Bool}) -> {tsk(T.tx_fin(dfs, k)) == Some{R} : Maybe<&2, List<&2, T.Hd>>}:
  match dfs:
    case Nil{}:
      h
    case Con{M.Df{+cs, +m, +un, +gn}, +t}:
      +hcs = F1.andl(T.cs_ok(cs), dfs_ok(t), hd)
      +t0 = {T.TOk{k, M.DCwd{}} : T.Tch}
      +ch = T.tchain(M.sinit(cs), t0, False{})
      TXFIN(t, T.tfin_ch(ch, M.slast(cs), m, un, gn), R,
        TFIN_CH(ch, M.slast(cs), m, un, gn, R, CH(M.sinit(cs), t0, False{}, R, h, SINIT(cs, SAFE(cs, hcs))), SLAST(cs, hcs)),
        F1.andr(T.cs_ok(cs), dfs_ok(t), hd))

def TXSFIN(x: T.Tx, +R: List<&2, T.Hd>, +h: {pp(x) == Pp{Some{R}, True{}} : Pp}) -> {tsk(T.txs_fin(x)) == Some{R} : Maybe<&2, List<&2, T.Hd>>}:
  match x:
    case T.Tx{+k, +dfs}:
      +hm = Equal.cong(Pp, Maybe<&2, List<&2, T.Hd>>, q => pp_m(q), pp(T.Tx{k, dfs}), Pp{Some{R}, True{}}, h)
      +hb = Equal.cong(Pp, Bool, q => pp_b(q), pp(T.Tx{k, dfs}), Pp{Some{R}, True{}}, h)
      TXFIN(dfs, k, R, hm, hb)

# any oracle: the run's trace ends with no descriptor open, every request safe
def RUN(+xs: List<&2, Fs.Xe>, +o: T.Orc) -> {tsk(T.fs_run(xs, o)) == Some{[]} : Maybe<&2, List<&2, T.Hd>>}:
  +st = {T.Tx{T.Kst{o, []}, []} : T.Tx}
  TXSFIN(T.tx_all(xs, st), [], TXALL(xs, st, [], {==}))

# tar_safe_any's core: any entries, any answers
def SAFE_ANY(+xs: List<&2, Fs.Xe>, +as: List<&2, T.Ans>) -> {T.trace_ok(T.fs_apply_tr(xs, as)) == True{} : Bool}:
  Equal.cong(Maybe<&2, List<&2, T.Hd>>, Bool, m => T.is_some(m), tsk(T.fs_run(xs, T.OA{as})), Some{[]}, RUN(xs, T.OA{as}))

# ... and the model's answers from any world
def SAFE_W(+xs: List<&2, Fs.Xe>, +w: Fs.World) -> {T.trace_ok(T.fs_apply_trw(xs, w)) == True{} : Bool}:
  Equal.cong(Maybe<&2, List<&2, T.Hd>>, Bool, m => T.is_some(m), tsk(T.fs_run(xs, T.OM{M.Ps{w, []}})), Some{[]}, RUN(xs, T.OM{M.Ps{w, []}}))
