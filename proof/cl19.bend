# bridge-cli L8 (c), part 4: the interface between the lockstep (cl20+)
# and the stdout run's target facts (bridge-clitgt, ct*). TQ(q, W, fds, F):
# a request of the STDOUT run, at world W with descriptors fds, whose answer
# is the same in W and in W1 = W + F (cl16): a name looked up (stat,
# readlink, read-only no-follow open) from a directory that is not cwd or
# by a name that is not F, hitting an old node that is not cwd; a
# descriptor (fstat, readdir, pread) on an old node that is not cwd;
# requests that never look at the world (close, names, messages, the end);
# QAppend (the batch: the file side is cl18 QA). Anything else: Empty.
# slf: the self-archive check fails on both sides at an fstat answer (its
# dev is not 0: the stdout run's odev; its ino is not from_nat(L): F's).
# TQM(t, F): at a running state t, the answered step's self facts and its
# next request's TQ, at t's own world/descriptors (L = nlen(nodes W)).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64
import ./cl16.bend as C16

def tnm(+d: U32, +name: String, +W: Fs.World, +fds: List<&2, M.Fd>, +F: String) -> Type:
  Sigma<&1, &1, {M.cname_ok(name) == True{} : Bool}, _ =>
    Sigma<&1, &1, {C16.dno(M.dres(M.Ps{W, fds}, Tar.m_dir(d)), Fs.cwd(W), F, name) == True{} : Bool}, _ =>
      {C16.hn(M.at(M.Ps{W, fds}, Tar.m_dir(d), name, False{}), Fs.cwd(W), M.nlen(Fs.nodes(W))) == True{} : Bool}>>

def tfd(+fd: U32, +W: Fs.World, +fds: List<&2, M.Fd>) -> Type:
  {C16.hfd(M.fget(fds, U32.to_nat(fd)), Fs.cwd(W), M.nlen(Fs.nodes(W))) == True{} : Bool}

# QStatAt: fst (empty name, a descriptor) is an fstat, else a lookup
def tst(isf: Bool, +d: U32, +name: String, +fo: U32, +W: Fs.World, +fds: List<&2, M.Fd>, +F: String) -> Type:
  match isf:
    case True{}:
      tfd(d, W, fds)
    case False{}:
      Sigma<&1, &1, {Tar.u_nz(fo) == False{} : Bool}, _ => tnm(d, name, W, fds, F)>

def TQ(q: Tar.Req, +W: Fs.World, +fds: List<&2, M.Fd>, +F: String) -> Type:
  match q:
    case Tar.QOpenAt{+d, +name, +fl, md}:
      Sigma<&1, &1, {Tar.m_bit(fl, 4) == False{} : Bool}, _ =>
        Sigma<&1, &1, {M.fl_follow(Tar.m_fl(fl)) == False{} : Bool}, _ => tnm(d, name, W, fds, F)>>
    case Tar.QStatAt{+d, +name, +fo}:
      tst(Bool.and(String.is_empty(name), Bool.not(U32.is_eq(d, 4294967295))), d, name, fo, W, fds, F)
    case Tar.QReadDir{fd}:
      tfd(fd, W, fds)
    case Tar.QReadLinkAt{+d, +name}:
      tnm(d, name, W, fds, F)
    case Tar.QPread{fd, off, a, s, n}:
      tfd(fd, W, fds)
    case Tar.QClose{fd}:
      {True{} == True{} : Bool}
    case Tar.QUserName{i}:
      {True{} == True{} : Bool}
    case Tar.QGroupName{i}:
      {True{} == True{} : Bool}
    case Tar.QSay{l}:
      {True{} == True{} : Bool}
    case Tar.QPrint{l}:
      {True{} == True{} : Bool}
    case Tar.QErrText{e}:
      {True{} == True{} : Bool}
    case Tar.QDie{l}:
      {True{} == True{} : Bool}
    case Tar.QExit{c, l}:
      {True{} == True{} : Bool}
    case Tar.QDone{}:
      {True{} == True{} : Bool}
    case Tar.QThreads{}:
      {True{} == True{} : Bool}
    case Tar.QAppend{n, a, s, k}:
      {True{} == True{} : Bool}
    case _:
      Empty

def slf(st: Tar.Stt, +L: Nat) -> Type:
  match st:
    case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      Sigma<&1, &1, {U64.eq(dev, U64.zero()) == False{} : Bool}, _ => {U64.eq(ino, U64.from_nat(L)) == False{} : Bool}>

def SLK(k: Tar.Sk, a: Tar.Ans, +L: Nat) -> Type:
  match k:
    case Tar.KFstat{fd, path}:
      match a:
        case Tar.AStat{k2, vv, ws}:
          slf(Tar.stt_of(ws), L)
        case _:
          {True{} == True{} : Bool}
    case _:
      {True{} == True{} : Bool}

def SLS(st: Tar.St, a: Tar.Ans, +L: Nat) -> Type:
  match st:
    case Tar.SScan{k, sc, fuel, ob, bx}:
      SLK(k, a, L)
    case _:
      {True{} == True{} : Bool}

def TG(g: Tar.Go, +W: Fs.World, +fds: List<&2, M.Fd>, +F: String) -> Type:
  match g:
    case Tar.Go{q, st}:
      TQ(q, W, fds, F)

def TQM(t: Tar.Mt, +F: String) -> Type:
  match t:
    case Tar.Mt{st, Tar.Mr{a, Tar.Mw{os, M.Ps{W, fds}, inp, out, th, tr, ms, log}, False{}}}:
      Sigma<&1, &1, SLS(st, a, M.nlen(Fs.nodes(W))), _ => TG(Tar.step(st, a), W, fds, F)>
    case Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      {True{} == True{} : Bool}

# the stdout run's start (tar c's create_run before m_run)
def T0(+gz: Bool, +w: Fs.World, roots: List<&2, String>, +level: U32, +threads: U32) -> Tar.Mt:
  Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, True{})), Tar.mw_new(Tar.OqM{}, w, [], threads))

# what bridge-clitgt exports (hypothesis shape for cl20+):
#   CT.TQN(+n: Nat, +gz, +w, +roots, +level, +threads, +F, <Data hyps>) : TQM(Tar.m_steps(n, T0(gz, w, roots, level, threads)), F)
def TQN_T(+n: Nat, +gz: Bool, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32, +F: String) -> Type:
  TQM(Tar.m_steps(n, T0(gz, w, roots, level, threads)), F)

# the file run's batch goes to its settings' out Fo (cl21's moves carry it)
def AQF(q: Tar.Req, +Fo: String) -> Type:
  match q:
    case Tar.QAppend{+n, a, s, k}:
      {n == Fo : String}
    case _:
      {True{} == True{} : Bool}
