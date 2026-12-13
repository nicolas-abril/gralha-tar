# tar_check, part 2: the run's invariant J over the create states and G,
# what each create def's move must give. (Definitions, and the leaves.)
#
# R = m_answer(q, mw), the model's answer to a move's request. G(g, mw):
# the move Go{q, st} either runs on (mr_stop R False, and J holds of st
# with R's answer and world), or stops, and then (Stop) it ended well
# (SEnd) exactly when create_ok holds: a death (QDie / QExit, state SDie)
# owes create_ok False (DIE), the end (FIN) create_ok True; a death the
# invariant rules out is DIEF. J(st, a, mw): the model answers (OqM) on Ps{w, fds}, and
# JS per state: a scan point (SPT: cr7's CI with the batch's error flag,
# chk on), the batch states with the scan done whenever their stream is in
# its zero blocks (zd), and per scan request (JK) the member pending.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr7.bend as C7
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./cr5.bend as C5
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ../fst.bend as Ft

# a model answer's parts
def mr_ans(r: Tar.Mr) -> Tar.Ans:
  match r:
    case Tar.Mr{a, mw, s}:
      a

def mr_mw(r: Tar.Mr) -> Tar.Mw:
  match r:
    case Tar.Mr{a, mw, s}:
      mw

def mr_stop(r: Tar.Mr) -> Bool:
  match r:
    case Tar.Mr{a, mw, s}:
      s

def mw_ps(mw: Tar.Mw) -> M.Ps:
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      ps

def mw_os(mw: Tar.Mw) -> Tar.Oq:
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      os

def is_oqm(o: Tar.Oq) -> Bool:
  match o:
    case Tar.OqM{}:
      True{}
    case _:
      False{}

# the stream in its end's zero blocks (only once the scan is done)
def zd(src: Tar.Cs) -> Bool:
  match src:
    case Tar.CsZero{left}:
      True{}
    case Tar.CsDone{}:
      True{}
    case _:
      False{}

def imp(a: Bool, +b: Bool) -> Bool:
  Bool.or(Bool.not(a), b)

# the settings: checked, not verbose, to the standard output
def bok(+c: Tar.Cfg) -> Type:
  Sigma<&1, &1, {Tar.cfg_chk(c) == True{} : Bool}, _ =>
  Sigma<&1, &1, {Tar.cfg_verbose(c) == False{} : Bool}, _ =>
  {Tar.cfg_out(c) == "/dev/stdout" : String}>>

# a regular file's data from at: descriptor fd open (read-only, offset 0)
# on node i, a regular file whose data's length is size, at <= size
def DRF(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +at: U64.U64) -> Type:
  Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, U32>, data =>
  Sigma<&1, &1, {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, False{}, 0n} : M.Fd}, _ =>
  Sigma<&1, &1, {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, _ =>
  Sigma<&1, &1, {U64.to_nat(size) == Pk.lenn(data) : Nat}, _ =>
  {Nat.is_lt(U64.to_nat(size), U64.to_nat(at)) == False{} : Bool}>>>>>>

# a member's data to come: none, or a regular file's from its start
def DRZ(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64) -> Type:
  Either<&1, &1, {U64.is_zero(size) == True{} : Bool}, DRF(w, fds, fd, size, U64.zero())>

# the stream's data reads are the model's file's (a member's head: DRZ;
# its data: DRF)
def DI(+w: Fs.World, +fds: List<&2, M.Fd>, src: Tar.Cs) -> Type:
  match src:
    case Tar.CsHead{h, len, +fd, +size, path}:
      DRZ(w, fds, fd, size)
    case Tar.CsData{+fd, +size, +at, path}:
      DRF(w, fds, fd, size, at)
    case _:
      Unit

def DIK(+w: Fs.World, +fds: List<&2, M.Fd>, k: Tar.Ka) -> Type:
  match k:
    case Tar.KaNext{src, dw}:
      DI(w, fds, src)
    case Tar.KaTrailer{}:
      Unit

def is_arr(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AArr{x}:
      True{}
    case _:
      False{}

def is_go(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AGo{}:
      True{}
    case _:
      False{}

def is_str(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AStr{e, s}:
      True{}
    case _:
      False{}

# a read answered in full
def rd_ok(a: Tar.Ans, +n: U32) -> Bool:
  match a:
    case Tar.ARead{x, err, got}:
      Bool.and(U32.is_eq(err, 0), U32.is_eq(got, n))
    case _:
      False{}

def sk_ok(k: Tar.Sk, a: Tar.Ans) -> Bool:
  match k:
    case Tar.KErr{line}:
      is_str(a)
    case _:
      True{}

# the answer is of the kind the state asked for (a read: in full)
def ak(st: Tar.St, a: Tar.Ans) -> Bool:
  match st:
    case Tar.SCrHead{sc, bx}:
      is_arr(a)
    case Tar.SScan{k, sc, fuel, ob, bx}:
      sk_ok(k, a)
    case Tar.SCRead{fuel, more, src, cap, pos, +n, path, sc, bx}:
      rd_ok(a, n)
    case Tar.SCRd{fuel, more, src, arr, cap, pos, sc, bx}:
      is_go(a)
    case Tar.SCPlain{src, done, sc, bx}:
      is_arr(a)
    case Tar.SCParts{parts, kk, sc, bx}:
      is_arr(a)
    case Tar.SCTrail{bx}:
      is_arr(a)
    case _:
      True{}

# a scan point
def SPT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>) -> Type:
  Sigma<&1, &1, List<&2, C4.Mf>, mfs => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, M.Hl>, hl =>
  Sigma<&1, &1, C7.CI(w, roots0, U, B40, B64, sc, Tar.bx_is_bad(bx), fds, mfs, xs, hl), _ =>
  bok(Tar.bx_cfg(bx))>>>>

# a scan point with no claim on the error flag (a root just missed: the
# error is reported next; roots_hit of roots0 is False)
def SPN(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>) -> Type:
  Sigma<&1, &1, List<&2, C4.Mf>, mfs => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, M.Hl>, hl =>
  Sigma<&1, &1, C7.CW(w, roots0, B40, Tar.sc_roots_of(sc), mfs, M.Va{xs, hl}), _ =>
  Sigma<&1, &1, Nat, B =>
  Sigma<&1, &1, C7.CM(w, U, B64, sc, fds, mfs, xs, hl, B), _ =>
  Sigma<&1, &1, {Wo.roots_hit(w, roots0) == False{} : Bool}, _ =>
  bok(Tar.bx_cfg(bx))>>>>>>>

# a stat answer that failed
def astat_bad(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AStat{k, v, ws}:
      Bool.not(U32.is_eq(k, 0))
    case _:
      False{}

# an open's answer that failed
def akb(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AKv{k, v}:
      Bool.not(U32.is_eq(k, 0))
    case _:
      False{}

# a member pending: its path p, node i, walk fuel g below it; the walk's
# part owes its entry (vemit) and its frame; the machine's part is the
# scan's with the model frames mfs left after it
def PK(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat) -> Type:
  Sigma<&1, &1, C7.CW(w, roots0, B40, Tar.sc_roots_of(sc), C4.Mf{String.append(p, "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> mfs, M.vemit(True{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl})), _ =>
  Sigma<&1, &1, C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, Tar.sc_roots_of(sc))), _ =>
  Sigma<&1, &1, bok(Tar.bx_cfg(bx)), _ =>
  {Bool.and(Sm.kb_node(M.nget(Fs.nodes(w), i), B40), Bool.not(M.is_free(M.nget(Fs.nodes(w), i)))) == True{} : Bool}>>>

# the model's stat of node i, as tar c's answer
def sti(+w: Fs.World, +i: Nat) -> Tar.Ans:
  Tar.st_ans(M.st_node(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i)))

# a member pending, its model frames etc. hidden: path is its p; CM at
# fdc (the descriptors before the member's own open, if any)
def PB(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String) -> Type:
  Sigma<&1, &1, List<&2, C4.Mf>, mfs => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, M.Hl>, hl => Sigma<&1, &1, Nat, B => Sigma<&1, &1, Nat, g =>
  Sigma<&1, &1, PK(w, roots0, U, B40, B64, sc, bx, fdc, mfs, xs, hl, B, path, i, g), _ =>
  C7.CM(w, U, B64, sc, fdc, mfs, xs, hl, B)>>>>>>

# the size a member's header gets (a regular file's, else 0)
def pm_sz(+pm: Tar.Pm) -> U64.U64:
  match pm:
    case Tar.Pm{st, path, link, kind, fd}:
      match st:
        case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero())

def pm_path(+pm: Tar.Pm) -> String:
  match pm:
    case Tar.Pm{st, path, link, kind, fd}:
      path

def pm_lk(+pm: Tar.Pm) -> String:
  match pm:
    case Tar.Pm{st, path, link, kind, fd}:
      link

def pm_fd(+pm: Tar.Pm) -> U32:
  match pm:
    case Tar.Pm{st, path, link, kind, fd}:
      fd

# the member's header strings and size are its model entry's
def em_ok(+pm: Tar.Pm, x: Fs.Xe, +w: Fs.World) -> Type:
  match x:
    case Fs.Xe{e, +u, +g}:
      match e:
        case Fs.Ent{+p, +k}:
          Sigma<&1, &1, {pm_path(pm) == Wo.e_path(p, k) : String}, _ =>
          Sigma<&1, &1, {pm_lk(pm) == Wo.e_link(k) : String}, _ =>
          Sigma<&1, &1, {pm_sz(pm) == Wo.e_size(k) : U64.U64}, _ =>
          Sigma<&1, &1, {u == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}, _ =>
          {g == M.acct_name(Fs.groups(w), Tar.pm_gid(pm)) : String}>>>>

# a member waiting for its owner's names: the model's walk already past
# its entry x (and its frame, a directory's: on top of mfs, the machine's
# pushed), the machine's table already the one after it (hl), the bound
# and the entries not yet (xs); its descriptor as OP. The machine's part
# is CM's without sc.open (replaced at the emission by the member's): the
# frames at fds, the rest at fds1, the descriptors before the member's own
# open (one at most: flen fds <= 1 + flen fds1), so CMT's count holds once
# x is added.
def EM(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +pm: Tar.Pm) -> Type:
  match sc:
    case Tar.Sc{+roots, frames, open, links, users, groups, warned, odev, oino, +tot}:
      Sigma<&1, &1, List<&2, C4.Mf>, mfs => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, M.Hl>, hl => Sigma<&1, &1, Nat, B => Sigma<&1, &1, Fs.Xe, x => Sigma<&1, &1, List<&2, M.Fd>, fds1 =>
      Sigma<&1, &1, C7.CW(w, roots0, B40, roots, mfs, M.Va{x <> xs, hl}), _ =>
      Sigma<&1, &1, {Nat.is_lt(B, 1n+M.flen(fds)) == True{} : Bool}, _ =>
      Sigma<&1, &1, C7.FR(frames, mfs, w, fds, B, U), _ =>
      Sigma<&1, &1, C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds1), _ =>
      Sigma<&1, &1, {Nat.is_lt(M.flen(fds), 2n+M.flen(fds1)) == True{} : Bool}, _ =>
      Sigma<&1, &1, C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots)), _ =>
      Sigma<&1, &1, bok(Tar.bx_cfg(bx)), _ =>
      Sigma<&1, &1, em_ok(pm, x, w), _ =>
      Sigma<&1, &1, DRZ(w, fds, pm_fd(pm), pm_sz(pm)), _ =>
      C7.OP(pm_fd(pm), B, fds, U)>>>>>>>>>>>>>>>

# a gzip batch's continuation: the trailer only once the scan is done
def kz(k: Tar.Ka, +d: Bool) -> Bool:
  match k:
    case Tar.KaTrailer{}:
      d
    case Tar.KaNext{src, dw}:
      imp(zd(src), d)

# per scan request: the member pending (hit: a kid through the top frame's
# word or a root from AT_FDCWD, looked up to node i; miss: a root not
# found, already skipped by the walk; empty: the root "")
def JK(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>) -> Type:
  match k:
    case Tar.KGo{}:
      SPT(w, roots0, U, B40, B64, sc, bx, fds)
    case Tar.KErr{line}:
      SPT(w, roots0, U, B40, B64, sc, bx, fds)
    case Tar.KStat{+d, +name, +path}:
      Either<&1, &1,
        Sigma<&1, &1, List<&2, C4.Mf>, mfs => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, List<&2, M.Hl>, hl => Sigma<&1, &1, Nat, B =>
        Sigma<&1, &1, String, p => Sigma<&1, &1, Nat, i => Sigma<&1, &1, Nat, g =>
        Sigma<&1, &1, PK(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g), _ =>
        Sigma<&1, &1, C7.CM(w, U, B64, sc, fds, mfs, xs, hl, B), _ =>
        Sigma<&1, &1, Nat, dd => Sigma<&1, &1, String, cc =>
        Sigma<&1, &1, {M.at(M.Ps{w, fds}, Tar.m_dir(d), name, False{}) == M.VHit{dd, cc, i} : M.Rv}, _ =>
        Sigma<&1, &1, {String.is_empty(name) == False{} : Bool}, _ =>
        Sigma<&1, &1, {path == p : String}, _ =>
        {a == sti(w, i) : Tar.Ans}>>>>>>>>>>>>>>,
        Either<&1, &1,
          Sigma<&1, &1, SPN(w, roots0, U, B40, B64, sc, bx, fds), _ =>
          Sigma<&1, &1, {d == 4294967295 : U32}, _ =>
          {astat_bad(a) == True{} : Bool}>>,
          Sigma<&1, &1, SPN(w, roots0, U, B40, B64, sc, bx, fds), _ =>
          Sigma<&1, &1, {d == 4294967295 : U32}, _ =>
          Sigma<&1, &1, {name == "" : String}, _ =>
          {a == sti(w, Fs.cwd(w)) : Tar.Ans}>>>>>
    case Tar.KOpenF{+path}:
      Sigma<&1, &1, List<&2, M.Fd>, fds1 => Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, U32>, data =>
      Sigma<&1, &1, {fds == M.fadd(fds1, M.FdOpen{i, False{}, 0n}) : List<&2, M.Fd>}, _ =>
      Sigma<&1, &1, {Nat.is_lt(1n+M.flen(fds1), U) == True{} : Bool}, _ =>
      Sigma<&1, &1, {a == Tar.AKv{0, U32.from_nat(M.flen(fds1))} : Tar.Ans}, _ =>
      Sigma<&1, &1, {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, _ =>
      PB(w, roots0, U, B40, B64, sc, bx, fds1, i, path)>>>>>>>>
    case Tar.KFstat{+fd, +path}:
      Sigma<&1, &1, List<&2, M.Fd>, fds1 => Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, U32>, data =>
      Sigma<&1, &1, {fds == M.fadd(fds1, M.FdOpen{i, False{}, 0n}) : List<&2, M.Fd>}, _ =>
      Sigma<&1, &1, {Nat.is_lt(1n+M.flen(fds1), U) == True{} : Bool}, _ =>
      Sigma<&1, &1, {fd == U32.from_nat(M.flen(fds1)) : U32}, _ =>
      Sigma<&1, &1, {a == sti(w, i) : Tar.Ans}, _ =>
      Sigma<&1, &1, {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, _ =>
      PB(w, roots0, U, B40, B64, sc, bx, fds1, i, path)>>>>>>>>>
    case Tar.KOpenD{+st, +path}:
      Either<&1, &1,
        Sigma<&1, &1, List<&2, M.Fd>, fds1 => Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks =>
        Sigma<&1, &1, {fds == M.fadd(fds1, M.FdOpen{i, False{}, 0n}) : List<&2, M.Fd>}, _ =>
        Sigma<&1, &1, {Nat.is_lt(1n+M.flen(fds1), U) == True{} : Bool}, _ =>
        Sigma<&1, &1, {a == Tar.AKv{0, U32.from_nat(M.flen(fds1))} : Tar.Ans}, _ =>
        Sigma<&1, &1, {M.nget(Fs.nodes(w), i) == Fs.NDir{m, ks} : Fs.Node}, _ =>
        Sigma<&1, &1, {st == Tar.stt_of(Tar.st_words(M.St{2, m, 0n, i, M.nlink(Fs.nodes(w), i), 0, 0})) : Tar.Stt}, _ =>
        PB(w, roots0, U, B40, B64, sc, bx, fds1, i, path)>>>>>>>>>,
        Sigma<&1, &1, SPN(w, roots0, U, B40, B64, sc, bx, fds), _ => {akb(a) == True{} : Bool}>>
    case Tar.KReadD{+st, +fd, +path}:
      Sigma<&1, &1, List<&2, M.Fd>, fds1 => Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks =>
      Sigma<&1, &1, {fds == M.fadd(fds1, M.FdOpen{i, False{}, 0n}) : List<&2, M.Fd>}, _ =>
      Sigma<&1, &1, {Nat.is_lt(1n+M.flen(fds1), U) == True{} : Bool}, _ =>
      Sigma<&1, &1, {fd == U32.from_nat(M.flen(fds1)) : U32}, _ =>
      Sigma<&1, &1, {a == Tar.ANames{0, Tar.strs(M.knames(ks))} : Tar.Ans}, _ =>
      Sigma<&1, &1, {M.nget(Fs.nodes(w), i) == Fs.NDir{m, ks} : Fs.Node}, _ =>
      Sigma<&1, &1, {st == Tar.stt_of(Tar.st_words(M.St{2, m, 0n, i, M.nlink(Fs.nodes(w), i), 0, 0})) : Tar.Stt}, _ =>
      PB(w, roots0, U, B40, B64, sc, bx, fds1, i, path)>>>>>>>>>>
    case Tar.KLink{+st, +path}:
      Sigma<&1, &1, Nat, i => Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, String, tg =>
      Sigma<&1, &1, {M.nget(Fs.nodes(w), i) == Fs.NSym{m, tg} : Fs.Node}, _ =>
      Sigma<&1, &1, {st == Tar.stt_of(Tar.st_words(M.St{3, m, String.length(tg), i, M.nlink(Fs.nodes(w), i), 0, 0})) : Tar.Stt}, _ =>
      Sigma<&1, &1, {a == Tar.AStr{0, tg} : Tar.Ans}, _ =>
      PB(w, roots0, U, B40, B64, sc, bx, fds, i, path)>>>>>>
    case Tar.KUser{+pm}:
      Sigma<&1, &1, EM(w, roots0, U, B40, B64, sc, bx, fds, pm), _ =>
      {a == Tar.AStr{0, M.acct_name(Fs.users(w), Tar.pm_uid(pm))} : Tar.Ans}>
    case Tar.KGroup{+pm, +un}:
      Sigma<&1, &1, EM(w, roots0, U, B40, B64, sc, bx, fds, pm), _ =>
      Sigma<&1, &1, {un == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}, _ =>
      {a == Tar.AStr{0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm))} : Tar.Ans}>>
    case _:
      Empty

def JS(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, st: Tar.St, a: Tar.Ans, +fds: List<&2, M.Fd>) -> Type:
  match st:
    case Tar.SCrHead{sc, bx}:
      SPT(w, roots0, U, B40, B64, sc, bx, fds)
    case Tar.SScan{k, sc, fuel, ob, bx}:
      JK(w, roots0, U, B40, B64, k, a, sc, bx, fds)
    case Tar.SCRead{fuel, more, src, cap, pos, n, path, +sc, bx}:
      Sigma<&1, &1, DI(w, fds, src), _ => Sigma<&1, &1, SPT(w, roots0, U, B40, B64, sc, bx, fds), _ => {imp(zd(src), Tar.sc_done(sc)) == True{} : Bool}>>
    case Tar.SCRd{fuel, more, src, arr, cap, pos, +sc, bx}:
      Sigma<&1, &1, DI(w, fds, src), _ => Sigma<&1, &1, SPT(w, roots0, U, B40, B64, sc, bx, fds), _ => {imp(zd(src), Tar.sc_done(sc)) == True{} : Bool}>>
    case Tar.SCPlain{src, done, +sc, bx}:
      Sigma<&1, &1, DI(w, fds, src), _ => Sigma<&1, &1, SPT(w, roots0, U, B40, B64, sc, bx, fds), _ => Sigma<&1, &1, {imp(zd(src), Tar.sc_done(sc)) == True{} : Bool}, _ => {imp(done, Tar.sc_done(sc)) == True{} : Bool}>>>
    case Tar.SCParts{parts, kk, +sc, bx}:
      Sigma<&1, &1, DIK(w, fds, kk), _ => Sigma<&1, &1, SPT(w, roots0, U, B40, B64, sc, bx, fds), _ => {kz(kk, Tar.sc_done(sc)) == True{} : Bool}>>
    case Tar.SCTrail{bx}:
      {Bool.not(Tar.bx_is_bad(bx)) == Wo.create_ok(w, roots0) : Bool}
    case _:
      Empty

def J(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, st: Tar.St, a: Tar.Ans, mw: Tar.Mw) -> Type:
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      Sigma<&1, &1, List<&2, M.Fd>, fds =>
      Sigma<&1, &1, {ps == M.Ps{w, fds} : M.Ps}, _ =>
      Sigma<&1, &1, {Bool.and(is_oqm(os), ak(st, a)) == True{} : Bool}, _ =>
      JS(w, roots0, U, B40, B64, st, a, fds)>>>

# a state with the model's answer: stopped (then it ended well exactly
# when create_ok holds), or running with J. Q(Mt{st, r}) = GR(st, r) is
# the run's invariant; G(g, mw) = GR of the move answered.
def GR(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, st: Tar.St, r: Tar.Mr) -> Type:
  match r:
    case Tar.Mr{a, mw, s}:
      match s:
        case True{}:
          {Tar.ended(True{}, st) == Wo.create_ok(w, roots0) : Bool}
        case False{}:
          J(w, roots0, U, B40, B64, st, a, mw)

def Q(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, t: Tar.Mt) -> Type:
  match t:
    case Tar.Mt{st, r}:
      GR(w, roots0, U, B40, B64, st, r)

# Q with the state as a value (the run's doubling needs it: a state is
# linear, so G hands on the state reached)
def MQ(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, t: Tar.Mt) -> Type:
  Sigma<&1, &1, Tar.Mt, y => Sigma<&1, &1, {t == y : Tar.Mt}, _ => Q(w, roots0, U, B40, B64, y)>>

def G(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, g: Tar.Go, mw: Tar.Mw) -> Type:
  MQ(w, roots0, U, B40, B64, Tar.m_turn(g, mw))

# Leaves
# ------

# a death (QDie, SDie) stops, not ended: create_ok is False
def DIE(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +line: String, mw: Tar.Mw, +hd: {Wo.create_ok(w, roots0) == False{} : Bool}) -> G(w, roots0, U, B40, B64, Tar.die(line), mw):
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      match os:
        case Tar.OqM{}:
          (Tar.m_turn(Tar.die(line), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), ({==}, Equal.sym(Bool, Wo.create_ok(w, roots0), False{}, hd)))
        case Tar.OqL{as}:
          (Tar.m_turn(Tar.die(line), Tar.Mw{Tar.OqL{as}, ps, inp, out, th, tr, ms, log}), ({==}, Equal.sym(Bool, Wo.create_ok(w, roots0), False{}, hd)))
        case Tar.OqY{n}:
          (Tar.m_turn(Tar.die(line), Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}), ({==}, Equal.sym(Bool, Wo.create_ok(w, roots0), False{}, hd)))

# a death the invariant rules out (an answer of a kind not asked for)
def DIEF(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +line: String, mw: Tar.Mw, +hf: {False{} == True{} : Bool}) -> G(w, roots0, U, B40, B64, Tar.die(line), mw):
  Arr.C1.Bool.clash.ft(G(w, roots0, U, B40, B64, Tar.die(line), mw), hf)

# the end (QDone, SEnd) stops and ended: create_ok owed
def FINQ(+w: Fs.World, +roots0: List<&2, String>, +h: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {True{} == Wo.create_ok(w, roots0) : Bool}:
  Equal.sym(Bool, Wo.create_ok(w, roots0), True{}, h)

def FIN(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, mw: Tar.Mw, +h: {Wo.create_ok(w, roots0) == True{} : Bool}) -> G(w, roots0, U, B40, B64, Tar.finish(), mw):
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      match os:
        case Tar.OqM{}:
          (Tar.m_turn(Tar.finish(), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), ({==}, FINQ(w, roots0, h)))
        case Tar.OqL{as}:
          (Tar.m_turn(Tar.finish(), Tar.Mw{Tar.OqL{as}, ps, inp, out, th, tr, ms, log}), ({==}, FINQ(w, roots0, h)))
        case Tar.OqY{n}:
          (Tar.m_turn(Tar.finish(), Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}), ({==}, FINQ(w, roots0, h)))

# Scan moves
# ----------

# the last member's descriptor closed (sc_next with sc.open set): the
# frames keep theirs (FR_CLOSE: it is at or above their bound)
def SC_CLOSE(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hc: {U32.is_eq(open, Tar.no_fd()) == False{} : Bool}, h: SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds))
    -> G(w, roots0, U, B40, B64, Tar.sc_next_go(False{}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, chk):
                  match ci:
                    case (cw, ci2):
                      match ci2:
                        case (+B, ci3):
                          match ci3:
                            case (cm, bh):
                              match cm:
                                case (hB, c1):
                                  match c1:
                                    case (fr, c2):
                                      match c2:
                                        case (op, c3):
                                          match op:
                                            case Inl{e}:
                                              +hcx = Equal.trans(Bool, True{}, U32.is_eq(open, Tar.no_fd()), False{}, Equal.cong(U32, Bool, z => U32.is_eq(z, Tar.no_fd()), Tar.no_fd(), open, Equal.sym(U32, open, Tar.no_fd(), e)), hc)
                                              Arr.C1.Bool.clash.ft(G(w, roots0, U, B40, B64, Tar.sc_next_go(False{}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), Equal.sym(Bool, True{}, False{}, hcx))
                                            case Inr{oq}:
                                              match oq:
                                                case (+o, oq2):
                                                  match oq2:
                                                    case (eo, +hb):
                                                      +hU = F1.andr(Bool.and(Nat.is_lt(B, 1n+o), Nat.is_lt(o, M.flen(fds))), Nat.is_lt(1n+o, U), hb)
                                                      +hBo = F1.andl(Nat.is_lt(B, 1n+o), Nat.is_lt(o, M.flen(fds)), F1.andl(Bool.and(Nat.is_lt(B, 1n+o), Nat.is_lt(o, M.flen(fds))), Nat.is_lt(1n+o, U), hb))
                                                      +ek = Equal.trans(Nat, U32.to_nat(open), U32.to_nat(U32.from_nat(o)), o, Equal.cong(U32, Nat, z => U32.to_nat(z), open, U32.from_nat(o), eo), C5.TN(o, U, eU, hU))
                                                      +k = U32.to_nat(open)
                                                      +hBk = Nt.le.rwr(k, o, B, ek, hBo)
                                                      +hB2 = Nt.le.rwb(B, M.flen(fds), M.flen(M.fset(fds, k, M.FdNone{})), Equal.sym(Nat, M.flen(M.fset(fds, k, M.FdNone{})), M.flen(fds), F3.FLS(fds, k, M.FdNone{})), hB)
                                                      (Tar.m_turn(Tar.sc_next_go(False{}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), ({==}, (M.fset(fds, k, M.FdNone{}), ({==}, ({==}, (mfs, (xs, (hl, ((cw, (B, ((hB2, (C7.FR_CLOSE(frames, mfs, w, fds, k, B, U, hBk, fr), (Inl{{==}}, C7.CMT_FS(w, U, B64, links, users, groups, tot, odev, xs, hl, fds, k, M.FdNone{}, c3)))), bh))), chk)))))))))
