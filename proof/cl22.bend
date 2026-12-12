# bridge-cli 13: the tail's fill point (the hook for bridge-entries' PZSX).
# A create def's shadow f'(args) follows core f's case tree and returns
# where the step's fill met the scan's end: TAt{fuel, ob, sc, bx} for the
# leaf cf_next(CfScan{fuel, ob}, sc, bx, True) (cl21's TLK, the tail
# pair: the end's zero blocks next), TNo at every other leaf (a request,
# a die, or a def that cannot reach the tail: sc_next, sc_err, sk_openf,
# sk_opend, cr_finish, cr_trailer, ...). cl21's L.f types carry f' of the
# stdout side's args, and its TL holds f' == TAt{..} at the tail. Unlike
# the move (a Go), TAt keeps the batch's pos: the end's zero fill only
# advances pos, so the stdout move does not determine it. Hand-written;
# each def mirrors core's (same matches, same order).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/u64.bend as U64

type Tp is Type:
  TNo{}
  TAt{fuel: Nat, ob: Words.Sink, sc: Tar.Sc, bx: Tar.Bx}

def cf_next(cf: Tar.Cf, +sc: Tar.Sc, +bx: Tar.Bx, done: Bool) -> Tp:
  match cf, done:
    case Tar.CfNeed{fuel, more, src, fd, at, a, start, +n, cap, pos, path}, d:
      TNo{}
    case Tar.CfScan{fuel, ob}, False{}:
      TNo{}
    case Tar.CfScan{fuel, ob}, True{}:
      TAt{fuel, ob, sc, bx}
    case Tar.CfFull{src, ob, fin}, d:
      TNo{}

def cr_resume(src: Tar.Cs, ob: Words.Sink, +sc: Tar.Sc, +bx: Tar.Bx) -> Tp:
  cf_next(Tar.cf_go(16384n, True{}, src, ob, Tar.bx_limit(bx)), sc, bx, Tar.sc_done(sc))

def cr_emit(+h: String, +fd: U32, +size: U64.U64, +path: String, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  cf_next(Tar.cf_go(16384n, True{}, Tar.CsHead{h, Hd.slen(h), fd, size, path}, ob, Tar.bx_limit(bx)), sc, bx, Tar.sc_done(sc))

def cr_read(ok: Bool, fuel: Nat, more: Bool, src: Tar.Cs, a: Array<U32>, +cap: U32, +pos: U32, +path: String, +sc: Tar.Sc, +bx: Tar.Bx) -> Tp:
  match ok:
    case True{}:
      cf_next(Tar.cf_go(fuel, more, src, Words.Sink{a, cap, pos}, Tar.bx_limit(bx)), sc, bx, Tar.sc_done(sc))
    case False{}:
      TNo{}

def sc_cont(+sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  cf_next(Tar.CfScan{fuel, ob}, sc, bx, Tar.sc_done(sc))

def cr_plain_next(done: Bool, src: Tar.Cs, +sc: Tar.Sc, +bx: Tar.Bx) -> Tp:
  match done:
    case True{}:
      TNo{}
    case False{}:
      +c = Tar.bx_cfg(bx)
      cr_resume(src, Tar.batch_new(Tar.cfg_depth(c), Tar.cfg_cap(c)), sc, bx)

def cr_seed(r: Array<U32> & Array<U32>, src: Tar.Cs, +sc: Tar.Sc, +bx: Tar.Bx) -> Tp:
  (dw, dst) = r
  cr_resume(src, Words.Sink{dst, Tar.cfg_cap(Tar.bx_cfg(bx)), 32768}, sc, Tar.bx_set_dict(bx, 32768))

def cr_parts_next(parts: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx) -> Tp:
  match parts, k:
    case Con{Words.Sink{a, cap, pos}, t}, kk:
      TNo{}
    case Nil{}, Tar.KaTrailer{}:
      TNo{}
    case Nil{}, Tar.KaNext{src, dw}:
      cr_seed(Tar.gc_pair(Tar.carry_copy(dw, 0, Array.new(U32, U32.to_nat(Tar.cfg_depth(Tar.bx_cfg(bx))), 0))), src, sc, bx)

def pm_out(v: Bool, +h: String, +fd: U32, +size: U64.U64, +path: String, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match v:
    case True{}:
      TNo{}
    case False{}:
      cr_emit(h, fd, size, path, sc, fuel, ob, bx)

def pm_check(chk: Bool, ok: Bool, rm: Bool, +h: String, +ff: U32, +sz: U64.U64, +ph: String, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match chk, ok, rm:
    case True{}, False{}, r:
      TNo{}
    case True{}, True{}, False{}:
      TNo{}
    case c, o, r:
      pm_out(Tar.cfg_verbose(Tar.bx_cfg(bx)), h, ff, sz, ph, sc, fuel, ob, bx)

def pm_emit(pm: Tar.Pm, +un: String, +gn: String, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match pm:
    case Tar.Pm{st, path, link, kind, fd}:
      match st:
        case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          +k = kind
          +sz = Bool.pick(U64.U64, U32.is_eq(k, 48), size, U64.zero())
          +ph = path
          +lk = link
          +ff = fd
          +t2 = Tar.tot_next(Tar.sc_tot(sc), sz, Tar.mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(un), Hd.slen(gn), sz))
          pm_check(Tar.cfg_chk(Tar.bx_cfg(bx)), Tar.str4_ok(ph, lk, un, gn), Tar.room(t2), Hd.head(Hd.Mh{ph, k, mode, uid, gid, sz, mtime, ns, un, gn, lk, maj, min}), ff, sz, ph, Tar.sc_set_open(Tar.sc_set_tot(sc, t2), ff), fuel, ob, bx)

def pm_ids(fu: Tar.Fnd, fg: Tar.Fnd, +pm: Tar.Pm, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match fu, fg:
    case Tar.Fnd{False{}, a}, g:
      TNo{}
    case Tar.Fnd{True{}, un}, Tar.Fnd{False{}, b}:
      TNo{}
    case Tar.Fnd{True{}, un}, Tar.Fnd{True{}, gn}:
      pm_emit(pm, un, gn, sc, fuel, ob, bx)

def pm_go(+pm: Tar.Pm, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  pm_ids(Tar.nm_find(Tar.sc_users(sc), Tar.pm_uid(pm)), Tar.nm_find(Tar.sc_groups(sc), Tar.pm_gid(pm)), pm, sc, fuel, ob, bx)

def pm_hl(f: Tar.Fnd, many: Bool, +st: Tar.Stt, +path: String, +link: String, +kind: U32, +fd: U32, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match f, many:
    case Tar.Fnd{True{}, p}, m:
      match st:
        case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          pm_go(Tar.Pm{Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, p, 49, fd}, Tar.sc_use_link(sc, dev, ino), fuel, ob, bx)
    case Tar.Fnd{False{}, p}, True{}:
      match st:
        case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
          pm_go(Tar.Pm{Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, link, kind, fd}, Tar.sc_add_link(sc, dev, ino, path, (nlink - 1 : U32)), fuel, ob, bx)
    case Tar.Fnd{False{}, p}, False{}:
      pm_go(Tar.Pm{st, path, link, kind, fd}, sc, fuel, ob, bx)

def pm_link(+st: Tar.Stt, +path: String, +link: String, +kind: U32, +fd: U32, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match st:
    case Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}:
      +many = Bool.not(U32.is_eq(kind, 53)) && U32.is_lt(1, nlink)
      pm_hl(Bool.pick(Tar.Fnd, many, Tar.hl_look(Tar.sc_links(sc), dev, ino, Tar.hl_head_is(Tar.sc_links(sc), dev, ino)), Tar.Fnd{False{}, ""}), many, st, path, link, kind, fd, sc, fuel, ob, bx)

def sk_link(ok: Bool, +st: Tar.Stt, +path: String, +s: String, +e: U32, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match ok:
    case True{}:
      pm_link(st, path, s, 50, Tar.no_fd(), sc, fuel, ob, bx)
    case False{}:
      TNo{}

def sk_fstat(ok: Bool, self: Bool, +fd: U32, +path: String, +v: U32, +st: Tar.Stt, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match ok, self:
    case False{}, s:
      TNo{}
    case True{}, True{}:
      TNo{}
    case True{}, False{}:
      pm_link(st, path, "", 48, fd, sc, fuel, ob, bx)

def sk_type_go(r: Bool, dr: Bool, sy: Bool, so: Bool, +t: U32, +st: Tar.Stt, +d: U32, +name: String, +path: String, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match r, dr, sy, so:
    case True{}, b, c, e:
      TNo{}
    case False{}, True{}, c, e:
      TNo{}
    case False{}, False{}, True{}, e:
      TNo{}
    case False{}, False{}, False{}, True{}:
      TNo{}
    case False{}, False{}, False{}, False{}:
      pm_link(st, path, "", Tar.pm_kind(t), Tar.no_fd(), sc, fuel, ob, bx)

def sk_type(+t: U32, +st: Tar.Stt, +d: U32, +name: String, +path: String, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  sk_type_go(U32.is_eq(t, 1), U32.is_eq(t, 2), U32.is_eq(t, 3), U32.is_eq(t, 7), t, st, d, name, path, sc, fuel, ob, bx)

def sk_stat(ok: Bool, +d: U32, +name: String, +path: String, +v: U32, ws: List<U32>, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match ok:
    case False{}:
      TNo{}
    case True{}:
      +st = Tar.stt_of(ws)
      sk_type(Tar.stt_t(st), st, d, name, path, sc, fuel, ob, bx)

def sk_step(k: Tar.Sk, ans: Tar.Ans, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> Tp:
  match k, ans:
    case Tar.KGo{}, a:
      sc_cont(sc, fuel, ob, bx)
    case Tar.KStat{d, name, path}, Tar.AStat{k2, v, ws}:
      sk_stat(U32.is_eq(k2, 0), d, name, path, v, ws, sc, fuel, ob, bx)
    case Tar.KOpenF{path}, Tar.AKv{k2, v}:
      TNo{}
    case Tar.KFstat{fd, path}, Tar.AStat{k2, v, ws}:
      +st = Tar.stt_of(ws)
      sk_fstat(U32.is_eq(k2, 0), Tar.sc_self(sc, st), fd, path, v, st, sc, fuel, ob, bx)
    case Tar.KOpenD{st, path}, Tar.AKv{k2, v}:
      TNo{}
    case Tar.KReadD{st, fd, path}, Tar.ANames{err, names}:
      +ph = path
      +dp = ph ++ "/"
      pm_link(st, dp, "", 53, Tar.no_fd(), Tar.sc_push(sc, Tar.Fr{fd, dp, Hs.sort(names)}), fuel, ob, bx)
    case Tar.KLink{st, path}, Tar.AStr{err, s}:
      +e = err
      sk_link(U32.is_eq(e, 0), st, path, s, e, sc, fuel, ob, bx)
    case Tar.KErr{line}, Tar.AStr{err, s}:
      TNo{}
    case Tar.KUser{pm}, Tar.AStr{err, s}:
      +p = pm
      pm_go(p, Tar.sc_add_user(sc, Tar.pm_uid(p), s), fuel, ob, bx)
    case Tar.KGroup{pm, un}, Tar.AStr{err, +s}:
      +p = pm
      pm_emit(p, un, s, Tar.sc_add_group(sc, Tar.pm_gid(p), s), fuel, ob, bx)
    case Tar.KEmit{h, fd, size, path}, Tar.AGo{}:
      cr_emit(h, fd, size, path, sc, fuel, ob, bx)
    case k2, a:
      TNo{}

def cr_body(gz: Bool, +sc: Tar.Sc, +cfg: Tar.Cfg) -> Tp:
  match gz:
    case True{}:
      TNo{}
    case False{}:
      cr_resume(Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(cfg), Tar.cfg_cap(cfg)), sc, Tar.Bx{0, 0, 0, U64.zero(), False{}, cfg})

def cr_begin(stdout: Bool, rs: List<&2, String>, +cfg: Tar.Cfg) -> Tp:
  match stdout:
    case True{}:
      cr_body(Tar.cfg_gz(cfg), Tar.sc_new(rs, U64.zero(), U64.zero()), cfg)
    case False{}:
      TNo{}

# the step's shadow (create states; TNo elsewhere)
def step(st: Tar.St, ans: Tar.Ans) -> Tp:
  match st, ans:
    case Tar.SCrHead{sc, bx}, Tar.AArr{a}:
      +b = bx
      cr_resume(Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(Tar.bx_cfg(b)), Tar.cfg_cap(Tar.bx_cfg(b))), sc, b)
    case Tar.SScan{k, sc, fuel, ob, bx}, a:
      sk_step(k, a, sc, fuel, ob, bx)
    case Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, Tar.ARead{a, err, got}:
      cr_read(U32.is_eq(err, 0) && U32.is_eq(got, n), fuel, more, src, a, cap, pos, path, sc, bx)
    case Tar.SCRd{fuel, more, src, a, cap, pos, sc, bx}, Tar.AGo{}:
      +b = bx
      +c = sc
      cf_next(Tar.cf_go(fuel, more, src, Words.Sink{a, cap, pos}, Tar.bx_limit(b)), c, b, Tar.sc_done(c))
    case Tar.SCPlain{src, done, sc, bx}, Tar.AArr{a}:
      cr_plain_next(done, src, sc, bx)
    case Tar.SCParts{parts, k, sc, bx}, Tar.AArr{a}:
      cr_parts_next(parts, k, sc, bx)
    case s, a:
      TNo{}

# a machine state's shadow (stopped: TNo) and its Mw
def shm(t: Tar.Mt) -> Tp:
  match t:
    case Tar.Mt{st, Tar.Mr{a, mw, s}}:
      match s:
        case False{}:
          step(st, a)
        case True{}:
          TNo{}

def mwm(t: Tar.Mt) -> Tar.Mw:
  match t:
    case Tar.Mt{st, Tar.Mr{a, mw, s}}:
      mw
