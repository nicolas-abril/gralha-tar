# tar_unprivileged on the real machine, part 1: the fs layer (core.bend's
# Fx moves). Every lemma: for any x, xs_root(x) or the move is fine
# (fok: its request is unprivileged -- no device mknod, no chown in
# QFMeta/QLMetaAt -- and its Xs is still non-root). With x's root False,
# every metadata request carries own = b2u(False) = 0 and a mknod is a
# FIFO's (x_nod_u) or not asked (x_nod_skip).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fsm.bend as M

def oi(r: Bool, b: Bool) -> Bool:
  match r:
    case True{}:
      True{}
    case False{}:
      b

# an unprivileged request (Wo.unpriv's q_priv on fs_rq's translation)
def qok(q: Tar.Req) -> Bool:
  match q:
    case Tar.QMknodAt{d, n, t, mo, a, b}:
      Bool.not(M.nk_dev(Tar.m_nk(t)))
    case Tar.QFMeta{fd, own, u, g, mo, t, ns}:
      Bool.not(Tar.u_nz(own))
    case Tar.QLMetaAt{d, n, own, u, g, sm, mo, t, ns}:
      Bool.not(Tar.u_nz(own))
    case _:
      True{}

def xok(x: Tar.Xs) -> Bool:
  Bool.not(Tar.xs_root(x))

def fok(r: Tar.Fx) -> Bool:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      Bool.and(qok(q), xok(x))
    case Tar.FxSkip{x}:
      xok(x)
    case Tar.FxData{x, fd, m}:
      xok(x)

def XFAIL(+mc: Tar.Mc, x: Tar.Xs, +what: String, +e: U32) -> {oi(Tar.xs_root(x), fok(Tar.x_fail(mc, x, what, e))) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match root:
        case True{}:
          {==}
        case False{}:
          {==}

# the last component's metadata: own is b2u(root) = 0
def XLMM(m: Hd.Mh, +mc: Tar.Mc, x: Tar.Xs, +sm: U32) -> {oi(Tar.xs_root(x), fok(Tar.x_lmeta_m(m, mc, x, sm))) == True{} : Bool}:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XLM(+mc: Tar.Mc, +x: Tar.Xs, +sm: U32) -> {oi(Tar.xs_root(x), fok(Tar.x_lmeta(mc, x, sm))) == True{} : Bool}:
  XLMM(Tar.mc_m(mc), mc, x, sm)

def XNSKIP(+mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_nod_skip(mc, x))) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match root:
        case True{}:
          {==}
        case False{}:
          {==}

# as non-root a FIFO's mknod (kind 4: not a device) or the skip
def XNU(fifo: Bool, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_nod_u(fifo, mode, maj, min, mc, x))) == True{} : Bool}:
  match fifo:
    case True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      XNSKIP(mc, x)

def XNOD(m: Hd.Mh, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_nod(m, mc, x))) == True{} : Bool}:
  match m:
    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              XNU(U32.is_eq(kind, 54), mode, maj, min, mc, Tar.Xs{on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk})

def XLG(todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_link_go(todo, tfds, tlast, mc, x))) == True{} : Bool}:
  match todo:
    case Nil{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case Con{h, t}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XLS(bad: Bool, +tc: List<&2, String>, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_link_start(bad, tc, mc, x))) == True{} : Bool}:
  match bad:
    case True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      XLG(Tar.ini(tc), [], Tar.lst(tc), mc, x)

def XSYM(nul: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_sym(nul, mc, x))) == True{} : Bool}:
  match nul:
    case True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XMAKE(dir: Bool, sym: Bool, hl: Bool, nod: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_make(dir, sym, hl, nod, mc, x))) == True{} : Bool}:
  match dir, sym, hl, nod:
    case True{}, s, h, n:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, True{}, h, n:
      XSYM(Tar.has_nul(Tar.mh_link(Tar.mc_m(mc))), mc, x)
    case False{}, False{}, True{}, n:
      XLS(Tar.has_dd(Tar.comps(Tar.mh_link(Tar.mc_m(mc)))) || Tar.lnil(Tar.comps(Tar.mh_link(Tar.mc_m(mc)))), Tar.comps(Tar.mh_link(Tar.mc_m(mc))), mc, x)
    case False{}, False{}, False{}, True{}:
      XNOD(Tar.mc_m(mc), mc, x)
    case False{}, False{}, False{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XCREATE(+mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_create(mc, x))) == True{} : Bool}:
  XMAKE(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 50), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 49), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 54) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52), mc, x)

# a hard link to its own name skipped, or the old name unlinked
def XSELF(same: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_self(same, mc, x))) == True{} : Bool}:
  match same:
    case True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XFINAL(fin: Bool, dir: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_final(fin, dir, mc, x))) == True{} : Bool}:
  match fin, dir:
    case True{}, d:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, False{}:
      XSELF(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 49) && M.seq(Tar.comps(Tar.mh_link(Tar.mc_m(mc))), Tar.mc_comps(mc)), mc, x)

# the next move of a member: close, open, or make
def XGO(mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_go(mc, x))) == True{} : Bool}:
  match mc:
    case Tar.Mc{+m, todo, +last, +comps, pops, +off, +fin, +raw, +dev, +ino}:
      match todo, pops:
        case td, 1n+p:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match stk:
                case Nil{}:
                  match root:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case Con{p2, t2}:
                  match root:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
        case Con{c, t}, 0n:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Nil{}, 0n:
          XFINAL(fin, U32.is_eq(Tar.mh_kind(m), 53), Tar.Mc{m, [], last, comps, 0n, off, fin, raw, dev, ino}, x)

def XOGC(none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_og_c(none, hit, n, c, mc, x))) == True{} : Bool}:
  match none, hit:
    case True{}, h:
      XGO(mc, x)
    case False{}, True{}:
      XGO(Tar.mc_own(False{}, c, mc), x)
    case False{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XOG(+mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_og(mc, x))) == True{} : Bool}:
  XOGC(String.eq(Tar.mh_gname(Tar.mc_m(mc)), ""), String.eq(Tar.mh_gname(Tar.mc_m(mc)), Tar.ic_name(Tar.xs_cg(x))), Tar.mh_gname(Tar.mc_m(mc)), Tar.xs_cg(x), mc, x)

def XOUC(none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_ou_c(none, hit, n, c, mc, x))) == True{} : Bool}:
  match none, hit:
    case True{}, h:
      XOG(mc, x)
    case False{}, True{}:
      XOG(Tar.mc_own(True{}, c, mc), x)
    case False{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XOU(+mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_ou(mc, x))) == True{} : Bool}:
  XOUC(String.eq(Tar.mh_uname(Tar.mc_m(mc)), ""), String.eq(Tar.mh_uname(Tar.mc_m(mc)), Tar.ic_name(Tar.xs_cu(x))), Tar.mh_uname(Tar.mc_m(mc)), Tar.xs_cu(x), mc, x)

def XUID(+k: U32, +v: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_uid_ans(k, v, mc, x))) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match root:
        case True{}:
          {==}
        case False{}:
          XOG(Tar.mc_own(True{}, Tar.ic_new(Tar.mh_uname(Tar.mc_m(mc)), U32.is_eq(k, 1), v), mc), Tar.xs_set_cu(Tar.Xs{on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk}, Tar.ic_new(Tar.mh_uname(Tar.mc_m(mc)), U32.is_eq(k, 1), v)))

def XGID(+k: U32, +v: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_gid_ans(k, v, mc, x))) == True{} : Bool}:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
      match root:
        case True{}:
          {==}
        case False{}:
          XGO(Tar.mc_own(False{}, Tar.ic_new(Tar.mh_gname(Tar.mc_m(mc)), U32.is_eq(k, 1), v), mc), Tar.xs_set_cg(Tar.Xs{on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk}, Tar.ic_new(Tar.mh_gname(Tar.mc_m(mc)), U32.is_eq(k, 1), v)))

def XUDEV(dev: Bool, +mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_udev(dev, mc, x))) == True{} : Bool}:
  match dev:
    case True{}:
      XNSKIP(mc, x)
    case False{}:
      XGO(mc, x)

# a member's start, whatever rt says (lookups ask nothing privileged)
def XOWN(rt: Bool, +mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_own(rt, mc, x))) == True{} : Bool}:
  match rt:
    case True{}:
      XOU(mc, x)
    case False{}:
      XUDEV(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 51) || U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 52), mc, x)

def XOPENP(ok: Bool, noent: Bool, again: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_open_p(ok, noent, again, v, mc, x))) == True{} : Bool}:
  match ok, noent, again:
    case True{}, n, a:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              XGO(Tar.mc_next(mc), Tar.xs_push(Tar.Xs{on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk}, Tar.mc_head(mc), v))
    case False{}, True{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, True{}, True{}:
      XFAIL(mc, x, "Cannot open " ++ Tar.mc_head(mc), v)
    case False{}, False{}, a:
      XFAIL(mc, x, "Cannot open " ++ Tar.mc_head(mc), v)

def XMADE(dir: Bool, sym: Bool, reg: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_made(dir, sym, reg, v, mc, x))) == True{} : Bool}:
  match dir, sym, reg:
    case True{}, s, r:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, True{}, r:
      XLM(mc, x, 0)
    case False{}, False{}, True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, False{}, False{}:
      XLM(mc, x, 1)

def XFANS(ok: Bool, +v: U32, +mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_final_ans(ok, v, mc, x))) == True{} : Bool}:
  match ok:
    case True{}:
      XMADE(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 50), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48), v, mc, x)
    case False{}:
      XFAIL(mc, x, "Cannot create", v)

# a directory's mkdirat answered
def XFEX(ok: Bool, ex: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_final_ex(ok, ex, v, mc, x))) == True{} : Bool}:
  match ok, ex:
    case True{}, e:
      XFANS(True{}, v, mc, x)
    case False{}, True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, False{}:
      XFANS(False{}, v, mc, x)

# a directory's name looked at
def XDIRST(made: Bool, dir: Bool, +st: Tar.Stt, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_dir_st(made, dir, st, mc, x))) == True{} : Bool}:
  match made, dir:
    case m, True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case True{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

# a deferred directory's name looked at, at the end
def XFINST(same: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_fin_st(same, mc, x))) == True{} : Bool}:
  match same:
    case True{}:
      XLM(mc, x, 1)
    case False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}

def XUNL(gone: Bool, rmdir: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_unlinked(gone, rmdir, mc, x))) == True{} : Bool}:
  match gone, rmdir:
    case True{}, r:
      XCREATE(mc, x)
    case False{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, True{}:
      XCREATE(mc, x)

def XTCLOSE(tfds: List<&2, U32>, ok: Bool, +err: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_tclose(tfds, ok, err, mc, x))) == True{} : Bool}:
  match tfds, ok:
    case Con{h, t}, o:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case Nil{}, True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case Nil{}, False{}:
      XFAIL(mc, x, "Cannot hard link", err)

def XLINKT(ok: Bool, +v: U32, +todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, +x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_linkt(ok, v, todo, tfds, tlast, mc, x))) == True{} : Bool}:
  match ok:
    case True{}:
      XLG(todo, v <> tfds, tlast, mc, x)
    case False{}:
      XTCLOSE(tfds, False{}, v, mc, x)

def XMKDP(ok: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_mkdir_p(ok, v, mc, x))) == True{} : Bool}:
  match ok:
    case True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      XFAIL(mc, x, "Cannot mkdir " ++ Tar.mc_head(mc), v)

def XMETA(ok: Bool, +e: U32, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_meta_ans(ok, e, mc, x))) == True{} : Bool}:
  match ok:
    case True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}:
      XFAIL(mc, x, "Cannot change metadata", e)

# an fs answer taken
def XANS(+mc: Tar.Mc, xo: Tar.Xo, ans: Tar.Ans, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_ans(mc, xo, x, ans))) == True{} : Bool}:
  match xo:
    case Tar.XoSay{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              XOWN(False{}, mc, Tar.Xs{on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk})
    case Tar.XoClose{}:
      XGO(mc, x)
    case Tar.XoSkip{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case Tar.XoTClose{tfds, ok, err}:
      XTCLOSE(tfds, ok, err, mc, x)
    case Tar.XoOpenP{again}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XOPENP(Tar.is_ok(k), U32.is_eq(k, 1), again, v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoMkdirP{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XMKDP(Tar.is_ok(k) || U32.is_eq(k, 2), v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoFinal{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XFEX(Tar.is_ok(k), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(k, 2), v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoUnlink{rmdir}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XUNL(Tar.is_ok(k) || U32.is_eq(k, 1), rmdir, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoMeta{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          XMETA(Tar.is_ok(e), e, mc, x)
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoErr{line}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoLinkT{todo, tfds, tlast}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XLINKT(Tar.is_ok(k), v, todo, tfds, tlast, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoLink{tfds}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XTCLOSE(tfds, Tar.is_ok(k), v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoUid{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XUID(k, v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoGid{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XGID(k, v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoDirSt{made}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStat{+k, +v, ws}:
          +st = Tar.stt_of(ws)
          XDIRST(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoDir2{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          XFANS(Tar.is_ok(k), v, mc, x)
        case Tar.AStat{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case Tar.XoFinSt{}:
      match ans:
        case Tar.AGo{}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArgs{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AEnv{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ANum{+e}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ASize{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AData{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AArr{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AKv{+k, +v}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStat{+k, +v, ws}:
          XFINST(Tar.is_ok(k) && Tar.mc_same(Tar.stt_of(ws), mc), mc, x)
        case Tar.ANames{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AStr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.ARead{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWr{a1, a2}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWho{a1, a2, a3}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case Tar.AWords{a1}:
          match x:
            case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
              match root:
                case True{}:
                  {==}
                case False{}:
                  {==}

# a member's start
def XPICK(empty: Bool, unsafe: Bool, v: Bool, +mc: Tar.Mc, x: Tar.Xs) -> {oi(Tar.xs_root(x), fok(Tar.x_pick(empty, unsafe, v, mc, x))) == True{} : Bool}:
  match empty, unsafe, v:
    case True{}, u, w:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, True{}, w:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, False{}, True{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              {==}
    case False{}, False{}, False{}:
      match x:
        case Tar.Xs{on, stk, defer, root, bad, slash, at, kv, cu, cg, uw, gw, gk}:
          match root:
            case True{}:
              {==}
            case False{}:
              XOWN(False{}, mc, Tar.Xs{on, stk, defer, False{}, bad, slash, at, kv, cu, cg, uw, gw, gk})
