# tar_entries, create half, KEB part 2 (bridge-emit 6): ke2's KCK / KEMIT on
# both sides of tar cz's lockstep (gzip run at bx, plain image at
# CG3.nb(bx)): KEB0.PO = Pair(O at the image's move (ke1 KFILL), CG3S.RB of
# the two moves (keb1 KFILLB)). The member's failed checks die on both sides
# (RN). HM4: a head is at most 266240 bytes (cr26 HMAXS, S4OK).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./cr7.bend as C7
import ./cr26.bend as C26
import ./ce21.bend as CE21
import ./cg3.bend as CG3
import ./ke1.bend as KE1
import ./ke2.bend as KE2
import ./ke5.bend as KE5
import ./ke11.bend as KE11
import ./keb0.bend as KEB0
import ./keb1.bend as KEB1

# a head is at most 266240 bytes (4096 + four strings of at most 65536)
def HM4(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +h4: {Tar.str4_ok(path, link, uname, gname) == True{} : Bool})
    -> {Nat.is_lt(U32.to_nat(Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}))), 266241n) == True{} : Bool}:
  +a = String.length(path)
  +b = String.length(link)
  +c = String.length(uname)
  +e = String.length(gname)
  +K = {65536n : Nat}
  +ha = C26.FL(65536n, path, KE5.F4P(path, link, uname, gname, h4))
  +hb = C26.FL(65536n, link, KE5.F4L(path, link, uname, gname, h4))
  +hc = C26.FL(65536n, uname, KE5.F4U(path, link, uname, gname, h4))
  +he = C26.FL(65536n, gname, KE5.F4G(path, link, uname, gname, h4))
  +s1 = Nt.add.le.r(4096n, a, K, ha)
  +A1 = Nat.add(4096n, K)
  +s2 = Nt.le.trans(Nat.add(Nat.add(4096n, a), b), Nat.add(A1, b), Nat.add(A1, K), Nt.add.le.l(Nat.add(4096n, a), A1, b, s1), Nt.add.le.r(A1, b, K, hb))
  +A2 = Nat.add(A1, K)
  +s3 = Nt.le.trans(Nat.add(Nat.add(Nat.add(4096n, a), b), c), Nat.add(A2, c), Nat.add(A2, K), Nt.add.le.l(Nat.add(Nat.add(4096n, a), b), A2, c, s2), Nt.add.le.r(A2, c, K, hc))
  +A3 = Nat.add(A2, K)
  +Q = Nat.add(Nat.add(Nat.add(Nat.add(4096n, a), b), c), e)
  +s4 = Nt.le.trans(Q, Nat.add(A3, e), Nat.add(A3, K), Nt.add.le.l(Nat.add(Nat.add(Nat.add(4096n, a), b), c), A3, e, s3), Nt.add.le.r(A3, e, K, he))
  +H = Hd.head(Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min})
  +U4 = (4096 + Hd.slen(path) + Hd.slen(link) + Hd.slen(uname) + Hd.slen(gname) : U32)
  +hmx = C26.HMAXS(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, h4)
  +h1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Hd.slen(H)), 1n+Q), Nat.is_lt(U32.to_nat(Hd.slen(H)), 1n+U32.to_nat(U4)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Hd.slen(H)), 1n+z), Q, U32.to_nat(U4), Equal.sym(Nat, U32.to_nat(U4), Q, C26.S4OK(path, link, uname, gname, h4))), hmx)
  Nt.le.lt(U32.to_nat(Hd.slen(H)), Nat.add(A3, K), 266241n, Nt.le.trans(U32.to_nat(Hd.slen(H)), Q, Nat.add(A3, K), h1, s4), {==})


# a head source's facts, taken apart for a continuation
def SOK(+H: String, +fd: U32, +sz: U64.U64, +ph: String, +d: List<&2, U32>, +L: U32, -R: Type,
    s: CE4.srcok(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d, L),
    k: @+hlen: {U32.to_nat(Hd.slen(H)) == Pk.lenn(BL.str_bytes(H)) : Nat} -> @+hbs: {BL.bytes(BL.str_bytes(H)) == BL.str_bytes(H) : List<&2, U32>} ->
       @+hlim: {Nat.is_lt(Nat.add(U32.to_nat(L), U32.to_nat(Hd.slen(H))), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool} -> @+hdl: {Pk.lenn(d) == U64.to_nat(sz) : Nat} -> R) -> R:
  match s:
    case (+hlen, s1):
      match s1:
        case (+hbs, s2):
          match s2:
            case (+hlim, +hdl):
              k(hlen, hbs, hlim, hdl)

# pm_check on both sides
def KCKP(ok: Bool, rm: Bool, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +T2: U64.U64,
    +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +xs: List<&2, Fs.Xe>, +x: Fs.Xe, +acc: List<&2, U32>, +pp: U32,
    +H: String, +fd: U32, +sz: U64.U64, +ph: String, +d: List<&2, U32>, +fuel: Nat,
    +pre: List<&2, Fs.Xe>, +hF: {CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, Con{x, xs}) : List<&2, Fs.Xe>},
    +hrd: {CE2.rdall(CE2.mapp(ms, Con{mm, Nil{}})) == List.reverse(&2, Fs.Xe, Con{x, xs}) : List<&2, Fs.Xe>},
    +htot: {T2 == C7.xtot(x, C7.rtot(xs)) : U64.U64}, +erf: {C7.rfit(xs) == True{} : Bool},
    +hxk: {C7.xok(x, C7.rtot(xs)) == Bool.and(ok, rm) : Bool},
    +hms0: {CE21.msok(ms) == True{} : Bool},
    hmk: @hk: {ok == True{} : Bool} -> {CE21.mokm(mm) == True{} : Bool},
    hlg: @hk: {ok == True{} : Bool} -> @hr: {rm == True{} : Bool} -> {Nat.is_lt(Pk.lenn(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}}))), 1n+U64.to_nat(T2)) == True{} : Bool},
    +ec: {Tar.bx_cfg(CG3.nb(bx)) == C : Tar.Cfg}, +eL: {Tar.bx_limit(CG3.nb(bx)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    hbc: @hk: {ok == True{} : Bool} -> {BL.bytes_ok(CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d) == CE2.mmb(mm) : List<&2, U32>},
    hs: @hk: {ok == True{} : Bool} -> CE4.srcok(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d, L),
    dds: Either<&1, &1, {U64.is_zero(sz) == True{} : Bool}, CE9.pd(w, fds, fd, d)>,
    ksc: CE9.SCK(w, roots0, C, D, L, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, CG3.nb(bx), fds, inp, out, th, tr, mu, log),
    hhm: @hk: {ok == True{} : Bool} -> {Nat.is_lt(U32.to_nat(Hd.slen(H)), 266241n) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> KEB0.PO(w, roots0, C, D, L, Tar.pm_check(Tar.cfg_chk(Tar.bx_cfg(bx)), ok, rm, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), bx), Tar.pm_check(Tar.cfg_chk(Tar.bx_cfg(CG3.nb(bx))), ok, rm, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), CG3.nb(bx)), fds, inp, out, th, tr, mu, log):
  match ok, rm:
    case False{}, r:
      match bx:
        case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
          match cfg:
            case Tar.Cfg{+cg, +cv, +co, +cl, +cdp, +ccp, +cpl, +cch}:
              +hch = Equal.trans(Bool, cch, Tar.cfg_chk(C), True{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_chk(c), Tar.bx_cfg(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), C, ec), hchk)
              +hcv = Equal.trans(Bool, cv, Tar.cfg_verbose(C), False{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_verbose(c), Tar.bx_cfg(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), C, ec), hverb)
          %Equal.sym(Bool, cch, True{}, hch) : KEB0.PO(w, roots0, C, D, L, Tar.pm_check(_, False{}, r, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), Tar.pm_check(_, False{}, r, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), fds, inp, out, th, tr, mu, log)
          (Unit{}, (Tar.pm_check(True{}, False{}, r, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), ({==}, (False{}, ({==}, ({==}, {==}))))))
    case True{}, False{}:
      match bx:
        case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
          match cfg:
            case Tar.Cfg{+cg, +cv, +co, +cl, +cdp, +ccp, +cpl, +cch}:
              +hch = Equal.trans(Bool, cch, Tar.cfg_chk(C), True{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_chk(c), Tar.bx_cfg(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), C, ec), hchk)
              +hcv = Equal.trans(Bool, cv, Tar.cfg_verbose(C), False{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_verbose(c), Tar.bx_cfg(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), C, ec), hverb)
          %Equal.sym(Bool, cch, True{}, hch) : KEB0.PO(w, roots0, C, D, L, Tar.pm_check(_, True{}, False{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), Tar.pm_check(_, True{}, False{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), fds, inp, out, th, tr, mu, log)
          (Unit{}, (Tar.pm_check(True{}, True{}, False{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), ({==}, (False{}, ({==}, ({==}, {==}))))))
    case True{}, True{}:
      match bx:
        case Tar.Bx{+dd, +cc, +tt, +bb, +bad, +cfg}:
          match cfg:
            case Tar.Cfg{+cg, +cv, +co, +cl, +cdp, +ccp, +cpl, +cch}:
              +hch = Equal.trans(Bool, cch, Tar.cfg_chk(C), True{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_chk(c), Tar.bx_cfg(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), C, ec), hchk)
              +hcv = Equal.trans(Bool, cv, Tar.cfg_verbose(C), False{}, Equal.cong(Tar.Cfg, Bool, c => Tar.cfg_verbose(c), Tar.bx_cfg(CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), C, ec), hverb)
          %Equal.sym(Bool, cch, True{}, hch) : KEB0.PO(w, roots0, C, D, L, Tar.pm_check(_, True{}, True{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), Tar.pm_check(_, True{}, True{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), fds, inp, out, th, tr, mu, log)
          %Equal.sym(Bool, cv, False{}, hcv) : KEB0.PO(w, roots0, C, D, L, Tar.pm_out(_, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), Tar.pm_out(_, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), fds, inp, out, th, tr, mu, log)
          +hbcv = hbc({==})
          +hmv = hhm({==})
          SOK(H, fd, sz, ph, d, L, KEB0.PO(w, roots0, C, D, L, Tar.pm_out(False{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), Tar.pm_out(False{}, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}})), fds, inp, out, th, tr, mu, log), hs({==}), hlen => hbs => hlim => hdl =>
            (KE1.KFILL(w, roots0, C, D, L, hd, h2, hBL, hg, hout, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, CG3.nb(Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}), fds, inp, out, th, tr, mu, log,
              ms, mm, Con{x, xs}, acc, pp, H, fd, sz, ph, d, fuel,
              (pre, (hF, (hrd, (htot, (KE2.AND_TT(C7.rfit(xs), C7.xok(x, C7.rtot(xs)), erf, hxk), (CE21.MSAPP(ms, mm, hms0, hmk({==})), hlg({==}, {==}))))))), ec, eL, hP, hl, hba, hoa, hbcv, hcb, (hlen, (hbs, (hlim, hdl))), dds, ksc),
              KEB1.KFILLB(D, L, hd, h2, hBL, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{cg, cv, co, cl, cdp, ccp, cpl, cch}}, fuel, d, H, fd, sz, ph, acc, pp, hP, hl, hlen, hbs, hlim, hmv, hW, eL, hba, hbcv, hdl)))

# pm_emit on both sides
def KEMITP(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +t: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +dev: U64.U64, +ino: U64.U64, +nlink: U32, +maj: U32, +min: U32,
    +path: String, +link: String, +kind: U32, +fd: U32, +un: String, +gn: String, +fuel: Nat,
    +ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +xs: List<&2, Fs.Xe>, +acc: List<&2, U32>, +pp: U32, +d: List<&2, U32>,
    +p: String, +k: Fs.EKind, +u: String, +g: String,
    tie: CE9.TIE(w, roots0, ms, xs, tot),
    hxF: Sigma<&1, &1, List<&2, Fs.Xe>, pre => {CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, Con{Fs.Xe{Fs.Ent{p, k}, u, g}, xs}) : List<&2, Fs.Xe>}>,
    +e1: {path == Wo.e_path(p, k) : String}, +e2: {link == Wo.e_link(k) : String},
    +e3: {Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()) == Wo.e_size(k) : U64.U64},
    +e4: {un == u : String}, +e5: {gn == g : String},
    +hrdm: {CE1.rd(mm) == Fs.Xe{Fs.Ent{p, k}, u, g} : Fs.Xe},
    +hdz: {Pk.lenn(d) == U64.to_nat(Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero())) : Nat},
    hmk: @h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool} -> {CE21.mokm(mm) == True{} : Bool},
    +ec: {Tar.bx_cfg(CG3.nb(bx)) == C : Tar.Cfg}, +eL: {Tar.bx_limit(CG3.nb(bx)) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    hbc: @h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool} -> {BL.bytes_ok(CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min})), fd, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), path}, d)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min})), fd, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), path}, d) == CE2.mmb(mm) : List<&2, U32>},
    hs: @h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool} -> CE4.srcok(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min})), fd, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), path}, d, L),
    dds: Either<&1, &1, {U64.is_zero(Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero())) == True{} : Bool}, CE9.pd(w, fds, fd, d)>,
    ksc: CE9.SCK(w, roots0, C, D, L, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, Tar.tot_next(tot, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero())))}, CG3.nb(bx), fds, inp, out, th, tr, mu, log),
    +hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> KEB0.PO(w, roots0, C, D, L, Tar.pm_emit(Tar.Pm{Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, link, kind, fd}, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, CE4.snk(D, acc, pp), bx), Tar.pm_emit(Tar.Pm{Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, link, kind, fd}, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, CE4.snk(D, acc, pp), CG3.nb(bx)), fds, inp, out, th, tr, mu, log):
  match tie:
    case (+pre0, t1):
      match t1:
        case (+hF0, t2):
          match t2:
            case (+hrd0, t3):
              match t3:
                case (+htot0, t4):
                 match t4:
                  case (+erf, t5):
                   match t5:
                    case (+hms0, +hl0):
                     match hxF:
                       case (+pre, +hF):
                         +SZ = {Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()) : U64.U64}
                         +T2 = {Tar.tot_next(tot, SZ, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), SZ)) : U64.U64}
                         +R = {C7.rtot(xs) : U64.U64}
                         +x = {Fs.Xe{Fs.Ent{p, k}, u, g} : Fs.Xe}
                         KCKP(Tar.str4_ok(path, link, un, gn), Tar.room(T2), w, roots0, C, D, L, hd, h2, hBL, hg, hout, hchk, hverb,
                           roots, frames, links, users, groups, warned, odev, oino, T2, bx, fds, inp, out, th, tr, mu, log,
                           ms, mm, xs, x, acc, pp, Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min}), fd, SZ, path, d, fuel,
                           pre, hF, KE2.RDX(ms, mm, xs, x, hrd0, hrdm),
                           KE2.XT(p, k, u, g, R, path, link, SZ, un, gn, tot, e1, e2, e3, e4, e5, htot0), erf,
                           Equal.sym(Bool, Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(T2)), C7.xok(x, R), KE2.XOK(p, k, u, g, R, path, link, SZ, un, gn, tot, e1, e2, e3, e4, e5, htot0)),
                           hms0, hmk, h4 => hr => KE11.LG(ms, mm, tot, path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, fd, d, hl0, hcb, hdz, h4, hr),
                           ec, eL, hP, hl, hba, hoa, hbc, hcb, hs, dds, ksc,
                           h4 => HM4(path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, h4), hW)

