# tar_entries, create half, KEmit part 2 (bridge-emit): pm_emit at a scan
# point keeps O. KEMIT(Pm{Stt{..}, path, link, kind, fd}, un, gn, sc, fuel,
# snk(D, acc, pp), bx): the member's checks (str4_ok, room) are the model's
# xok of its entry x = Xe{Ent{p, k}, u, g} (cr15 XT/XOK, copied: the header
# strings and size are x's, un/gn are u/g); failed, the run dies (FINO
# Unit); passed, cr_emit, ke1 KFILL with TIE grown by x: the walk's list F
# is pre' ++ (x <> xs) (hypothesis hxF: ce12 SUFJ on EM's CW, after ce13
# XSEQ ties O's xs to J's), rdall(ms ++ [mm]) == reverse(x <> xs) given
# rd(mm) == x (RDX; RGA: reverse.go over an appended accumulator), the
# bound T2 == rtot(x <> xs), rfit(x <> xs) from the checks.
# The member's own facts (hcb: cb(CsHead{head h, ..}, d) == mmb mm, hrdm:
# rd mm == x, hbc, srcok, the data's Either) are hypotheses here: the
# header lemmas and the extractor give them per kind; hbc and srcok only
# once pm_check's str4_ok passed (ke5: the head's length bound needs it).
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
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./cr7.bend as C7
import ./ce21.bend as CE21
import ./ke1.bend as KE1
import ./ke11.bend as KE11

def AND_TT(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  %Equal.sym(Bool, b, True{}, hb) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

# the bound after the member: the model's xtot of its entry
def XT(+p: String, +k: Fs.EKind, +u: String, +g: String, +R: U64.U64, +path: String, +link: String, +sz: U64.U64, +un: String, +gn: String, +tot: U64.U64, +e1: {path == Wo.e_path(p, k) : String}, +e2: {link == Wo.e_link(k) : String}, +e3: {sz == Wo.e_size(k) : U64.U64}, +e4: {un == u : String}, +e5: {gn == g : String}, +e6: {tot == R : U64.U64})
    -> {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == C7.xtot(Fs.Xe{Fs.Ent{p, k}, u, g}, R) : U64.U64}:
  %e1 : {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == Tar.tot_next(R, Wo.e_size(k), Tar.mcost(Hd.slen(_), Hd.slen(Wo.e_link(k)), Hd.slen(u), Hd.slen(g), Wo.e_size(k))) : U64.U64}
  %e2 : {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == Tar.tot_next(R, Wo.e_size(k), Tar.mcost(Hd.slen(path), Hd.slen(_), Hd.slen(u), Hd.slen(g), Wo.e_size(k))) : U64.U64}
  %e3 : {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == Tar.tot_next(R, _, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(u), Hd.slen(g), _)) : U64.U64}
  %e4 : {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == Tar.tot_next(R, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(_), Hd.slen(g), sz)) : U64.U64}
  %e5 : {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == Tar.tot_next(R, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(_), sz)) : U64.U64}
  %e6 : {Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) == Tar.tot_next(_, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)) : U64.U64}
  {==}

# the member's checks: the model's xok of its entry
def XOK(+p: String, +k: Fs.EKind, +u: String, +g: String, +R: U64.U64, +path: String, +link: String, +sz: U64.U64, +un: String, +gn: String, +tot: U64.U64, +e1: {path == Wo.e_path(p, k) : String}, +e2: {link == Wo.e_link(k) : String}, +e3: {sz == Wo.e_size(k) : U64.U64}, +e4: {un == u : String}, +e5: {gn == g : String}, +e6: {tot == R : U64.U64})
    -> {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == C7.xok(Fs.Xe{Fs.Ent{p, k}, u, g}, R) : Bool}:
  %e1 : {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == Bool.and(Tar.str4_ok(_, Wo.e_link(k), u, g), Tar.room(Tar.tot_next(R, Wo.e_size(k), Tar.mcost(Hd.slen(_), Hd.slen(Wo.e_link(k)), Hd.slen(u), Hd.slen(g), Wo.e_size(k))))) : Bool}
  %e2 : {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == Bool.and(Tar.str4_ok(path, _, u, g), Tar.room(Tar.tot_next(R, Wo.e_size(k), Tar.mcost(Hd.slen(path), Hd.slen(_), Hd.slen(u), Hd.slen(g), Wo.e_size(k))))) : Bool}
  %e3 : {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == Bool.and(Tar.str4_ok(path, link, u, g), Tar.room(Tar.tot_next(R, _, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(u), Hd.slen(g), _)))) : Bool}
  %e4 : {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == Bool.and(Tar.str4_ok(path, link, _, g), Tar.room(Tar.tot_next(R, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(_), Hd.slen(g), sz)))) : Bool}
  %e5 : {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == Bool.and(Tar.str4_ok(path, link, un, _), Tar.room(Tar.tot_next(R, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(_), sz)))) : Bool}
  %e6 : {Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) == Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(Tar.tot_next(_, sz, Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), sz)))) : Bool}
  {==}

# reverse.go over an appended accumulator
def RGA(xs: List<&2, Fs.Xe>, +acc: List<&2, Fs.Xe>, +ys: List<&2, Fs.Xe>) -> {List.reverse.go(&2, Fs.Xe, xs, List.append(&2, Fs.Xe, acc, ys)) == List.append(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, xs, acc), ys) : List<&2, Fs.Xe>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RGA(t, Con{h, acc}, ys)

# the members grown by mm list as the entries grown by x
def RDX(+ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +xs: List<&2, Fs.Xe>, +x: Fs.Xe,
    +hrd: {CE2.rdall(ms) == List.reverse(&2, Fs.Xe, xs) : List<&2, Fs.Xe>}, +hrdm: {CE1.rd(mm) == x : Fs.Xe})
    -> {CE2.rdall(CE2.mapp(ms, Con{mm, Nil{}})) == List.reverse(&2, Fs.Xe, Con{x, xs}) : List<&2, Fs.Xe>}:
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(CE2.mapp(ms, Con{mm, Nil{}})), List.append(&2, Fs.Xe, CE2.rdall(ms), CE2.rdall(Con{mm, Nil{}})), CE2.RDALL_APP(ms, Con{mm, Nil{}})) : {_ == List.reverse(&2, Fs.Xe, Con{x, xs}) : List<&2, Fs.Xe>}
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), List.reverse(&2, Fs.Xe, xs), hrd) : {List.append(&2, Fs.Xe, _, CE2.rdall(Con{mm, Nil{}})) == List.reverse(&2, Fs.Xe, Con{x, xs}) : List<&2, Fs.Xe>}
  %Equal.sym(Fs.Xe, CE1.rd(mm), x, hrdm) : {List.append(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs), Con{_, Nil{}}) == List.reverse(&2, Fs.Xe, Con{x, xs}) : List<&2, Fs.Xe>}
  Equal.sym(List<&2, Fs.Xe>, List.reverse.go(&2, Fs.Xe, xs, List.append(&2, Fs.Xe, [], Con{x, Nil{}})), List.append(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, xs, []), Con{x, Nil{}}), RGA(xs, [], Con{x, Nil{}}))

# pm_check with the member's checks ok, rm (xok of x): failed, the run
# dies; passed, cr_emit with TIE grown by x (ke1 KFILL)
def KCK(ok: Bool, rm: Bool, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +T2: U64.U64,
    +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +xs: List<&2, Fs.Xe>, +x: Fs.Xe, +acc: List<&2, U32>, +pp: U32,
    +H: String, +fd: U32, +sz: U64.U64, +ph: String, +d: List<&2, U32>, -fuel: Nat,
    +pre: List<&2, Fs.Xe>, +hF: {CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, Con{x, xs}) : List<&2, Fs.Xe>},
    +hrd: {CE2.rdall(CE2.mapp(ms, Con{mm, Nil{}})) == List.reverse(&2, Fs.Xe, Con{x, xs}) : List<&2, Fs.Xe>},
    +htot: {T2 == C7.xtot(x, C7.rtot(xs)) : U64.U64}, +erf: {C7.rfit(xs) == True{} : Bool},
    +hxk: {C7.xok(x, C7.rtot(xs)) == Bool.and(ok, rm) : Bool},
    +hms0: {CE21.msok(ms) == True{} : Bool},
    hmk: @hk: {ok == True{} : Bool} -> {CE21.mokm(mm) == True{} : Bool},
    hlg: @hk: {ok == True{} : Bool} -> @hr: {rm == True{} : Bool} -> {Nat.is_lt(Pk.lenn(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}}))), 1n+U64.to_nat(T2)) == True{} : Bool},
    +ec: {Tar.bx_cfg(bx) == C : Tar.Cfg}, +eL: {Tar.bx_limit(bx) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    hbc: @hk: {ok == True{} : Bool} -> {BL.bytes_ok(CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d) == CE2.mmb(mm) : List<&2, U32>},
    hs: @hk: {ok == True{} : Bool} -> CE4.srcok(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d, L),
    dds: Either<&1, &1, {U64.is_zero(sz) == True{} : Bool}, CE9.pd(w, fds, fd, d)>,
    ksc: CE9.SCK(w, roots0, C, D, L, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, bx, fds, inp, out, th, tr, mu, log))
    -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(Tar.cfg_chk(Tar.bx_cfg(bx)), ok, rm, H, fd, sz, ph, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, fuel, CE4.snk(D, acc, pp), bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match ok, rm:
    case False{}, r:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      -SC = {Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2} : Tar.Sc}
      %Equal.sym(Tar.Cfg, Tar.bx_cfg(bx), C, ec) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(Tar.cfg_chk(_), False{}, r, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      %Equal.sym(Bool, Tar.cfg_chk(C), True{}, hchk) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(_, False{}, r, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      Unit{}
    case True{}, False{}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      -SC = {Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2} : Tar.Sc}
      %Equal.sym(Tar.Cfg, Tar.bx_cfg(bx), C, ec) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(Tar.cfg_chk(_), True{}, False{}, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      %Equal.sym(Bool, Tar.cfg_chk(C), True{}, hchk) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(_, True{}, False{}, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      Unit{}
    case True{}, True{}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      -SC = {Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2} : Tar.Sc}
      %Equal.sym(Tar.Cfg, Tar.bx_cfg(bx), C, ec) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(Tar.cfg_chk(_), True{}, True{}, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      %Equal.sym(Bool, Tar.cfg_chk(C), True{}, hchk) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_check(_, True{}, True{}, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      %Equal.sym(Tar.Cfg, Tar.bx_cfg(bx), C, ec) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_out(Tar.cfg_verbose(_), H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      %Equal.sym(Bool, Tar.cfg_verbose(C), False{}, hverb) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_out(_, H, fd, sz, ph, SC, fuel, CE4.snk(D, acc, pp), bx), MW))
      KE1.KFILL(w, roots0, C, D, L, hd, h2, hBL, hg, hout, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, T2}, bx, fds, inp, out, th, tr, mu, log,
        ms, mm, Con{x, xs}, acc, pp, H, fd, sz, ph, d, fuel,
        (pre, (hF, (hrd, (htot, (AND_TT(C7.rfit(xs), C7.xok(x, C7.rtot(xs)), erf, hxk), (CE21.MSAPP(ms, mm, hms0, hmk({==})), hlg({==}, {==}))))))), ec, eL, hP, hl, hba, hoa, hbc({==}), hcb, hs({==}), dds, ksc)

# pm_emit of a member at a scan point (O's SScan facts with ob = snk(D,
# acc, pp)): the model's entry x = Xe{Ent{p, k}, u, g} of the member is
# next in the walk's list after O's xs (hxF), its header strings and size
# are x's (e1-e3), the owner names u/g (e4/e5), and the member as written
# is mm (hcb, hrdm, ..)
def KEMIT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +t: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +dev: U64.U64, +ino: U64.U64, +nlink: U32, +maj: U32, +min: U32,
    +path: String, +link: String, +kind: U32, +fd: U32, +un: String, +gn: String, -fuel: Nat,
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
    +ec: {Tar.bx_cfg(bx) == C : Tar.Cfg}, +eL: {Tar.bx_limit(bx) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    hbc: @h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool} -> {BL.bytes_ok(CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min})), fd, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), path}, d)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min})), fd, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), path}, d) == CE2.mmb(mm) : List<&2, U32>},
    hs: @h4: {Tar.str4_ok(path, link, un, gn) == True{} : Bool} -> CE4.srcok(Tar.CsHead{Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min}), Hd.slen(Hd.head(Hd.Mh{path, kind, mode, uid, gid, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), mtime, ns, un, gn, link, maj, min})), fd, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), path}, d, L),
    dds: Either<&1, &1, {U64.is_zero(Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero())) == True{} : Bool}, CE9.pd(w, fds, fd, d)>,
    ksc: CE9.SCK(w, roots0, C, D, L, Tar.Sc{roots, frames, fd, links, users, groups, warned, odev, oino, Tar.tot_next(tot, Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero()), Tar.mcost(Hd.slen(path), Hd.slen(link), Hd.slen(un), Hd.slen(gn), Bool.pick(U64.U64, U32.is_eq(kind, 48), size, U64.zero())))}, bx, fds, inp, out, th, tr, mu, log))
    -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.pm_emit(Tar.Pm{Tar.Stt{t, mode, uid, gid, size, mtime, ns, dev, ino, nlink, maj, min}, path, link, kind, fd}, un, gn, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, CE4.snk(D, acc, pp), bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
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
                         KCK(Tar.str4_ok(path, link, un, gn), Tar.room(T2), w, roots0, C, D, L, hd, h2, hBL, hg, hout, hchk, hverb,
                           roots, frames, links, users, groups, warned, odev, oino, T2, bx, fds, inp, out, th, tr, mu, log,
                           ms, mm, xs, x, acc, pp, Hd.head(Hd.Mh{path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min}), fd, SZ, path, d, fuel,
                           pre, hF, RDX(ms, mm, xs, x, hrd0, hrdm),
                           XT(p, k, u, g, R, path, link, SZ, un, gn, tot, e1, e2, e3, e4, e5, htot0), erf,
                           Equal.sym(Bool, Bool.and(Tar.str4_ok(path, link, un, gn), Tar.room(T2)), C7.xok(x, R), XOK(p, k, u, g, R, path, link, SZ, un, gn, tot, e1, e2, e3, e4, e5, htot0)),
                           hms0, hmk, h4 => hr => KE11.LG(ms, mm, tot, path, kind, mode, uid, gid, SZ, mtime, ns, un, gn, link, maj, min, fd, d, hl0, hcb, hdz, h4, hr),
                           ec, eL, hP, hl, hba, hoa, hbc, hcb, hs, dds, ksc)
