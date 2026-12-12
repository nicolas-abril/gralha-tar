# tar_entries, create half, KEmit part 1 (bridge-emit): a member's head
# and data go into the stream. cr_emit(H, fd, sz, ph, sc, fuel, ob, bx)
# with ob the scan point's sink snk(D, acc, pp) (O at SScan, ce9 OSCN's
# facts) is the fill from CsHead{H, slen H, fd, sz, ph}: ce5 CFG with
# V = rev_onto(acc, cb(CsHead.., d)), ce9 CFDK for its data facts, ce9 OCFN
# on the result, with the members grown by mm (cb(CsHead.., d) == mmb mm)
# and TIE given for the grown members (KFILL).
# TAPP: tarb over mapp; HO: the stream so far plus the new member's bytes
# is plain(ms ++ [mm], 0).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./ce9.bend as CE9

def TAPP(xs: List<&2, CE1.Mm>, +ys: List<&2, CE1.Mm>) -> {CE2.tarb(CE2.mapp(xs, ys)) == BL.app(CE2.tarb(xs), CE2.tarb(ys)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      %Equal.sym(List<&2, U32>, CE2.tarb(CE2.mapp(t, ys)), BL.app(CE2.tarb(t), CE2.tarb(ys)), TAPP(t, ys)) : {BL.app(CE2.mmb(m), _) == BL.app(BL.app(CE2.mmb(m), CE2.tarb(t)), CE2.tarb(ys)) : List<&2, U32>}
      Equal.sym(List<&2, U32>, BL.app(BL.app(CE2.mmb(m), CE2.tarb(t)), CE2.tarb(ys)), BL.app(CE2.mmb(m), BL.app(CE2.tarb(t), CE2.tarb(ys))), Lk.app.assoc(CE2.mmb(m), CE2.tarb(t), CE2.tarb(ys)))

# plain(ms, 0) then the member's bytes is plain(ms ++ [mm], 0)
def PLAPP(+ms: List<&2, CE1.Mm>, +mm: CE1.Mm) -> {BL.app(CE2.plain(ms, 0n), CE2.mmb(mm)) == CE2.plain(CE2.mapp(ms, Con{mm, Nil{}}), 0n) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, BL.app(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}})), []), CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}})), Lk.app.nil(CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}})))) : {BL.app(CE2.plain(ms, 0n), CE2.mmb(mm)) == _ : List<&2, U32>}
  %Equal.sym(List<&2, U32>, CE2.tarb(CE2.mapp(ms, Con{mm, Nil{}})), BL.app(CE2.tarb(ms), CE2.tarb(Con{mm, Nil{}})), TAPP(ms, Con{mm, Nil{}})) : {BL.app(CE2.plain(ms, 0n), CE2.mmb(mm)) == _ : List<&2, U32>}
  %Equal.sym(List<&2, U32>, BL.app(CE2.mmb(mm), []), CE2.mmb(mm), Lk.app.nil(CE2.mmb(mm))) : {BL.app(CE2.plain(ms, 0n), CE2.mmb(mm)) == BL.app(CE2.tarb(ms), _) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, BL.app(CE2.tarb(ms), []), CE2.tarb(ms), Lk.app.nil(CE2.tarb(ms))) : {BL.app(_, CE2.mmb(mm)) == BL.app(CE2.tarb(ms), CE2.mmb(mm)) : List<&2, U32>}
  {==}

# the stream so far (out, then the sink's acc) and the new member's bytes
def HO(+out: List<&2, U32>, +acc: List<&2, U32>, +ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +cb: List<&2, U32>,
    +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>}, +hcb: {cb == CE2.mmb(mm) : List<&2, U32>})
    -> {Lk.rev_onto(out, Lk.rev_onto(acc, cb)) == CE2.plain(CE2.mapp(ms, Con{mm, Nil{}}), 0n) : List<&2, U32>}:
  %Equal.sym(List<&2, U32>, Lk.rev_onto(acc, cb), BL.app(Lk.rev_onto(acc, []), cb), CE9.ROA(acc, [], cb)) : {Lk.rev_onto(out, _) == CE2.plain(CE2.mapp(ms, Con{mm, Nil{}}), 0n) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Lk.rev_onto(out, BL.app(Lk.rev_onto(acc, []), cb)), BL.app(Lk.rev_onto(out, Lk.rev_onto(acc, [])), cb), CE9.ROA(out, Lk.rev_onto(acc, []), cb)) : {_ == CE2.plain(CE2.mapp(ms, Con{mm, Nil{}}), 0n) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Lk.rev_onto(out, Lk.rev_onto(acc, [])), CE2.plain(ms, 0n), hoa) : {BL.app(_, cb) == CE2.plain(CE2.mapp(ms, Con{mm, Nil{}}), 0n) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, cb, CE2.mmb(mm), hcb) : {BL.app(CE2.plain(ms, 0n), _) == CE2.plain(CE2.mapp(ms, Con{mm, Nil{}}), 0n) : List<&2, U32>}
  PLAPP(ms, mm)

# the head of a member into the scan point's sink, then the fill on
def KFILL(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +xs: List<&2, Fs.Xe>, +acc: List<&2, U32>, +pp: U32,
    +H: String, +fd: U32, +sz: U64.U64, +ph: String, +d: List<&2, U32>, -fuel: Nat,
    tie: CE9.TIE(w, roots0, CE2.mapp(ms, Con{mm, Nil{}}), xs, Tar.sc_tot(sc)), +ec: {Tar.bx_cfg(bx) == C : Tar.Cfg}, +eL: {Tar.bx_limit(bx) == L : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool},
    +hba: {BL.bytes_ok(acc) == True{} : Bool}, +hoa: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>},
    +hbc: {BL.bytes_ok(CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d)) == True{} : Bool},
    +hcb: {CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d) == CE2.mmb(mm) : List<&2, U32>},
    hs: CE4.srcok(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d, L),
    dds: Either<&1, &1, {U64.is_zero(sz) == True{} : Bool}, CE9.pd(w, fds, fd, d)>,
    ksc: CE9.SCK(w, roots0, C, D, L, sc, bx, fds, inp, out, th, tr, mu, log))
    -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cr_emit(H, fd, sz, ph, sc, fuel, CE4.snk(D, acc, pp), bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
  +CB = {CE4.cb(Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, d) : List<&2, U32>}
  %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, CE4.snk(D, acc, pp), _), sc, bx, Tar.sc_done(sc)), MW))
  CE9.CFDK(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, CE4.snk(D, acc, pp), L, w, fds, d, 0n,
    cf => CE5.R(cf, D, d, Lk.rev_onto(acc, CB), L) -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
    cf => f => rr => CE9.OCFN(cf, w, roots0, C, D, L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, CE2.mapp(ms, Con{mm, Nil{}}), xs, d, Lk.rev_onto(acc, CB), 0n,
      tie, (ec, eL), CE9.BRO(acc, CB, hba, hbc), HO(out, acc, ms, mm, CB, hoa, hcb), rr, f, ksc),
    dds, {==})(CE5.CFG(D, d, Lk.rev_onto(acc, CB), L, hd, h2, hBL, 16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, acc, pp, hP, hl, hs, {==}))
