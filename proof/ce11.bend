# tar_entries, create half: the batch states' steps keep O (ce9), plain
# mode, by hand.
# OREAD: SCRead with its answer ARead{arr, err, got}, the read in full
# (hok: J's ak) -> cr_read True: the fill resumed on arr (O's R, its src's
# dd/zk through CFDK) and ce9's OCFN on its result; the scan's move from a
# scan point is ksc (SCK).
# OPLAIN: SCPlain (done False) with its answer -> the next batch's fill
# (OPL, per src kind) and OCFN.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./ce1.bend as CE1
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce7.bend as CE7
import ../../bend2-libs/byte-words/lists.bend as BL

def OREAD(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String},
    fuel: Nat, more: Bool, src: Tar.Cs, +cap: U32, +pos: U32, +n: U32, +path: String, +sc: Tar.Sc, +bx: Tar.Bx, arr: Array<U32>, +err: U32, +got: U32,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hok: {Bool.and(U32.is_eq(err, 0), U32.is_eq(got, n)) == True{} : Bool},
    o: CE9.OS(w, roots0, C, D, L, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, Tar.ARead{arr, err, got}, out, fds),
    ksc: CE9.SCK(w, roots0, C, D, L, sc, bx, fds, inp, out, th, tr, mu, log))
    -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.step(Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, Tar.ARead{arr, err, got}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match o:
    case (+ms, o1):
      match o1:
        case (+xs, o2):
          match o2:
            case (+d, o3):
              match o3:
                case (+V, o4):
                  match o4:
                    case (+z, o5):
                      match o5:
                        case (tie, o6):
                          match o6:
                            case (bk, o7):
                              match bk:
                                case (+ec, +eL):
                                  match o7:
                                    case (+hb, o8):
                                      match o8:
                                        case (+ho, o9):
                                          match o9:
                                            case (r, o10):
                                              match o10:
                                                case (dds, zks):
                                                  -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
                                                  %Equal.sym(Bool, Bool.and(U32.is_eq(err, 0), U32.is_eq(got, n)), True{}, hok) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cr_read(_, fuel, more, src, arr, cap, pos, path, sc, bx), MW))
                                                  %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(Tar.cf_go(fuel, more, src, Words.Sink{arr, cap, pos}, _), sc, bx, Tar.sc_done(sc)), MW))
                                                  CE9.CFDK(fuel, more, src, Words.Sink{arr, cap, pos}, L, w, fds, d, z,
                                                    cf => CE5.R(cf, D, d, V, L) -> CE9.OM(w, roots0, C, D, L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
                                                    cf => f => rr => CE9.OCFN(cf, w, roots0, C, D, L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, V, z, tie, (ec, eL), hb, ho, rr, f, ksc),
                                                    dds, zks)(r)

# SCPlain, more batches to come (done False): cr_plain_next -> a new batch
# (ce7 BSTART: batch_new is snk(D, [], 0), the fill owes cb(src, d)), the
# fill (CFDK) and OCFN. D = the run's depth. src is rebuilt per kind (a Cs
# is used by BSTART and CFDK both).
def OPL(s: Tar.Cs, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hcap: {Tar.cfg_cap(C) == U32.shln(1, U32.to_nat(Tar.cfg_depth(C))) : U32},
    +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +z: Nat,
    tie: CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), +ec: {Tar.bx_cfg(bx) == C : Tar.Cfg}, +eL: {Tar.bx_limit(bx) == L : U32},
    +hb: {BL.bytes_ok(CE4.cb(s, d)) == True{} : Bool}, +ho: {Lk.rev_onto(out, CE4.cb(s, d)) == CE2.plain(ms, z) : List<&2, U32>},
    hs: CE4.srcok(s, d, L), dds: CE9.dd(w, fds, s, d), zks: CE9.zk(s, z),
    ksc: CE9.SCK(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, bx, fds, inp, out, th, tr, mu, log))
    -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cr_resume(s, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match s:
    case Tar.CsNext{}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), _), sc, bx, Tar.sc_done(sc)), MW))
      CE9.CFDK(16384n, True{}, Tar.CsNext{}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), L, w, fds, d, z,
        cf => CE5.R(cf, U32.to_nat(Tar.cfg_depth(C)), d, CE4.cb(Tar.CsNext{}, d), L) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
        cf => f => rr => CE9.OCFN(cf, w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, CE4.cb(Tar.CsNext{}, d), z, tie, (ec, eL), hb, ho, rr, f, ksc),
        dds, zks)(CE7.BSTART(d, L, Tar.cfg_depth(C), Tar.cfg_cap(C), hcap, hd, h2, hBL, CE4.cb(Tar.CsNext{}, d), 16384n, Tar.CsNext{}, hs, {==}))
    case Tar.CsHead{+h, +len, +fd, +size, +path}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsHead{h, len, fd, size, path}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), _), sc, bx, Tar.sc_done(sc)), MW))
      CE9.CFDK(16384n, True{}, Tar.CsHead{h, len, fd, size, path}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), L, w, fds, d, z,
        cf => CE5.R(cf, U32.to_nat(Tar.cfg_depth(C)), d, CE4.cb(Tar.CsHead{h, len, fd, size, path}, d), L) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
        cf => f => rr => CE9.OCFN(cf, w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, CE4.cb(Tar.CsHead{h, len, fd, size, path}, d), z, tie, (ec, eL), hb, ho, rr, f, ksc),
        dds, zks)(CE7.BSTART(d, L, Tar.cfg_depth(C), Tar.cfg_cap(C), hcap, hd, h2, hBL, CE4.cb(Tar.CsHead{h, len, fd, size, path}, d), 16384n, Tar.CsHead{h, len, fd, size, path}, hs, {==}))
    case Tar.CsData{+fd, +size, +at, +path}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsData{fd, size, at, path}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), _), sc, bx, Tar.sc_done(sc)), MW))
      CE9.CFDK(16384n, True{}, Tar.CsData{fd, size, at, path}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), L, w, fds, d, z,
        cf => CE5.R(cf, U32.to_nat(Tar.cfg_depth(C)), d, CE4.cb(Tar.CsData{fd, size, at, path}, d), L) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
        cf => f => rr => CE9.OCFN(cf, w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, CE4.cb(Tar.CsData{fd, size, at, path}, d), z, tie, (ec, eL), hb, ho, rr, f, ksc),
        dds, zks)(CE7.BSTART(d, L, Tar.cfg_depth(C), Tar.cfg_cap(C), hcap, hd, h2, hBL, CE4.cb(Tar.CsData{fd, size, at, path}, d), 16384n, Tar.CsData{fd, size, at, path}, hs, {==}))
    case Tar.CsPad{+left}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsPad{left}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), _), sc, bx, Tar.sc_done(sc)), MW))
      CE9.CFDK(16384n, True{}, Tar.CsPad{left}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), L, w, fds, d, z,
        cf => CE5.R(cf, U32.to_nat(Tar.cfg_depth(C)), d, CE4.cb(Tar.CsPad{left}, d), L) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
        cf => f => rr => CE9.OCFN(cf, w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, CE4.cb(Tar.CsPad{left}, d), z, tie, (ec, eL), hb, ho, rr, f, ksc),
        dds, zks)(CE7.BSTART(d, L, Tar.cfg_depth(C), Tar.cfg_cap(C), hcap, hd, h2, hBL, CE4.cb(Tar.CsPad{left}, d), 16384n, Tar.CsPad{left}, hs, {==}))
    case Tar.CsZero{+left}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsZero{left}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), _), sc, bx, Tar.sc_done(sc)), MW))
      CE9.CFDK(16384n, True{}, Tar.CsZero{left}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), L, w, fds, d, z,
        cf => CE5.R(cf, U32.to_nat(Tar.cfg_depth(C)), d, CE4.cb(Tar.CsZero{left}, d), L) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
        cf => f => rr => CE9.OCFN(cf, w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, CE4.cb(Tar.CsZero{left}, d), z, tie, (ec, eL), hb, ho, rr, f, ksc),
        dds, zks)(CE7.BSTART(d, L, Tar.cfg_depth(C), Tar.cfg_cap(C), hcap, hd, h2, hBL, CE4.cb(Tar.CsZero{left}, d), 16384n, Tar.CsZero{left}, hs, {==}))
    case Tar.CsDone{}:
      -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
      %Equal.sym(U32, Tar.bx_limit(bx), L, eL) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsDone{}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), _), sc, bx, Tar.sc_done(sc)), MW))
      CE9.CFDK(16384n, True{}, Tar.CsDone{}, Tar.batch_new(Tar.cfg_depth(C), Tar.cfg_cap(C)), L, w, fds, d, z,
        cf => CE5.R(cf, U32.to_nat(Tar.cfg_depth(C)), d, CE4.cb(Tar.CsDone{}, d), L) -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cf_next(cf, sc, bx, Tar.sc_done(sc)), MW)),
        cf => f => rr => CE9.OCFN(cf, w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, hd, h2, hBL, hg, hout, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, CE4.cb(Tar.CsDone{}, d), z, tie, (ec, eL), hb, ho, rr, f, ksc),
        dds, zks)(CE7.BSTART(d, L, Tar.cfg_depth(C), Tar.cfg_cap(C), hcap, hd, h2, hBL, CE4.cb(Tar.CsDone{}, d), 16384n, Tar.CsDone{}, hs, {==}))

def OPLAIN(src: Tar.Cs, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == "/dev/stdout" : String}, +hcap: {Tar.cfg_cap(C) == U32.shln(1, U32.to_nat(Tar.cfg_depth(C))) : U32},
    +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    o: CE9.OS(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.SCPlain{src, False{}, sc, bx}, Tar.AArr{a}, out, fds),
    ksc: CE9.SCK(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, bx, fds, inp, out, th, tr, mu, log))
    -> CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.step(Tar.SCPlain{src, False{}, sc, bx}, Tar.AArr{a}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log})):
  match o:
    case (+ms, o1):
      match o1:
        case (+xs, o2):
          match o2:
            case (+d, o3):
              match o3:
                case (+z, o4):
                  match o4:
                    case (tie, o5):
                      match o5:
                        case (bk, o6):
                          match bk:
                            case (+ec, +eL):
                              match o6:
                                case (+hb, o7):
                                  match o7:
                                    case (+ho, o8):
                                      match o8:
                                        case (hs, o9):
                                          match o9:
                                            case (dds, o10):
                                              match o10:
                                                case (zks, hf):
                                                  -MW = {Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log} : Tar.Mw}
                                                  %Equal.sym(Tar.Cfg, Tar.bx_cfg(bx), C, ec) : CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(Tar.cr_resume(src, Tar.batch_new(Tar.cfg_depth(_), Tar.cfg_cap(_)), sc, bx), MW))
                                                  OPL(src, w, roots0, C, L, hd, h2, hBL, hg, hout, hcap, sc, bx, fds, inp, out, th, tr, mu, log, ms, xs, d, z, tie, ec, eL, hb, ho, hs, dds, zks, ksc)
