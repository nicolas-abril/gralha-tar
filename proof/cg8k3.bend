# tar_entries, create half, gzip (bridge-gzo 32), step 8k3: the twins' goal
# and leaves.
#   GXJ   the keb twins' Pi goal: the image move's frame (cg3f FG) and its G
#         (cr8, the create run's invariant handed on: from C19.STEP at the
#         scan point, carried by the twins' goal rewrites) -> cg8g0 LXFP of
#         the gzip move;
#   POGX  a never-TL keb leaf (KEB0.PO + zsrc False) is GXJ (cg8k0 POG);
#   GEJ   the image's G at a member's fill cr_emit(.., sc', ..) gives
#         cg8g0 EJS at sc': once sc_done(sc'), the fill's next move is a
#         pread (SCRead), or a batch out (cb_mode at gz off: SCPlain, after the
#         end's zeros for a scan reached, cg8i5 ZGO's walk); the model answers
#         both without a stop, so cr8's J holds there, whose SPT at sc' gives
#         EJ (cg8i9 SPJ).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cr8.bend as C8
import ./cg3f.bend as CG3F
import ./cg5.bend as CG5
import ./cg8g0.bend as G0
import ./cg8i5.bend as G8I5
import ./cg8i9.bend as G9
import ./cg8k0.bend as G8K0
import ./keb0.bend as KEB0

# the twins' goal
def GXJ(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, -g: Tar.Go, -gn: Tar.Go, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +B40: Nat, +B64: Nat) -> Type:
  @fg: CG3F.FG(gn, U32.to_nat(Tar.cfg_depth(C)), T0, w0, L, B, U) ->
  @gq: C8.G(w, roots0, U, B40, B64, gn, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}) ->
  G0.LXFP(Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, gout, th, tr, mu, log}), M.Ps{w, fds}, inp, gout, out, th, tr, mu, log, w, roots0, C, L, T0, w0, B, U)

# a never-TL leaf
def POGX(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, g: Tar.Go, gn: Tar.Go, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +B40: Nat, +B64: Nat,
    +hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},
    po: KEB0.PO(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, g, gn, fds, inp, out, th, tr, mu, log),
    +hz: {G0.zsrc(Tar.m_turn(g, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, gout, th, tr, mu, log})) == False{} : Bool})
    -> GXJ(w, roots0, C, L, g, gn, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U, B40, B64):
  fg => gq => G8K0.POG(w, roots0, C, L, g, gn, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U, hd, h2, hBL, po, hz)(fg)

# GX -> GXJ (the image's G unused)
def GXG(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, -g: Tar.Go, -gn: Tar.Go, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, +B40: Nat, +B64: Nat,
    gx: G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, g, gn, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U))
    -> GXJ(w, roots0, C, L, g, gn, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U, B40, B64):
  fg => gq => gx(fg)

# The image's G at a fill gives EJS
# --------------------------------

# a pread answered (no stop): J at SCRead, its SPT
def SPRM(-fuel: Nat, -more: Bool, -src: Tar.Cs, -cap: U32, -pos: U32, -n: U32, -path: String, +sc: Tar.Sc, +bx2: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    -an: Tar.Ans, mw: Tar.Mw, q: C8.J(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx2}, an, mw),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match mw:
    case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
      match q:
        case (+fds2, (+hps, (+hos, (di, (spt, +i1))))):
          G9.SPJ(w, roots0, U, B40, B64, sc, bx2, fds2, hc, spt)

def SPRS(-fuel: Nat, -more: Bool, -src: Tar.Cs, -cap: U32, -pos: U32, -n: U32, -path: String, +sc: Tar.Sc, +bx2: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    s: Bool, -an: Tar.Ans, mw: Tar.Mw, +hs: {s == False{} : Bool}, q: C8.GR(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx2}, Tar.Mr{an, mw, s}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match s:
    case True{}:
      Arr.C1.Bool.clash.tf(G9.XJ(w, roots0, sc), hs)
    case False{}:
      SPRM(fuel, more, src, cap, pos, n, path, sc, bx2, w, roots0, U, B40, B64, an, mw, q, hc)

def SPRR(-fuel: Nat, -more: Bool, -src: Tar.Cs, -cap: U32, -pos: U32, -n: U32, -path: String, +sc: Tar.Sc, +bx2: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    r: Tar.Mr, +hs: {C8.mr_stop(r) == False{} : Bool}, q: C8.GR(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx2}, r),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match r:
    case Tar.Mr{an, mw, s}:
      SPRS(fuel, more, src, cap, pos, n, path, sc, bx2, w, roots0, U, B40, B64, s, an, mw, hs, q, hc)

# a batch appended (the model writes it, no stop): J at SCPlain, its SPT
def GAP(so: Bool, r: Tar.Rb, -nm: String, -src: Tar.Cs, +fin: Bool, +sc: Tar.Sc, +bx2: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    q: C8.GR(w, roots0, U, B40, B64, Tar.SCPlain{src, fin, sc, bx2}, Tar.m_wr(so, True{}, nm, r, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log)),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match so, r:
    case True{}, Tar.Rb{a, o}:
      match q:
        case (+fds2, (+hps, (+hos, (di, (spt, (+i1, +i2)))))):
          G9.SPJ(w, roots0, U, B40, B64, sc, bx2, fds2, hc, spt)
    case False{}, Tar.Rb{a, o}:
      match q:
        case (+fds2, (+hps, (+hos, (di, (spt, (+i1, +i2)))))):
          G9.SPJ(w, roots0, U, B40, B64, sc, bx2, fds2, hc, spt)

# a batch out at gz off
def GCB2(src: Tar.Cs, ob: Words.Sink, +fin: Bool, +sc: Tar.Sc, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    gq: C8.G(w, roots0, U, B40, B64, Tar.cb_mode(False{}, src, ob, fin, sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match ob:
    case Words.Sink{a, +cap, +pos}:
      match gq:
        case (y, (e, q)):
          q2 = CG5.TRG(Tar.Mt, y, Tar.m_turn(Tar.cb_mode(False{}, src, Words.Sink{a, cap, pos}, fin, sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
            Equal.sym(Tar.Mt, Tar.m_turn(Tar.cb_mode(False{}, src, Words.Sink{a, cap, pos}, fin, sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), y, e),
            z => C8.Q(w, roots0, U, B40, B64, z), q)
          GAP(String.eq(Tar.cr_out(bxn), "/dev/stdout"), Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, []}, 0), Hs.utf8(Tar.cr_out(bxn)), src, fin, sc, Tar.bx_after(bxn, Tar.bx_crc(bxn), pos),
            w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, q2, hc)

def GCB(src: Tar.Cs, ob: Words.Sink, +fin: Bool, +sc: Tar.Sc, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hgz0: {Tar.cfg_gz(Tar.bx_cfg(bxn)) == False{} : Bool},
    gq: C8.G(w, roots0, U, B40, B64, Tar.cb_mode(Tar.cfg_gz(Tar.bx_cfg(bxn)), src, ob, fin, sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  GCB2(src, ob, fin, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log,
    CG5.TRG(Bool, Tar.cfg_gz(Tar.bx_cfg(bxn)), False{}, hgz0, z => C8.G(w, roots0, U, B40, B64, Tar.cb_mode(z, src, ob, fin, sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), gq), hc)

# the end's zeros (cg8i5 ZGO's walk): a zero source fills to a CfFull, then the batch out
def GZ(fuel: Nat, more: Bool, s: Tar.Cs, ob: Words.Sink, +limit: U32, +hs: {G0.zcs(s) == True{} : Bool}, +sc: Tar.Sc, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hgz0: {Tar.cfg_gz(Tar.bx_cfg(bxn)) == False{} : Bool},
    gq: C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.cf_go(fuel, more, s, ob, limit), sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match fuel:
    case 0n:
      match more:
        case True{}:
          match s:
            case Tar.CsDone{}:
              GCB(Tar.CsDone{}, ob, True{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsZero{+left}:
              GCB(Tar.CsZero{left}, ob, False{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
        case False{}:
          match s:
            case Tar.CsDone{}:
              GCB(Tar.CsDone{}, ob, True{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsZero{+left}:
              GCB(Tar.CsZero{left}, ob, False{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
    case 1n+p:
      match more:
        case False{}:
          match s:
            case Tar.CsDone{}:
              GCB(Tar.CsDone{}, ob, True{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsZero{+left}:
              GCB(Tar.CsZero{left}, ob, False{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
        case True{}:
          match s:
            case Tar.CsDone{}:
              GCB(Tar.CsDone{}, ob, True{}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsZero{+left}:
              match ob:
                case Words.Sink{a, +cap, +pos}:
                  +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
                  GZ(p, U32.is_lt((pos + take : U32), limit), Bool.pick(Tar.Cs, U32.is_eq((left - take : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - take : U32)}),
                    Words.Sink{a, cap, (pos + take : U32)}, limit, G8I5.ZPK(U32.is_eq((left - take : U32), 0), (left - take : U32)), sc, bxn,
                    w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft(G9.XJ(w, roots0, sc), hs)

# a scan reached: cf_zero's fill
def GZS(fuel: Nat, ob: Words.Sink, +sc: Tar.Sc, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hgz0: {Tar.cfg_gz(Tar.bx_cfg(bxn)) == False{} : Bool},
    gq: C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.cf_zero(fuel, ob, bxn), sc, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match ob:
    case Words.Sink{a, +cap, +pos}:
      GZ(fuel, True{}, Tar.CsZero{Tar.zeros(bxn, pos)}, Words.Sink{a, cap, pos}, Tar.bx_limit(bxn), {==}, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)

# any fill's next move at a done scan
def GEC(cf: Tar.Cf, +sc: Tar.Sc, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hgz0: {Tar.cfg_gz(Tar.bx_cfg(bxn)) == False{} : Bool},
    gq: C8.G(w, roots0, U, B40, B64, Tar.cf_next(cf, sc, bxn, True{}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  match cf:
    case Tar.CfNeed{fuel, more, src, +fd, +at, a, +start, +n, cap, pos, path}:
      match gq:
        case (y, (e, q)):
          q2 = CG5.TRG(Tar.Mt, y, Tar.m_turn(Tar.Go{Tar.QPread{fd, at, a, start, n}, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bxn}}, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
            Equal.sym(Tar.Mt, Tar.m_turn(Tar.Go{Tar.QPread{fd, at, a, start, n}, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bxn}}, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), y, e),
            z => C8.Q(w, roots0, U, B40, B64, z), q)
          SPRR(fuel, more, src, cap, pos, n, path, sc, bxn, w, roots0, U, B40, B64,
            Tar.m_answer(Tar.QPread{fd, at, a, start, n}, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), {==}, q2, hc)
    case Tar.CfScan{fuel, ob}:
      GZS(fuel, ob, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)
    case Tar.CfFull{src, ob, fin}:
      GCB(src, ob, fin, sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)

def GEJ2(+H: String, +fd: U32, +sz: U64.U64, +ph: String, +sc: Tar.Sc, -fuel: Nat, ob: Words.Sink, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hgz0: {Tar.cfg_gz(Tar.bx_cfg(bxn)) == False{} : Bool},
    gq: C8.G(w, roots0, U, B40, B64, Tar.cr_emit(H, fd, sz, ph, sc, fuel, ob, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}),
    +hc: {Tar.sc_done(sc) == True{} : Bool}) -> G9.XJ(w, roots0, sc):
  GEC(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, ob, Tar.bx_limit(bxn)), sc, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0,
    CG5.TRG(Bool, Tar.sc_done(sc), True{}, hc, d => C8.G(w, roots0, U, B40, B64, Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsHead{H, Hd.slen(H), fd, sz, ph}, ob, Tar.bx_limit(bxn)), sc, bxn, d), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}), gq), hc)

# GEJ: the image's G at a member's fill -> EJS at the fill's scan state
def GEJ(+H: String, +fd: U32, +sz: U64.U64, +ph: String, +sc: Tar.Sc, -fuel: Nat, ob: Words.Sink, +bxn: Tar.Bx,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat,
    +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hgz0: {Tar.cfg_gz(Tar.bx_cfg(bxn)) == False{} : Bool},
    gq: C8.G(w, roots0, U, B40, B64, Tar.cr_emit(H, fd, sz, ph, sc, fuel, ob, bxn), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}))
    -> G0.EJS(sc, w, roots0):
  hc => GEJ2(H, fd, sz, ph, sc, fuel, ob, bxn, w, roots0, U, B40, B64, fds, inp, out, th, tr, mu, log, hgz0, gq, hc)

# U's two spellings (rl96 UPC's copy)
def UPC(k: Nat, +v: Nat) -> {Arr.C4.Nat.up(k, v) == U64.up(k, v) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => Nat.double(x), Arr.C4.Nat.up(q, v), U64.up(q, v), UPC(q, v))
