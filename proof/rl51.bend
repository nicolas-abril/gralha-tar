# bridge-real, layer 51: where a member's head read ends, for both header
# paths (the direct read of a head the window holds whole, rl52; the
# streamed pax read, bridge-pax). Oracle-free.
#   xk(x, g, kv): x with the read's at and kv (the direct path's
#     xs_set_at(x, t) is xk(x, t, []); the streamed path's xs_set_kv(x, k)
#     is xk(x, 2^32 - 1, k): XSA / XSK).
#   XQE(h, a, src, f, o, x, v, off, n, g, kv): the Go x_begin hands on for
#     the member h (wrap'd): QEntry of rdm(h, path, size, kind), then
#     SXEntW with x_pick's move and the walk's CxWalk.
#   XB: x_begin over a head gs at d, once x_meta is m and xs_globals
#     keeps x; XQW: its wrap at xk is XQE.
#   HX(.., h, Q, c): from the ready look at WHead{t} (fuel 1 + f), C steps
#     reach XQE's turn with the same Mw; the window from off + 512 holds Q
#     (rl45 WJ; off + 512 does not wrap), base and off are multiples of 4,
#     and the look's fuel went down by at most c (rl29 lw). MKHX builds
#     it; HXW weakens c.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rx0.bend as RX0
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl45.bend as RL45
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

def xk(+x: Tar.Xs, +g: U32, +kv: List<&2, Tar.Kv>) -> Tar.Xs:
  match x:
    case Tar.Xs{on, stk, defer, root, bad, slash, at, kv0, cu, cg, uw, gw, gk}:
      Tar.Xs{on, stk, defer, root, bad, slash, g, kv, cu, cg, uw, gw, gk}

def XSA(+x: Tar.Xs, +t: U32) -> {Tar.xs_set_at(x, t) == xk(x, t, []) : Tar.Xs}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

def XSK(+x: Tar.Xs, +k: List<&2, Tar.Kv>) -> {Tar.xs_set_kv(x, k) == xk(x, 4294967295, k) : Tar.Xs}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

# x_begin's Go (unwrapped) for the metadata m and the state X
def xbg(+m: Hd.Mh, a: Array<U32>, +P: String, +Z: U64.U64, +off: U32, +n: U32, +v: Bool, +X: Tar.Xs) -> Tar.Go:
  +cs = Tar.comps(P)
  Tar.Go{Tar.QEntry{m}, Tar.SXEnt{Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), v, Tar.mc_plan(m, cs, Tar.ini(cs), Tar.lst(cs), off, False{}, P, Tar.xs_stk(X), U64.zero(), U64.zero()), X), a, off, Z, n, v}}

# the member's metadata as tar x reads it back
def xm(+h: Hd.Mh) -> Hd.Mh:
  RX0.rdm(h, UT.mh_path(h), UT.mh_size(h), UT.mh_kind(h))

def XQE(+h: Hd.Mh, a: Array<U32>, src: Tar.Src, f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>) -> Tar.Go:
  +P = UT.mh_path(h)
  +cs = Tar.comps(P)
  Tar.Go{Tar.QEntry{xm(h)}, Tar.SXEntW{Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), v, Tar.mc_plan(xm(h), cs, Tar.ini(cs), Tar.lst(cs), off, False{}, P, Tar.xs_stk(x), U64.zero(), U64.zero()), xk(x, g, kv)), Tar.CxWalk{a, src, f, o, v, off, UT.mh_size(h), n}}}

# x_begin over the head gs at d: the metadata m (hm) and x kept by the globals (hx)
def XB(-a: Array<U32>, +gs: String, +d: U32, +g: U32, +X: Tar.Xs, +P: String, +Z: U64.U64, +K: U32, +off: U32, +n: U32, +v: Bool, +m: Hd.Mh,
    +hd: {(off - g : U32) == d : U32},
    +hm: {Tar.x_meta(gs, d, Tar.xs_globals(gs, d, X), P, Z, K) == m : Hd.Mh},
    +hx: {Tar.xs_globals(gs, d, X) == X : Tar.Xs})
    -> {Tar.x_begin((a, gs), g, X, P, Z, K, off, n, v) == xbg(m, a, P, Z, off, n, v, X) : Tar.Go}:
  +e0 = Equal.cong(U32, Tar.Go, z => xbg(Tar.x_meta(gs, z, Tar.xs_globals(gs, z, X), P, Z, K), a, P, Z, off, n, v, Tar.xs_globals(gs, z, X)), (off - g : U32), d, hd)
  +e1 = Equal.cong(Hd.Mh, Tar.Go, z => xbg(z, a, P, Z, off, n, v, Tar.xs_globals(gs, d, X)), Tar.x_meta(gs, d, Tar.xs_globals(gs, d, X), P, Z, K), m, hm)
  +e2 = Equal.cong(Tar.Xs, Tar.Go, z => xbg(m, a, P, Z, off, n, v, z), Tar.xs_globals(gs, d, X), X, hx)
  Equal.trans(Tar.Go, Tar.x_begin((a, gs), g, X, P, Z, K, off, n, v), xbg(Tar.x_meta(gs, d, Tar.xs_globals(gs, d, X), P, Z, K), a, P, Z, off, n, v, Tar.xs_globals(gs, d, X)), xbg(m, a, P, Z, off, n, v, X), e0,
    Equal.trans(Tar.Go, xbg(Tar.x_meta(gs, d, Tar.xs_globals(gs, d, X), P, Z, K), a, P, Z, off, n, v, Tar.xs_globals(gs, d, X)), xbg(m, a, P, Z, off, n, v, Tar.xs_globals(gs, d, X)), xbg(m, a, P, Z, off, n, v, X), e1, e2))

# x_begin's Go at xk, wrap'd, is XQE
def XQW(+h: Hd.Mh, -a: Array<U32>, -src: Tar.Src, -f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>)
    -> {Tar.wrap(xbg(xm(h), a, UT.mh_path(h), UT.mh_size(h), off, n, v, xk(x, g, kv)), src, f, o) == XQE(h, a, src, f, o, x, v, off, n, g, kv) : Tar.Go}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      {==}

# The head read's end
# -------------------

def HX(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 => Sigma<&1, &1, U32, off => Sigma<&1, &1, U32, g => Sigma<&1, &1, List<&2, Tar.Kv>, kv =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(XQE(h, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}, e =>
  Sigma<&1, &1, RL45.WJ(T2, (off + 512 : U32), n2, base2, eof2, inp, Q), w =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, ho =>
  Sigma<&1, &1, {Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, na2 =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {U64.to_nat(base2) == RL41.dd(q) : Nat}>, hq =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, qo => {U32.to_nat(off) == RL41.dd(qo) : Nat}>, hqo =>
  {Nat.is_lt(RL29.lw(1n+f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool}>>>>>>>>>>>>>>>>

def MKHX(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat,
    +C: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>,
    +e: {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(XQE(h, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    w: RL45.WJ(T2, (off + 512 : U32), n2, base2, eof2, inp, Q),
    +ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool},
    +na2: {Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{} : Bool},
    +q: Nat, +eq: {U64.to_nat(base2) == RL41.dd(q) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},
    +hc: {Nat.is_lt(RL29.lw(1n+f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool})
    -> HX(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, h, Q, c):
  (C, (f2, (o2, (T2, (n2, (base2, (eof2, (off, (g, (kv, (e, (w, (ho, (na2, ((q, eq), ((qo, eqo), hc))))))))))))))))

def ADDLE(+c: Nat, +c2: Nat, +L: Nat, +hc: {Nat.is_lt(c, 1n+c2) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, L), 1n+Nat.add(c2, L)) == True{} : Bool}:
  Nt.add.le.l(c, c2, L, hc)

# a cost bound c is one for any c2 >= c
def HXW(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat, +c2: Nat,
    +hc: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, r: HX(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, h, Q, c))
    -> HX(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, h, Q, c2):
  match r:
    case (+C, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+T2, r4):
                  match r4:
                    case (+n2, r5):
                      match r5:
                        case (+base2, r6):
                          match r6:
                            case (+eof2, r7):
                              match r7:
                                case (+off, r8):
                                  match r8:
                                    case (+g, r9):
                                      match r9:
                                        case (+kv, r10):
                                          match r10:
                                            case (+e, r11):
                                              match r11:
                                                case (w, r12):
                                                  match r12:
                                                    case (+ho, r12b):
                                                      match r12b:
                                                        case (+na2, r13):
                                                          match r13:
                                                            case (hq, r14):
                                                              match hq:
                                                                case (+q, +eq):
                                                                  match r14:
                                                                    case (hqo, +hl):
                                                                      match hqo:
                                                                        case (+qo, +eqo):
                                                                          +hl2 = Nt.le.lt(RL29.lw(1n+f, o), Nat.add(c, RL29.lw(f2, o2)), 1n+Nat.add(c2, RL29.lw(f2, o2)), hl, ADDLE(c, c2, RL29.lw(f2, o2), hc))
                                                                          MKHX(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, h, Q, c2, C, f2, o2, T2, n2, base2, eof2, off, g, kv, e, w, ho, na2, q, eq, qo, eqo, hl2)
