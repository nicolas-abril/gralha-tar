# bridge-cli 12, FTAIL part 2: the file run's tail, plain. FAPP: a batch
# appended to the archive file F (not the standard output) by the file
# run's Mw (cl18 MWF): the out list gains the batch's read (cl18 EW).
# HAPP(mf, Fo): that fact for any Mw family mf (o, the bytes so far, last
# first). SIM0: the tail pair at fuel 0 (the batch goes out as it is,
# then a fresh batch takes the end's 1024 zero bytes), to cr_finish.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./cl11.bend as C11
import ./cl18.bend as C18
import ./cl21.bend as C21

def rbo(r: Tar.Rb) -> List<&2, U32>:
  match r:
    case Tar.Rb{a, o}:
      o

def rba(r: Tar.Rb) -> Array<U32>:
  match r:
    case Tar.Rb{a, o}:
      a

# the append's read of k bytes of A
def RB(+k: U32, A: Array<U32>) -> Tar.Rb:
  Tar.rb_go(U32.to_nat(k), Tar.Rb{A, []}, 0)

def FAPPR(R: Tar.Rb, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +Fu: String, +m0: Fs.Meta, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hc: {M.cname_ok(Fu) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), Fu)) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> {Tar.m_wr(False{}, True{}, Fu, R, Tar.OqM{}, M.Ps{C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Fu, m0, List.reverse(&2, U32, out)), fds}, inp, [], th, tr, ms, log)
        == Tar.Mr{Tar.AArr{rba(R)}, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Fu, m0, fds, inp, List.append(&2, U32, rbo(R), out), th, tr, ms, log), False{}} : Tar.Mr}:
  match R:
    case Tar.Rb{a, +o}:
      -W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
      Equal.cong(Fs.World, Tar.Mr, x => Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, M.Ps{x, fds}, inp, [], th, tr, ms, log}, False{}},
        Tar.wput(C11.W1(W, Fu, m0, List.reverse(&2, U32, out)), Fu, List.reverse(&2, U32, o), True{}), C11.W1(W, Fu, m0, List.reverse(&2, U32, List.append(&2, U32, o, out))),
        Equal.sym(Fs.World, C11.W1(W, Fu, m0, List.reverse(&2, U32, List.append(&2, U32, o, out))), Tar.wput(C11.W1(W, Fu, m0, List.reverse(&2, U32, out)), Fu, List.reverse(&2, U32, o), True{}),
          C18.EW(ns, wr, wc, us, gs, eu, eg, um, nw, Fu, m0, out, o, hc, hf, hd)))

# the file run's append of A[0..k]
def FAPP(+n: String, A: Array<U32>, +k: U32, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +m0: Fs.Meta, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hs: {String.eq(n, "/dev/stdout") == False{} : Bool}, +hc: {M.cname_ok(Hs.utf8(n)) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), Hs.utf8(n))) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> {Tar.m_answer(Tar.QAppend{n, A, 0, k}, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Hs.utf8(n), m0, fds, inp, out, th, tr, ms, log))
        == Tar.Mr{Tar.AArr{rba(RB(k, A))}, C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Hs.utf8(n), m0, fds, inp, List.append(&2, U32, rbo(RB(k, A)), out), th, tr, ms, log), False{}} : Tar.Mr}:
  -W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
  %Equal.sym(Bool, String.eq(n, "/dev/stdout"), False{}, hs) : {Tar.m_wr(_, True{}, Hs.utf8(n), RB(k, A), Tar.OqM{}, M.Ps{C11.W1(W, Hs.utf8(n), m0, List.reverse(&2, U32, out)), fds}, inp, [], th, tr, ms, log) == Tar.Mr{Tar.AArr{rba(RB(k, A))}, C18.MWF(W, Hs.utf8(n), m0, fds, inp, List.append(&2, U32, rbo(RB(k, A)), out), th, tr, ms, log), False{}} : Tar.Mr}
  FAPPR(RB(k, A), ns, wr, wc, us, gs, eu, eg, um, nw, Hs.utf8(n), m0, fds, inp, out, th, tr, ms, log, hc, hf, hd)

# HAPP: the append fact for a Mw family
def HAPP(mf: List<&2, U32> -> Tar.Mw, +Fo: String) -> Type:
  @A: Array<U32> -> @+k: U32 -> @+o: List<&2, U32> ->
  {Tar.m_answer(Tar.QAppend{Fo, A, 0, k}, mf(o)) == Tar.Mr{Tar.AArr{rba(RB(k, A))}, mf(List.append(&2, U32, rbo(RB(k, A)), o)), False{}} : Tar.Mr}

# the file run's Mw family has it
def HAPPF(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +n: String, +m0: Fs.Meta, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hs: {String.eq(n, "/dev/stdout") == False{} : Bool}, +hc: {M.cname_ok(Hs.utf8(n)) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), Hs.utf8(n))) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> HAPP(o => C18.MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Hs.utf8(n), m0, fds, inp, o, th, tr, ms, log), n):
  A => k => o => FAPP(n, A, k, ns, wr, wc, us, gs, eu, eg, um, nw, m0, fds, inp, o, th, tr, ms, log, hs, hc, hf, hd)

# The tail run
# ------------

# the file run's batch settings (plain, out Fo)
def BF(+dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool) -> Tar.Bx:
  Tar.Bx{dd, cc, tt, bb, bad, Tar.Cfg{False{}, v, Fo, l, dp, cp, pl, ch}}

# the fresh batch
def NB(+dp: U32) -> Array<U32>:
  Array.new(U32, U32.to_nat(dp), 0)

# the bytes out: the batch's first p1, then n2 of a fresh batch
def YO(A: Array<U32>, +dp: U32, +p1: U32, +n2: U32, +o: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, rbo(RB(n2, NB(dp))), List.append(&2, U32, rbo(RB(p1, A)), o))

# what the tail run reaches: cr_finish of a batch state with the same bad flag
def SR(mf: List<&2, U32> -> Tar.Mw, S0: Tar.Mt, +bad: Bool, A: Array<U32>, +dp: U32, +pos: U32, +L: U32, +o: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, c => Sigma<&1, &1, U32, p1 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, Tar.Bx, B2 => Sigma<&1, &1, Nat, k1 =>
  Sigma<&1, &1, {Tar.bx_is_bad(B2) == bad : Bool}, _ =>
  Sigma<&1, &1, {Tar.m_steps(c, S0) == Tar.m_turn(Tar.cr_finish(B2), mf(YO(A, dp, p1, n2, o))) : Tar.Mt}, _ =>
  Sigma<&1, &1, {U32.to_nat(p1) == Nat.add(k1, U32.to_nat(pos)) : Nat}, _ =>
  Sigma<&1, &1, {Nat.add(k1, U32.to_nat(n2)) == U32.to_nat(1024) : Nat}, _ =>
  {Nat.is_lt(U32.to_nat(p1), 1n+U32.to_nat(L)) == True{} : Bool}>>>>>>>>>

# fuel 0: the batch out as it is, then the 1024 zeros in a fresh batch
def SIM0E(mf: List<&2, U32> -> Tar.Mw, +dd: U32, +cc: U32, +tt: U32, +bb: U64.U64, +bad: Bool, +v: Bool, +Fo: String, +l: U32, +dp: U32, +cp: U32, +pl: U32, +ch: Bool, ha1: HAPP(mf, Fo), ha2: HAPP(mf, Fo),
    +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +o: List<&2, U32>,
    +h0: {U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)) == True{} : Bool}, +h1: {U32.is_lt(1024, (dd + pl : U32)) == True{} : Bool})
    -> {Tar.m_steps(2n, Tar.m_turn(Tar.cf_end(Tar.cf_go(0n, True{}, Tar.CsZero{1024}, Words.Sink{Arr.AR.toArr(t), cap, pos}, (dd + pl : U32)), sc, BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)), mf(o)))
        == Tar.m_turn(Tar.cr_finish(Tar.bx_after(Tar.bx_after(BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch), cc, pos), cc, 1024)), mf(YO(Arr.AR.toArr(t), dp, pos, 1024, o))) : Tar.Mt}:
  -B = BF(dd, cc, tt, bb, bad, v, Fo, l, dp, cp, pl, ch)
  -B1 = Tar.bx_after(B, cc, pos)
  -B2 = Tar.bx_after(B1, cc, 1024)
  +o1 = List.append(&2, U32, rbo(RB(pos, Arr.AR.toArr(t))), o)
  +o2 = YO(Arr.AR.toArr(t), dp, pos, 1024, o)
  -st1 = {Tar.SCPlain{Tar.CsZero{1024}, False{}, sc, B1} : Tar.St}
  -st2 = {Tar.SCPlain{Tar.CsDone{}, True{}, sc, B2} : Tar.St}
  +e1 = Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(2n, Tar.Mt{st1, r}), Tar.m_answer(Tar.QAppend{Fo, Arr.AR.toArr(t), 0, pos}, mf(o)), Tar.Mr{Tar.AArr{rba(RB(pos, Arr.AR.toArr(t)))}, mf(o1), False{}}, ha1(Arr.AR.toArr(t), pos, o))
  +e2 = Equal.cong(Tar.Mr, Tar.Mt, r => Tar.m_steps(1n, Tar.Mt{st2, r}), Tar.m_answer(Tar.QAppend{Fo, NB(dp), 0, 1024}, mf(o1)), Tar.Mr{Tar.AArr{rba(RB(1024, NB(dp)))}, mf(o2), False{}}, ha2(NB(dp), 1024, o1))
  -M0 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(Tar.cf_go(16384n, True{}, Tar.CsZero{1024}, Words.Sink{NB(dp), cp, 0}, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  +eM = Equal.cong(Bool, Tar.Mt, c => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(Tar.cf_go(16383n, U32.is_lt((0 + Tar.pick(c, 1024, ((dd + pl : U32) - 0 : U32)) : U32), (dd + pl : U32)), Bool.pick(Tar.Cs, U32.is_eq((1024 - Tar.pick(c, 1024, ((dd + pl : U32) - 0 : U32)) : U32), 0), Tar.CsDone{}, Tar.CsZero{(1024 - Tar.pick(c, 1024, ((dd + pl : U32) - 0 : U32)) : U32)}), Words.Sink{NB(dp), cp, (0 + Tar.pick(c, 1024, ((dd + pl : U32) - 0 : U32)) : U32)}, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))), U32.is_lt(1024, ((dd + pl : U32) - 0 : U32)), True{}, h0)
  -M1 = {Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(Tar.cf_go(16383n, U32.is_lt(1024, (dd + pl : U32)), Tar.CsDone{}, Words.Sink{NB(dp), cp, 1024}, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))) : Tar.Mt}
  +eM2 = Equal.cong(Bool, Tar.Mt, m => Tar.m_steps(1n, Tar.m_turn(Tar.cf_next(Tar.cf_go(16383n, m, Tar.CsDone{}, Words.Sink{NB(dp), cp, 1024}, (dd + pl : U32)), sc, B1, Tar.sc_done(sc)), mf(o1))), U32.is_lt(1024, (dd + pl : U32)), True{}, h1)
  Equal.trans(Tar.Mt, Tar.m_steps(2n, Tar.Mt{st1, Tar.m_answer(Tar.QAppend{Fo, Arr.AR.toArr(t), 0, pos}, mf(o))}), Tar.m_steps(2n, Tar.Mt{st1, Tar.Mr{Tar.AArr{rba(RB(pos, Arr.AR.toArr(t)))}, mf(o1), False{}}}), Tar.m_turn(Tar.cr_finish(B2), mf(o2)),
    e1,
    Equal.trans(Tar.Mt, M0, M1, Tar.m_turn(Tar.cr_finish(B2), mf(o2)),
      eM, Equal.trans(Tar.Mt, M1, Tar.m_steps(1n, Tar.Mt{st2, Tar.m_answer(Tar.QAppend{Fo, NB(dp), 0, 1024}, mf(o1))}), Tar.m_turn(Tar.cr_finish(B2), mf(o2)), eM2, e2)))
