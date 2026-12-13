# bridge-real, layer 47: rl43's stdin refill at Go level with the oracle
# a parameter (bridge-list's request: tar t runs under OqY). m_other answers
# QFillIn from the model's input whatever the oracle, so the proofs are
# rl43's: GO_INq (definitional per f), STEP_INq (window toArr(ntv(d, ..)),
# d a parameter), STEP18q (tar's window). The window facts (INV_IN, EOF_IN,
# NW, rl45 WJ_IN/POS_IN) do not mention the oracle and apply as they are.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

def GO_INq(f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, -a: Array<U32>, +n: U32, +base: U64.U64, +eof: Bool, +path: String, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, a, Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, RL43.ssv(s, n)),
               Tar.wb_go(RL43.bsr(Tar.wcap(), inp, base, s, n), Tar.sl_loop(U32.to_nat(((RL43.kv(s, n) + 3 : U32) >> 2n : U32)), a, (RL43.ssv(s, n) >> 2n : U32), 0), RL43.kv(s, n)),
               Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  match f:
    case 0n:
      {==}
    case 1n+p:
      {==}

def STEP_INq(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h3: {Nat.is_lt(3n+d, 32n) == True{} : Bool}, +hc: {Nat.is_lt(U32.to_nat(Tar.wcap()), Lk.Bd(d)) == True{} : Bool},
    f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(d, T) == True{} : Bool}, +n: U32, +base: U64.U64, +eof: Bool, +path: String, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, RL43.ssv(s, n)), Arr.AR.toArr(RL43.ntv(d, Tar.wcap(), T, inp, base, s, n)),
               Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  +ea = RL42.ARR(d, hd, h2, h3, RL43.bsr(Tar.wcap(), inp, base, s, n), T, h, n, RL43.ssv(s, n), RL43.qv(s, n), RL42.SS_Q(s, n), RL42.SS_N(s, n), RL43.NBd(d, h2, Tar.wcap(), n, hN, hc), RL43.KGBd(d, h2, Tar.wcap(), inp, base, s, n, hN, hc))
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, RL43.ssv(s, n)), Tar.wb_go(RL43.bsr(Tar.wcap(), inp, base, s, n), Tar.sl_loop(U32.to_nat(((RL43.kv(s, n) + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (RL43.ssv(s, n) >> 2n : U32), 0), RL43.kv(s, n)),
      Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, RL43.ssv(s, n)), Arr.AR.toArr(RL43.ntv(d, Tar.wcap(), T, inp, base, s, n)),
      Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
    GO_INq(f, o, w, s, Arr.AR.toArr(T), n, base, eof, path, x, v, os, ps, inp, out, th, tr, ms, log),
    Equal.cong(Array<U32>, Tar.Mt, z => Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, RL43.ssv(s, n)), z,
      Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
      Tar.wb_go(RL43.bsr(Tar.wcap(), inp, base, s, n), Tar.sl_loop(U32.to_nat(((RL43.kv(s, n) + 3 : U32) >> 2n : U32)), Arr.AR.toArr(T), (RL43.ssv(s, n) >> 2n : U32), 0), RL43.kv(s, n)), Arr.AR.toArr(RL43.ntv(d, Tar.wcap(), T, inp, base, s, n)), ea))

def STEP18q(f: Nat, +o: U64.U64, -w: Tar.Want, +s: U32, +T: Arr.D.BT, +h: {Arr.AR.perf(18n, T) == True{} : Bool}, +n: U32, +base: U64.U64, +eof: Bool, +path: String, +x: Tar.Xs, +v: Bool,
    os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(f, o, Tar.refill(f, o, w, s, Arr.AR.toArr(T), Tar.CIn{n, base, eof, path}, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.w_shift(w, RL43.ssv(s, n)), Arr.AR.toArr(RL43.ntv(18n, Tar.wcap(), T, inp, base, s, n)),
               Tar.CIn{(RL43.kv(s, n) + RL43.gv(Tar.wcap(), inp, base, s, n) : U32), U64.add_u32(base, RL43.ssv(s, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, s, n), RL43.wv(Tar.wcap(), s, n)), path}}, x, v),
             Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  STEP_INq(18n, {==}, {==}, {==}, RL43.WB18(), f, o, w, s, T, h, n, base, eof, path, x, v, os, ps, inp, out, th, tr, ms, log, hN)
