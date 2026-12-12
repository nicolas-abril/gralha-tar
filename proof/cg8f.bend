# tar_entries, create half, gzip (bridge-gzo 16), step 8f: the gz-only
# states of tar cz's run and their steps. The real output out (last byte
# first) and S, the stream it is building: at a parts state
# SCParts{parts, k, sc, bx} (PI) rev_onto(out, the pending parts' bytes)
# == S; each step appends the next part (PQ), so S stays. With no parts
# left (PNL): KaTrailer appends the gzip trailer and goes to SCTrail (TI),
# whose step stops with out kept (EI; m_run keeps a stopped state, MRS);
# KaNext is the next batch's start (cg5c PSEED, in the run lemma). cb_first
# (a batch's end) lands in PI (CBF). The start: the header appended, at
# SCrHead (GH, START). F: the facts the run lemma keeps per state (the
# gz batch data), carried unchanged.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/gzip-frame/gzip.bend as Gz
import ./sk1.bend as SK1
import ./cg1.bend as CG1
import ./cg6.bend as CG6
import ./cg7.bend as CG7

# transport
def TRG(-A: Type, -x: A, -y: A, e: {x == y : A}, -P: A -> Type, p: P(x)) -> P(y):
  %e : P(_)
  p

# Output algebra
# --------------

def APL(xs: List<&2, U32>, -ys: List<&2, U32>) -> {List.append(&2, U32, xs, ys) == Lk.lapp(xs, ys) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{h, l}, List.append(&2, U32, t, ys), Lk.lapp(t, ys), APL(t, ys))

# rev_onto onto Y is rev_onto onto [] then Y
def ROL(xs: List<&2, U32>, +a: List<&2, U32>, +Y: List<&2, U32>) -> {Lk.rev_onto(xs, Lk.lapp(a, Y)) == Lk.lapp(Lk.rev_onto(xs, a), Y) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      ROL(t, Con{h, a}, Y)

# X appended to out (out last byte first), then read back onto Y
def RAP(+X: List<&2, U32>, +out: List<&2, U32>, -Y: List<&2, U32>)
    -> {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(X, []), out), Y) == Lk.rev_onto(out, Lk.lapp(X, Y)) : List<&2, U32>}:
  -L = List<&2, U32>
  Equal.trans(L, Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(X, []), out), Y), Lk.rev_onto(out, Lk.rev_onto(Lk.rev_onto(X, []), Y)), Lk.rev_onto(out, Lk.lapp(X, Y)),
    CG7.RAPP(Lk.rev_onto(X, []), out, Y),
    Equal.cong(L, L, z => Lk.rev_onto(out, z), Lk.rev_onto(Lk.rev_onto(X, []), Y), Lk.lapp(X, Y),
      Equal.trans(L, Lk.rev_onto(Lk.rev_onto(X, []), Y), List.append(&2, U32, X, Y), Lk.lapp(X, Y), CG7.RV(X, [], Y), APL(X, Y))))

# a sink's bytes appended: S kept
def SOUT(+t: Arr.D.BT, +cap: U32, +pos: U32, +out: List<&2, U32>, -Y: List<&2, U32>, +S: List<&2, U32>,
    +hS: {Lk.rev_onto(out, BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, Y)) == S : List<&2, U32>})
    -> {Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), []), out), Y) == S : List<&2, U32>}:
  -L = List<&2, U32>
  +X = BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, [])
  Equal.trans(L, Lk.rev_onto(List.append(&2, U32, Lk.rev_onto(X, []), out), Y), Lk.rev_onto(out, Lk.lapp(X, Y)), S,
    RAP(X, out, Y),
    Equal.trans(L, Lk.rev_onto(out, Lk.lapp(X, Y)), Lk.rev_onto(out, BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, Y)), S,
      Equal.cong(L, L, z => Lk.rev_onto(out, z), Lk.lapp(X, Y), BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, Y),
        Equal.sym(L, BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, Y), Lk.lapp(X, Y), Lk.so.split2(Words.Sink{Arr.AR.toArr(t), cap, pos}, [], Y))),
      hS))

# The append's answer
# -------------------

# a QAppend of a sink to standard output: its bytes go onto out
def WR(+t: Arr.D.BT, +cap: U32, +pos: U32, +nm: String, +hso: {String.eq(nm, "/dev/stdout") == True{} : Bool},
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_answer(Tar.QAppend{nm, Arr.AR.toArr(t), 0, pos}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
        == Tar.Mr{Tar.AArr{Arr.AR.toArr(t)}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), []), out), th, tr, ms, log}, False{}} : Tar.Mr}:
  -R = {Tar.Rb{Arr.AR.toArr(t), Lk.rev_onto(BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), [])} : Tar.Rb}
  Equal.trans(Tar.Mr, Tar.m_wr(String.eq(nm, "/dev/stdout"), True{}, Hs.utf8(nm), Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.OqM{}, ps, inp, out, th, tr, ms, log),
    Tar.m_wr(True{}, True{}, Hs.utf8(nm), Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.OqM{}, ps, inp, out, th, tr, ms, log),
    Tar.m_wr(True{}, True{}, Hs.utf8(nm), R, Tar.OqM{}, ps, inp, out, th, tr, ms, log),
    Equal.cong(Bool, Tar.Mr, b => Tar.m_wr(b, True{}, Hs.utf8(nm), Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), []}, 0), Tar.OqM{}, ps, inp, out, th, tr, ms, log), String.eq(nm, "/dev/stdout"), True{}, hso),
    Equal.cong(Tar.Rb, Tar.Mr, r => Tar.m_wr(True{}, True{}, Hs.utf8(nm), r, Tar.OqM{}, ps, inp, out, th, tr, ms, log), Tar.rb_go(U32.to_nat(pos), Tar.Rb{Arr.AR.toArr(t), []}, 0), R, SK1.SK.t(t, cap, pos, [])))

# The parts states
# ----------------

# the run's facts at a gz state (the run lemma's batch data), unchanged here
def FT() -> Type:
  Tar.Ka -> Tar.Sc -> Tar.Bx -> M.Ps -> List<&2, U32> -> U32 -> List<&2, Ft.Ev> -> List<&2, Fs.Mut> -> List<&2, Fs.Xe> -> Type

# SCParts{parts, k, sc, bx} after an append: out with the pending parts is S
def PI(-T: Tar.Mt, +S: List<&2, U32>, -F: FT()) -> Type:
  Sigma<&1, &1, List<&1, Words.Sink>, parts => Sigma<&1, &1, Tar.Ka, k => Sigma<&1, &1, Tar.Sc, sc => Sigma<&1, &1, Tar.Bx, bx => Sigma<&1, &1, Array<U32>, a =>
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, List<&2, U32>, out => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
  Sigma<&1, &1, {T == Tar.Mt{Tar.SCParts{parts, k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(out, Lk.catb(parts, [])) == S : List<&2, U32>}, _ =>
  Sigma<&1, &1, {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, _ =>
  F(k, sc, bx, ps, inp, th, tr, ms, log)>>>>>>>>>>>>>>>

# no parts left
def PNL(-T: Tar.Mt, +S: List<&2, U32>, -F: FT()) -> Type:
  Sigma<&1, &1, Tar.Ka, k => Sigma<&1, &1, Tar.Sc, sc => Sigma<&1, &1, Tar.Bx, bx => Sigma<&1, &1, Array<U32>, a =>
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, List<&2, U32>, out => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
  Sigma<&1, &1, {T == Tar.Mt{Tar.SCParts{[], k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(out, []) == S : List<&2, U32>}, _ =>
  Sigma<&1, &1, {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, _ =>
  F(k, sc, bx, ps, inp, th, tr, ms, log)>>>>>>>>>>>>>>

# one part appended, at its mirrored array
def PQ(+t: Arr.D.BT, +cap: U32, +pos: U32, tl: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, Lk.catb(tl, []))) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_turn(Tar.Go{Tar.QAppend{Tar.cr_out(bx), Arr.AR.toArr(t), 0, pos}, Tar.SCParts{tl, k, sc, bx}}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F):
  +o2 = List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), []), out)
  +ew = WR(t, cap, pos, Tar.cr_out(bx), hso, ps, inp, out, th, tr, ms, log)
  (tl, (k, (sc, (bx, (Arr.AR.toArr(t), (ps, (inp, (o2, (th, (tr, (ms, (log,
    (Equal.cong(Tar.Mr, Tar.Mt, r => Tar.Mt{Tar.SCParts{tl, k, sc, bx}, r}, Tar.m_answer(Tar.QAppend{Tar.cr_out(bx), Arr.AR.toArr(t), 0, pos}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
       Tar.Mr{Tar.AArr{Arr.AR.toArr(t)}, Tar.Mw{Tar.OqM{}, ps, inp, o2, th, tr, ms, log}, False{}}, ew),
    (SOUT(t, cap, pos, out, Lk.catb(tl, []), S, hS), (hso, f)))))))))))))))

# a part: its array mirrored
def PWR(-a: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +cap: U32, +pos: U32, tl: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, Lk.catb(Con{Words.Sink{a, cap, pos}, tl}, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_turn(Tar.cr_parts_next(Con{Words.Sink{a, cap, pos}, tl}, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F):
  match r:
    case (+t, +e):
      %e : PI(Tar.m_turn(Tar.cr_parts_next(Con{Words.Sink{_, cap, pos}, tl}, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F)
      PQ(t, cap, pos, tl, k, sc, bx, ps, inp, out, th, tr, ms, log, S, F,
        TRG(Array<U32>, a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e), z => {Lk.rev_onto(out, BL.sink_onto(Words.Sink{z, cap, pos}, Lk.catb(tl, []))) == S : List<&2, U32>}, hS), hso, f)

def PW(p: Words.Sink, tl: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, Lk.catb(Con{p, tl}, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_turn(Tar.cr_parts_next(Con{p, tl}, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F):
  match p:
    case Words.Sink{a, +cap, +pos}:
      PWR(a, SK1.MIR(a), cap, pos, tl, k, sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS, hso, f)

# the same at cb_first (a batch's end)
def PWFR(-a: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +cap: U32, +pos: U32, tl: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, Lk.catb(Con{Words.Sink{a, cap, pos}, tl}, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_turn(Tar.cb_first(Con{Words.Sink{a, cap, pos}, tl}, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F):
  match r:
    case (+t, +e):
      %e : PI(Tar.m_turn(Tar.cb_first(Con{Words.Sink{_, cap, pos}, tl}, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F)
      PQ(t, cap, pos, tl, k, sc, bx, ps, inp, out, th, tr, ms, log, S, F,
        TRG(Array<U32>, a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e), z => {Lk.rev_onto(out, BL.sink_onto(Words.Sink{z, cap, pos}, Lk.catb(tl, []))) == S : List<&2, U32>}, hS), hso, f)

def PWF(p: Words.Sink, tl: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, Lk.catb(Con{p, tl}, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_turn(Tar.cb_first(Con{p, tl}, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F):
  match p:
    case Words.Sink{a, +cap, +pos}:
      PWFR(a, SK1.MIR(a), cap, pos, tl, k, sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS, hso, f)

# a batch's parts out: the first appended (an empty write if none)
def CBF(parts: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, Lk.catb(parts, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_turn(Tar.cb_first(parts, k, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S, F):
  match parts:
    case Nil{}:
      +e0 = Equal.cong(Bool, Tar.Mr, b => Tar.m_wr(b, True{}, Hs.utf8(Tar.cr_out(bx)), Tar.rb_go(0n, Tar.Rb{Array.new(U32, 2n, 0), []}, 0), Tar.OqM{}, ps, inp, out, th, tr, ms, log), String.eq(Tar.cr_out(bx), "/dev/stdout"), True{}, hso)
      ([], (k, (sc, (bx, (Array.new(U32, 2n, 0), (ps, (inp, (out, (th, (tr, (ms, (log,
        (Equal.cong(Tar.Mr, Tar.Mt, r => Tar.Mt{Tar.SCParts{[], k, sc, bx}, r}, Tar.m_wr(String.eq(Tar.cr_out(bx), "/dev/stdout"), True{}, Hs.utf8(Tar.cr_out(bx)), Tar.rb_go(0n, Tar.Rb{Array.new(U32, 2n, 0), []}, 0), Tar.OqM{}, ps, inp, out, th, tr, ms, log),
           Tar.Mr{Tar.AArr{Array.new(U32, 2n, 0)}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}, e0),
        (hS, (hso, f)))))))))))))))
    case Con{p, tl}:
      PWF(p, tl, k, sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS, hso, f)

# a parts state's step: the next part appended (PI again), or none left
def PP(b: Bool, -T: Tar.Mt, +S: List<&2, U32>, -F: FT()) -> Type:
  match b:
    case True{}:
      PI(Tar.m_run(0n, T), S, F)
    case False{}:
      PNL(T, S, F)

# a part left: the step appends it
def PSC(p: Words.Sink, tl: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx, -a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    -T: Tar.Mt, +S: List<&2, U32>, -F: FT(),
    +e: {T == Tar.Mt{Tar.SCParts{Con{p, tl}, k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, Lk.catb(Con{p, tl}, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> PI(Tar.m_run(0n, T), S, F):
  %Equal.sym(Tar.Mt, T, Tar.Mt{Tar.SCParts{Con{p, tl}, k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}}, e) : PI(Tar.m_run(0n, _), S, F)
  PW(p, tl, k, sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS, hso, f)

def PS1(parts: List<&1, Words.Sink>, k: Tar.Ka, +sc: Tar.Sc, +bx: Tar.Bx, a: Array<U32>,
    +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    -T: Tar.Mt, +S: List<&2, U32>, -F: FT(),
    +e: {T == Tar.Mt{Tar.SCParts{parts, k, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, Lk.catb(parts, [])) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(k, sc, bx, ps, inp, th, tr, ms, log))
    -> Sigma<&1, &1, Bool, b => PP(b, T, S, F)>:
  match parts:
    case Nil{}:
      (False{}, (k, (sc, (bx, (a, (ps, (inp, (out, (th, (tr, (ms, (log, (e, (hS, (hso, f)))))))))))))))
    case Con{p, tl}:
      (True{}, PSC(p, tl, k, sc, bx, a, ps, inp, out, th, tr, ms, log, T, S, F, e, hS, hso, f))

# PI's step
def PSTEP(-T: Tar.Mt, +S: List<&2, U32>, -F: FT(), x: PI(T, S, F)) -> Sigma<&1, &1, Bool, b => PP(b, T, S, F)>:
  match x:
    case (parts, (k, (+sc, (+bx, (a, (+ps, (+inp, (+out, (+th, (+tr, (+ms, (+log, (+e, (+hS, (+hso, f))))))))))))))):
      PS1(parts, k, sc, bx, a, ps, inp, out, th, tr, ms, log, T, S, F, e, hS, hso, f)

# The trailer
# -----------

# SCTrail{bx} after the trailer's append: out is S
def TI(-T: Tar.Mt, +S: List<&2, U32>, -F: FT()) -> Type:
  Sigma<&1, &1, Tar.Sc, sc => Sigma<&1, &1, Tar.Bx, bx => Sigma<&1, &1, Array<U32>, a =>
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, List<&2, U32>, out => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
  Sigma<&1, &1, {T == Tar.Mt{Tar.SCTrail{bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(out, []) == S : List<&2, U32>}, _ =>
  F(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log)>>>>>>>>>>>>

# the trailer sink appended, at its mirrored array
def TQ(+t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>},
    +ht: {BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []) == CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx)) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log))
    -> TI(Tar.m_turn(Tar.Go{Tar.QAppend{Tar.cr_out(bx), Arr.AR.toArr(t), 0, pos}, Tar.SCTrail{bx}}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))), F):
  -L = List<&2, U32>
  +X = BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, [])
  +o2 = List.append(&2, U32, Lk.rev_onto(X, []), out)
  +ew = WR(t, cap, pos, Tar.cr_out(bx), hso, ps, inp, out, th, tr, ms, log)
  +el = Equal.trans(L, Lk.rev_onto(o2, []), Lk.rev_onto(out, Lk.lapp(X, [])), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))),
    RAP(X, out, []),
    Equal.trans(L, Lk.rev_onto(out, Lk.lapp(X, [])), Lk.rev_onto(out, X), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))),
      Equal.cong(L, L, z => Lk.rev_onto(out, z), Lk.lapp(X, []), X, Lk.lapp.nil(X)),
      Equal.trans(L, Lk.rev_onto(out, X), Lk.lapp(Lk.rev_onto(out, []), X), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))),
        ROL(out, [], X),
        Equal.trans(L, Lk.lapp(Lk.rev_onto(out, []), X), Lk.lapp(S, X), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))),
          Equal.cong(L, L, z => Lk.lapp(z, X), Lk.rev_onto(out, []), S, hS),
          Equal.cong(L, L, z => Lk.lapp(S, z), X, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx)), ht)))))
  (sc, (bx, (Arr.AR.toArr(t), (ps, (inp, (o2, (th, (tr, (ms, (log,
    (Equal.cong(Tar.Mr, Tar.Mt, r => Tar.Mt{Tar.SCTrail{bx}, r}, Tar.m_answer(Tar.QAppend{Tar.cr_out(bx), Arr.AR.toArr(t), 0, pos}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
       Tar.Mr{Tar.AArr{Arr.AR.toArr(t)}, Tar.Mw{Tar.OqM{}, ps, inp, o2, th, tr, ms, log}, False{}}, ew),
    (el, f))))))))))))

# cr_trailer at any sink whose bytes are the trailer's
def TWR(-a: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>},
    +ht: {BL.sink_onto(Words.Sink{a, cap, pos}, []) == CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx)) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log))
    -> TI(Tar.m_turn(Tar.cr_trailer(Words.Sink{a, cap, pos}, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))), F):
  match r:
    case (+t, +e):
      %e : TI(Tar.m_turn(Tar.cr_trailer(Words.Sink{_, cap, pos}, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))), F)
      TQ(t, cap, pos, sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS,
        TRG(Array<U32>, a, Arr.AR.toArr(t), Equal.sym(Array<U32>, Arr.AR.toArr(t), a, e), z => {BL.sink_onto(Words.Sink{z, cap, pos}, []) == CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx)) : List<&2, U32>}, ht), hso, f)

def TW(ob: Words.Sink, +sc: Tar.Sc, +bx: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, -F: FT(), +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>},
    +ht: {BL.sink_onto(ob, []) == CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx)) : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log))
    -> TI(Tar.m_turn(Tar.cr_trailer(ob, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))), F):
  match ob:
    case Words.Sink{a, +cap, +pos}:
      TWR(a, SK1.MIR(a), cap, pos, sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS, ht, hso, f)

# no parts left, KaTrailer: the trailer's step
def PTR(+sc: Tar.Sc, +bx: Tar.Bx, -a: Array<U32>, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    -T: Tar.Mt, +S: List<&2, U32>, -F: FT(),
    +e: {T == Tar.Mt{Tar.SCParts{[], Tar.KaTrailer{}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}} : Tar.Mt},
    +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>},
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}, f: F(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log))
    -> TI(Tar.m_run(0n, T), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))), F):
  %Equal.sym(Tar.Mt, T, Tar.Mt{Tar.SCParts{[], Tar.KaTrailer{}, sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}}, e) : TI(Tar.m_run(0n, _), Lk.lapp(S, CG1.trb(Tar.bx_crc(bx), Tar.bx_total(bx))), F)
  TW(Gz.trailer(Words.sink_new(), Tar.bx_crc(bx), Tar.bx_total(bx)), sc, bx, ps, inp, out, th, tr, ms, log, S, F, hS, {==}, hso, f)

# The end
# -------

# a stopped state, out kept (SEnd, or SDie if an error was reported)
def EI(-T: Tar.Mt, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, Tar.St, st => Sigma<&1, &1, Tar.Ans, an => Sigma<&1, &1, Tar.Oq, os =>
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, List<&2, U32>, out => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
  Sigma<&1, &1, {T == Tar.Mt{st, Tar.Mr{an, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, True{}}} : Tar.Mt}, _ =>
  {Lk.rev_onto(out, []) == S : List<&2, U32>}>>>>>>>>>>>

def FIN2(b: Bool, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>, +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>})
    -> EI(Tar.m_turn(Bool.pick(Tar.Go, b, Tar.Go{Tar.QExit{2, "tar: Exiting with failure status due to previous errors"}, Tar.SDie{}}, Tar.finish()), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S):
  match b:
    case True{}:
      (Tar.SDie{}, (Tar.AGo{}, (Tar.OqM{}, (ps, (inp, (out, (th, (tr, (ms, (log, ({==}, hS)))))))))))
    case False{}:
      (Tar.SEnd{}, (Tar.AGo{}, (Tar.OqM{}, (ps, (inp, (out, (th, (tr, (ms, (log, ({==}, hS)))))))))))

def FIN1(b: Bool, +bx: Tar.Bx, +hb: {Tar.bx_is_bad(bx) == b : Bool}, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>, +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>})
    -> EI(Tar.m_turn(Tar.cr_finish(bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S):
  %Equal.sym(Bool, Tar.bx_is_bad(bx), b, hb) : EI(Tar.m_turn(Bool.pick(Tar.Go, _, Tar.Go{Tar.QExit{2, "tar: Exiting with failure status due to previous errors"}, Tar.SDie{}}, Tar.finish()), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), S)
  FIN2(b, ps, inp, out, th, tr, ms, log, S, hS)

# SCTrail's step: the end
def TSTEP(-T: Tar.Mt, +S: List<&2, U32>, -F: FT(), x: TI(T, S, F)) -> EI(Tar.m_run(0n, T), S):
  match x:
    case (+sc, (+bx, (a, (+ps, (+inp, (+out, (+th, (+tr, (+ms, (+log, (+e, (+hS, f)))))))))))):
      %Equal.sym(Tar.Mt, T, Tar.Mt{Tar.SCTrail{bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, False{}}}, e) : EI(Tar.m_run(0n, _), S)
      FIN1(Tar.bx_is_bad(bx), bx, {==}, ps, inp, out, th, tr, ms, log, S, hS)

def MRS1(d: Nat, st: Tar.St, an: Tar.Ans, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +hS: {Lk.rev_onto(out, []) == S : List<&2, U32>}) -> EI(Tar.m_run(d, Tar.Mt{st, Tar.Mr{an, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, True{}}}), S):
  match d:
    case 0n:
      (st, (an, (os, (ps, (inp, (out, (th, (tr, (ms, (log, ({==}, hS)))))))))))
    case 1n+p:
      (st, (an, (os, (ps, (inp, (out, (th, (tr, (ms, (log, ({==}, hS)))))))))))

# m_run keeps a stopped state
def MRS(+d: Nat, -T: Tar.Mt, +S: List<&2, U32>, x: EI(T, S)) -> EI(Tar.m_run(d, T), S):
  match x:
    case (st, (an, (os, (+ps, (+inp, (+out, (+th, (+tr, (+ms, (+log, (+e, +hS))))))))))):
      %Equal.sym(Tar.Mt, T, Tar.Mt{st, Tar.Mr{an, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, True{}}}, e) : EI(Tar.m_run(d, _), S)
      MRS1(d, st, an, os, ps, inp, out, th, tr, ms, log, S, hS)

# The start
# ---------

# the header sink appended, at SCrHead
def GQ(+t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool})
    -> {Tar.m_turn(Tar.cr_gzhead(Words.Sink{Arr.AR.toArr(t), cap, pos}, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
        == Tar.Mt{Tar.SCrHead{sc, bx}, Tar.Mr{Tar.AArr{Arr.AR.toArr(t)}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), []), out), th, tr, ms, log}, False{}}} : Tar.Mt}:
  Equal.cong(Tar.Mr, Tar.Mt, r => Tar.Mt{Tar.SCrHead{sc, bx}, r}, Tar.m_answer(Tar.QAppend{Tar.cr_out(bx), Arr.AR.toArr(t), 0, pos}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}),
    Tar.Mr{Tar.AArr{Arr.AR.toArr(t)}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{Arr.AR.toArr(t), cap, pos}, []), []), out), th, tr, ms, log}, False{}},
    WR(t, cap, pos, Tar.cr_out(bx), hso, ps, inp, out, th, tr, ms, log))

# the sink's array
def sarr(ob: Words.Sink) -> Array<U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      a

def GHR(-a: Array<U32>, r: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool})
    -> {Tar.m_turn(Tar.cr_gzhead(Words.Sink{a, cap, pos}, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
        == Tar.Mt{Tar.SCrHead{sc, bx}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{a, cap, pos}, []), []), out), th, tr, ms, log}, False{}}} : Tar.Mt}:
  match r:
    case (+t, +e):
      %e : {Tar.m_turn(Tar.cr_gzhead(Words.Sink{_, cap, pos}, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
        == Tar.Mt{Tar.SCrHead{sc, bx}, Tar.Mr{Tar.AArr{_}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, Lk.rev_onto(BL.sink_onto(Words.Sink{_, cap, pos}, []), []), out), th, tr, ms, log}, False{}}} : Tar.Mt}
      GQ(t, cap, pos, sc, bx, ps, inp, out, th, tr, ms, log, hso)

# cr_gzhead at any sink: its bytes appended
def GH(ob: Words.Sink, +sc: Tar.Sc, +bx: Tar.Bx, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hso: {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool})
    -> {Tar.m_turn(Tar.cr_gzhead(ob, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})
        == Tar.Mt{Tar.SCrHead{sc, bx}, Tar.Mr{Tar.AArr{sarr(ob)}, Tar.Mw{Tar.OqM{}, ps, inp, List.append(&2, U32, Lk.rev_onto(BL.sink_onto(ob, []), []), out), th, tr, ms, log}, False{}}} : Tar.Mt}:
  match ob:
    case Words.Sink{a, +cap, +pos}:
      GHR(a, SK1.MIR(a), cap, pos, sc, bx, ps, inp, out, th, tr, ms, log, hso)

# the run's Bx at the start
def bz(+level: U32, +threads: U32) -> Tar.Bx:
  Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(True{}, level, threads, True{})}

# the header's output
def o0(+level: U32) -> List<&2, U32>:
  List.append(&2, U32, Lk.rev_onto(CG1.hdb(level), []), [])

# tar cz's first state: the header out, at SCrHead
def START(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32)
    -> Pair({CG6.T0(w, roots0, level, threads) == Tar.Mt{Tar.SCrHead{Tar.sc_new(roots0, U64.zero(), U64.zero()), bz(level, threads)},
               Tar.Mr{Tar.AArr{sarr(Gz.header(Words.sink_new(), level))}, Tar.Mw{Tar.OqM{}, M.Ps{w, []}, [], o0(level), threads, [], [], []}, False{}}} : Tar.Mt},
            {Lk.rev_onto(o0(level), []) == CG1.hdb(level) : List<&2, U32>}):
  -L = List<&2, U32>
  (GH(Gz.header(Words.sink_new(), level), Tar.sc_new(roots0, U64.zero(), U64.zero()), bz(level, threads), M.Ps{w, []}, [], [], threads, [], [], [], {==}),
   Equal.trans(L, Lk.rev_onto(o0(level), []), Lk.rev_onto([], Lk.lapp(CG1.hdb(level), [])), CG1.hdb(level), RAP(CG1.hdb(level), [], []), Lk.lapp.nil(CG1.hdb(level))))
