# tar t (run_list), part 11: the archive's end at run level under OqY
# (stdin). At the look at WEnd{} (hd_live of a header read with end True:
# the zero block, or fewer than 512 bytes left at the input's end), with no
# directory deferred (xs_take_defer(x) == []), the walk ends at x_fin ->
# x_end: QDone (finish) or, x bad, QExit{2, ..}; the run stops there with
# its Mw (so the log) untouched.
#   END0: the look at fuel 1 + f is x_fin(x, "", f, o) (eof or not).
#   FIN0: x_fin with nothing deferred is x_end(True, bad(x), "").
#   STOPE: x_end's request stops the run, the Mw kept.
#   ENDR: from any fuel f with kz(f, o) false (ls6 READY_Y first), c steps
#         reach a stopped Mt{st, Mr{AGo, mwy(k, ..), True}}.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl28.bend as RL28
import ./ce3.bend as CE3
import ./ls6.bend as L6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def END0.e(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, eof: Bool, +ip: String, +x: Tar.Xs, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(f, o, Tar.end_go(eof, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}, f, o, x, False{}), x, False{}), mw) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcGo{Tar.x_fin(x, "", f, o)}, x, False{}), mw) : Tar.Mt}:
  match eof:
    case True{}:
      {==}
    case False{}:
      {==}

def END0(f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), mw) == Tar.m_turn(Tar.x_fin(x, "", f, o), mw) : Tar.Mt}:
  match f:
    case 0n:
      END0.e(0n, o, T, n, base, eof, ip, x, mw)
    case 1n+q:
      END0.e(1n+q, o, T, n, base, eof, ip, x, mw)

def FIN0(+x: Tar.Xs, +f: Nat, +o: U64.U64, -mw: Tar.Mw, +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>})
    -> {Tar.m_turn(Tar.x_fin(x, "", f, o), mw) == Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), mw) : Tar.Mt}:
  %Equal.sym(List<&2, Tar.Dm>, Tar.xs_take_defer(x), [], hx) : {Tar.m_turn(Tar.x_fin_next(_, Tar.xs_no_defer(x), "", f, o), mw) == Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), mw) : Tar.Mt}
  {==}

def STT(+k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, -t: Tar.Mt) -> Type:
  Sigma<&1, &1, Tar.St, st => {t == Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k, ps, inp, out, th, tr, ms, log), True{}}} : Tar.Mt}>

def STOPE(b: Bool, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> STT(k, ps, inp, out, th, tr, ms, log, Tar.m_turn(Tar.x_end(True{}, b, ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log))):
  match b:
    case True{}:
      (Tar.SDie{}, {==})
    case False{}:
      (Tar.SEnd{}, {==})

def END.a(-t: Tar.Mt, -u: Tar.Mt, +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +e: {t == u : Tar.Mt}, s: STT(k, ps, inp, out, th, tr, ms, log, u)) -> STT(k, ps, inp, out, th, tr, ms, log, t):
  match s:
    case (st, +e2):
      (st, Equal.trans(Tar.Mt, t, u, Tar.Mt{st, Tar.Mr{Tar.AGo{}, CE3.mwy(k, ps, inp, out, th, tr, ms, log), True{}}}, e, e2))

# the look at WEnd at fuel 1 + f: the run stops, the Mw kept
def END(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>})
    -> STT(k, ps, inp, out, th, tr, ms, log, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))):
  END.a(Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
    Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), k, ps, inp, out, th, tr, ms, log,
    Equal.trans(Tar.Mt, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.x_fin(x, "", f, o), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
      END0(f, o, T, n, base, eof, ip, x, CE3.mwy(k, ps, inp, out, th, tr, ms, log)), FIN0(x, f, o, CE3.mwy(k, ps, inp, out, th, tr, ms, log), hx)),
    STOPE(Tar.xs_is_bad(Tar.xs_no_defer(x)), k, ps, inp, out, th, tr, ms, log))

# from any fuel: ready first (ls6 READY_Y), then END
def ENDT(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, c => STT(k, ps, inp, out, th, tr, ms, log, Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))))>

def ENDR.a(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>},
    r: L6.RDY_Y(f, o, Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}, x, False{}, k, ps, inp, out, th, tr, ms, log))
    -> ENDT(f, o, T, n, base, eof, ip, x, k, ps, inp, out, th, tr, ms, log):
  match r:
    case (+c, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +b):
                  (c, END.a(Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
                    k, ps, inp, out, th, tr, ms, log, e, END(f2, o2, T, n, base, eof, ip, x, k, ps, inp, out, th, tr, ms, log, hx)))

def ENDR(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>}, +hz: {RL28.kz(f, o) == False{} : Bool})
    -> ENDT(f, o, T, n, base, eof, ip, x, k, ps, inp, out, th, tr, ms, log):
  ENDR.a(f, o, T, n, base, eof, ip, x, k, ps, inp, out, th, tr, ms, log, hx, L6.READY_Y(f, o, Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}, x, False{}, k, ps, inp, out, th, tr, ms, log, hz))
