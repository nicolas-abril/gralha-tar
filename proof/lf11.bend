# tar t of an archive FILE, part 11: ls11's end at run level under OqY
# over the file's windows CFile{n, base, sz, ip} (made by x6's mk_lf11.py):
# END0F (xf26's, copied), END / ENDT / ENDR.a / ENDR as ls11's; FIN0, STT,
# STOPE, END.a are ls11's.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl28.bend as RL28
import ./ce3.bend as CE3
import ./ls6.bend as L6
import ./ls11.bend as L11
import ./xf4.bend as XF4
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64


# at WEnd over a file the walk ends: x_fin (xf26 END0F, copied)
def END0F.e(+f: Nat, +o: U64.U64, e: Bool, -a: Array<U32>, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(f, o, Tar.end_go(e, a, Tar.CFile{n, base, sz, ip}, f, o, x, v), x, v), mw) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcGo{Tar.x_fin(x, "", f, o)}, x, v), mw) : Tar.Mt}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def END0F(f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), mw) == Tar.m_turn(Tar.x_fin(x, "", f, o), mw) : Tar.Mt}:
  match f:
    case 0n:
      END0F.e(0n, o, XF4.eof(sz, base, n), Arr.AR.toArr(T), n, base, sz, ip, x, v, mw)
    case 1n+q:
      END0F.e(1n+q, o, XF4.eof(sz, base, n), Arr.AR.toArr(T), n, base, sz, ip, x, v, mw)

# the look at WEnd at fuel 1 + f: the run stops, the Mw kept
def END(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>})
    -> L11.STT(k, ps, inp, out, th, tr, ms, log, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))):
  L11.END.a(Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
    Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), k, ps, inp, out, th, tr, ms, log,
    Equal.trans(Tar.Mt, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.x_fin(x, "", f, o), CE3.mwy(k, ps, inp, out, th, tr, ms, log)), Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
      END0F(f, o, T, n, base, sz, ip, x, False{}, CE3.mwy(k, ps, inp, out, th, tr, ms, log)), L11.FIN0(x, f, o, CE3.mwy(k, ps, inp, out, th, tr, ms, log), hx)),
    L11.STOPE(Tar.xs_is_bad(Tar.xs_no_defer(x)), k, ps, inp, out, th, tr, ms, log))

# from any fuel: ready first (ls6 READY_Y), then END
def ENDT(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, c => L11.STT(k, ps, inp, out, th, tr, ms, log, Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))))>

def ENDR.a(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>},
    r: L6.RDY_Y(f, o, Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}, x, False{}, k, ps, inp, out, th, tr, ms, log))
    -> ENDT(f, o, T, n, base, sz, ip, x, k, ps, inp, out, th, tr, ms, log):
  match r:
    case (+c, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e, +b):
                  (c, L11.END.a(Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log))),
                    Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, False{}), CE3.mwy(k, ps, inp, out, th, tr, ms, log)),
                    k, ps, inp, out, th, tr, ms, log, e, END(f2, o2, T, n, base, sz, ip, x, k, ps, inp, out, th, tr, ms, log, hx)))

def ENDR(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs,
    +k: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>}, +hz: {RL28.kz(f, o) == False{} : Bool})
    -> ENDT(f, o, T, n, base, sz, ip, x, k, ps, inp, out, th, tr, ms, log):
  ENDR.a(f, o, T, n, base, sz, ip, x, k, ps, inp, out, th, tr, ms, log, hx, L6.READY_Y(f, o, Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}, x, False{}, k, ps, inp, out, th, tr, ms, log, hz))
