# bridge-real, layer 33: RD_X's data phase, one write. A QWrite{fd, a, t,
# take} of the walk's window a = toArr(T) (sk1's tree view), answered by
# the model (OqM), on a descriptor open for writing: the model writes the
# bytes sk1 LA(T, take, t) (rb_go's bytes, SK1.RBG, reversed back: RV),
# answers AWr{a, 0}, and the SOArr state that sent it goes on with the
# walk: pl_go(f, o, AcWin{W, a, src}, x, v) (x_wrote's success).
#   FQW: fs_rq(QWrite{fd, toArr T, t, take}) == FqWrite{Ft.QWrite{fd, LA}, toArr T}
#   MQW: m_q of that write on Ps{w, fds} with fget(fds, fd) == FdOpen{i,
#     True, off} == Mr{AWr{a, 0}, Mw{OqM, write's state, .., Ev <> tr, ms,
#     log_write(log, ..)}, False}
#   DW1: the step: m_steps(1, m_turn(Go{QWrite{..}, SOArr{W, src, f, o, x,
#     v}}, Mw{OqM, Ps{w, fds}, ..})) == m_turn(pl_go(f, o, AcWin{W, a, src},
#     x, v), Mw{OqM, pr_ps(write(Ps{w, fds}, fd, LA)), ..}).
# (Consecutive writes then compose by rl3 WR2/WRITE_CHUNKS; rl25 REG_*
# finish the file.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/u64/u64.bend as U64

# a list reversed onto [] and back (em.bend's rv)
def RV(xs: List<&2, U32>, +a: List<&2, U32>) -> {List.reverse.go(&2, U32, Lk.rev_onto(xs, a), []) == List.reverse.go(&2, U32, a, xs) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      RV(t, Con{h, a})

def wb(+T: Arr.D.BT, +t: U32, +take: U32) -> List<&2, U32>:
  SK1.LA(T, U32.to_nat(take), U32.to_nat(t))

# the write request's model form
def FQW(+T: Arr.D.BT, +fd: U32, +t: U32, +take: U32,
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.fs_rq(Tar.QWrite{fd, Arr.AR.toArr(T), t, take}) == Tar.FqWrite{Ft.QWrite{U32.to_nat(fd), wb(T, t, take)}, Arr.AR.toArr(T)} : Tar.Fq}:
  -A = Arr.AR.toArr(T)
  +L = wb(T, t, take)
  +RO = Lk.rev_onto(L, [])
  +e1 = SK1.RBG(T, U32.to_nat(take), U32.to_nat(t), [], t, {==}, hb)
  +e2 = Equal.cong(Tar.Rb, Tar.Fq, r => Tar.fq_write(fd, r), Tar.rb_go(U32.to_nat(take), Tar.Rb{A, []}, t), Tar.Rb{A, RO}, e1)
  +e3 = Equal.cong(List<&2, U32>, Tar.Fq, z => Tar.FqWrite{Ft.QWrite{U32.to_nat(fd), z}, A}, List.reverse(&2, U32, RO), L, RV(L, []))
  Equal.trans(Tar.Fq, Tar.fq_write(fd, Tar.rb_go(U32.to_nat(take), Tar.Rb{A, []}, t)), Tar.fq_write(fd, Tar.Rb{A, RO}), Tar.FqWrite{Ft.QWrite{U32.to_nat(fd), L}, A}, e2, e3)

def mw2(+w: Fs.World, +fds: List<&2, M.Fd>, +fdn: Nat, +L: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqM{}, M.pr_ps(M.write(M.Ps{w, fds}, fdn, L)), inp, out, th, Ft.Ev{Ft.QWrite{fdn, L}, Ft.ARs{M.ROk{List.length(&2, U32, L)}}} <> tr, ms, Tar.log_write(log, Ft.QWrite{fdn, L})}

# the model's answer to a write on a descriptor open for writing
def MQW(-a: Array<U32>, +w: Fs.World, +fds: List<&2, M.Fd>, +fdn: Nat, +L: List<&2, U32>, +i: Nat, +off: Nat,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hf: {M.fget(fds, fdn) == M.FdOpen{i, True{}, off} : M.Fd})
    -> {Tar.m_q(Tar.FqWrite{Ft.QWrite{fdn, L}, a}, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log) == Tar.Mr{Tar.AWr{a, 0}, mw2(w, fds, fdn, L, inp, out, th, tr, ms, log), False{}} : Tar.Mr}:
  %Equal.sym(M.Fd, M.fget(fds, fdn), M.FdOpen{i, True{}, off}, hf) : {Tar.m_omw(Ft.ma_pr(M.wr_fd(_, M.Ps{w, fds}, fdn, L)), a, Ft.QWrite{fdn, L}, inp, out, th, tr, ms, log)
      == Tar.Mr{Tar.AWr{a, 0}, Tar.Mw{Tar.OqM{}, M.pr_ps(M.wr_fd(_, M.Ps{w, fds}, fdn, L)), inp, out, th, Ft.Ev{Ft.QWrite{fdn, L}, Ft.ARs{M.ROk{List.length(&2, U32, L)}}} <> tr, ms, Tar.log_write(log, Ft.QWrite{fdn, L})}, False{}} : Tar.Mr}
  {==}

# one write step of the walk's data phase
def DW1(+T: Arr.D.BT, +fd: U32, +t: U32, +take: U32, -W: Tar.Want, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool,
    +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +off: Nat,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, off} : M.Fd},
    +hb: {Nat.is_lt(Nat.add(U32.to_nat(t), U32.to_nat(take)), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.Go{Tar.QWrite{fd, Arr.AR.toArr(T), t, take}, Tar.SOArr{W, src, f, o, x, v}}, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, Arr.AR.toArr(T), src}, x, v), mw2(w, fds, U32.to_nat(fd), wb(T, t, take), inp, out, th, tr, ms, log)) : Tar.Mt}:
  -A = Arr.AR.toArr(T)
  +fdn = U32.to_nat(fd)
  +L = wb(T, t, take)
  +e1 = Equal.cong(Tar.Fq, Tar.Mt, z => Tar.m_steps(1n, Tar.Mt{Tar.SOArr{W, src, f, o, x, v}, Tar.m_q(z, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}),
    Tar.fs_rq(Tar.QWrite{fd, A, t, take}), Tar.FqWrite{Ft.QWrite{fdn, L}, A}, FQW(T, fd, t, take, hb))
  +e2 = Equal.cong(Tar.Mr, Tar.Mt, z => Tar.m_steps(1n, Tar.Mt{Tar.SOArr{W, src, f, o, x, v}, z}),
    Tar.m_q(Tar.FqWrite{Ft.QWrite{fdn, L}, A}, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log), Tar.Mr{Tar.AWr{A, 0}, mw2(w, fds, fdn, L, inp, out, th, tr, ms, log), False{}},
    MQW(A, w, fds, fdn, L, i, off, inp, out, th, tr, ms, log, hf))
  Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.Mt{Tar.SOArr{W, src, f, o, x, v}, Tar.m_q(Tar.fs_rq(Tar.QWrite{fd, A, t, take}), Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}),
    Tar.m_steps(1n, Tar.Mt{Tar.SOArr{W, src, f, o, x, v}, Tar.m_q(Tar.FqWrite{Ft.QWrite{fdn, L}, A}, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}),
    Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{W, A, src}, x, v), mw2(w, fds, fdn, L, inp, out, th, tr, ms, log)), e1, e2)
