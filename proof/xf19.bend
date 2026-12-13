# tar x of a gzip'd archive FILE (bridge-xfile 5), part 4: the source's
# moves at run level, for any oracle (QFill goes to m_other).
#   FILLZ: a fill request of the gzip source over the file path (not
#     "/dev/stdin": rd_step's gz_fill asks QFill, not QFillIn), answered by
#     the model from the file's bytes B (hF), is xf17's ffile: the reader
#     goes on with gz_fed(wb_go(fill(B, off, k), a, start), start, k, gs)
#     one walk fuel unit later (xf18 FQF steps FQ over it).
#   RDW: a window request is the walk's look at it over CGz (the walk's
#     refill on CGz is core's AcRd{w_shift, gz_next(a, gs, drop_for), path}:
#     xf18 FQW).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/gzip-frame/sched.bend as Sc
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the file's fill, one model step
def FILLZ(p: Nat, +o: U64.U64, -w: Tar.Want, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +path: String, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hn: {String.eq(path, "/dev/stdin") == False{} : Bool},
    +B: List<&2, U32>, +hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(path)) == Some{B} : Maybe<&2, List<&2, U32>>})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcRd{w, Rr.GFill{a, off, start, k, gs}, path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  match p:
    case 0n:
      +e1 = Equal.cong(Bool, Tar.Mt, b => Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(b, w, a, off, start, k, gs, path, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), String.eq(path, "/dev/stdin"), False{}, hn)
      +e3 = Equal.cong(Maybe<&2, List<&2, U32>>, Tar.Mt, m => Tar.m_turn(Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, Tar.mbytes(m), U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, gs), path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.wfile(M.ps_w(ps), Hs.utf8(path)), Some{B}, hF)
      Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(String.eq(path, "/dev/stdin"), w, a, off, start, k, gs, path, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
        Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.gz_fill(False{}, w, a, off, start, k, gs, path, 0n, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
        Tar.m_turn(Tar.pl_go(0n, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
        e1, e3)

    case 1n+q:
      +e1 = Equal.cong(Bool, Tar.Mt, b => Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(b, w, a, off, start, k, gs, path, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})), String.eq(path, "/dev/stdin"), False{}, hn)
      +e3 = Equal.cong(Maybe<&2, List<&2, U32>>, Tar.Mt, m => Tar.m_turn(Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(List.take(&2, U32, List.drop(&2, U32, Tar.mbytes(m), U64.to_nat(off)), U32.to_nat(k)), a, start), start, k, gs), path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), Tar.wfile(M.ps_w(ps), Hs.utf8(path)), Some{B}, hF)
      Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(String.eq(path, "/dev/stdin"), w, a, off, start, k, gs, path, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
        Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+q, o, Tar.gz_fill(False{}, w, a, off, start, k, gs, path, 1n+q, o, x, v), x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
        Tar.m_turn(Tar.pl_go(1n+q, o, Tar.AcRd{w, Tar.gz_fed(Tar.wb_go(Sc.fill(B, off, k), a, start), start, k, gs), path}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
        e1, e3)

# Exported: a window request is the look at the window over CGz
def RDW(+p: Nat, +o: U64.U64, -w: Tar.Want, -a: Array<U32>, +n: U32, -eof: Bool, -gs: Rr.Gs, +path: String, +x: Tar.Xs, +v: Bool)
    -> {Tar.pl_go(1n+p, o, Tar.AcRd{w, Rr.GWin{a, n, eof, gs}, path}, x, v) == Tar.pl_go(p, o, Tar.AcWin{w, a, Tar.CGz{gs, n, eof, path}}, x, v) : Tar.Go}:
  {==}
