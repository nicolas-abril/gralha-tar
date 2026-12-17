# tar_safe on the real machine, layer 23: the run and the law.
# ONE: a fine run (sx12.ui: the model answers, its descriptors the
# replay's, its state holding sx11.nxg over the replay of its trace from
# w0) that has not stopped takes a step (sx22.STEP) and its turn (sx13.TG)
# and stays fine. RUN: fine for 2^d steps (sx7's doubling). SAFE:
# Laws.tar_safe, at the depth Tar.xdepth_in(bytes) the model's run takes
# (bytes unknown: the depth stays stuck), from sx13.START and sx13.FINB.
import Base
import ../fs.bend as Fs
import ../fst.bend as T
import ../core.bend as Tar
import ../world.bend as Wo
import ./sx2.bend as X
import ./sx12.bend as X12
import ./sx13.bend as X13
import ./sx22.bend as X22

# one step of a fine run that has not stopped
def ONE(+w0: Fs.World, st: Tar.St, ans: Tar.Ans, mw: Tar.Mw, h: X12.uir(w0, st, Tar.Mr{ans, mw, False{}}))
    -> X13.MP(w0, Tar.m_run(0n, Tar.Mt{st, Tar.Mr{ans, mw, False{}}})):
  match mw:
    case Tar.Mw{os, +ps, inp, out, th, +tr, ms, log}:
      match h:
        case (+ho, q):
          match q:
            case (hm, hn):
              X13.TG(Tar.step(st, ans), T.xrun(tr, w0), X22.STEP(st, T.xrun(tr, w0), ans, hn), Tar.Mw{os, ps, inp, out, th, tr, ms, log}, w0, ho, {==}, hm)

def RUN.b(+w0: Fs.World, +p: Nat, -T0: Tar.Mt, c: X13.MP(w0, Tar.m_run(p, T0)), k: @y: Tar.Mt -> X12.ui(w0, y) -> X13.MP(w0, Tar.m_run(p, y)))
    -> X13.MP(w0, Tar.m_run(p, Tar.m_run(p, T0))):
  match c:
    case (y, q):
      match q:
        case (e, hy):
          %Equal.sym(Tar.Mt, Tar.m_run(p, T0), y, e) : X13.MP(w0, Tar.m_run(p, _))
          k(y, hy)

# a fine run stays fine for 2^d steps
def RUN(+w0: Fs.World, +d: Nat, t: Tar.Mt, h: X12.ui(w0, t)) -> X13.MP(w0, Tar.m_run(d, t)):
  match d, t:
    case 0n, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}:
      (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, h))
    case 0n, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}:
      ONE(w0, st, ans, mw, h)
    case 1n+p, Tar.Mt{st, Tar.Mr{ans, mw, True{}}}:
      (Tar.Mt{st, Tar.Mr{ans, mw, True{}}}, ({==}, h))
    case 1n+(+p), Tar.Mt{st, Tar.Mr{ans, mw, False{}}}:
      RUN.b(w0, p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, RUN(w0, p, Tar.Mt{st, Tar.Mr{ans, mw, False{}}}, h), y => hy => RUN(w0, p, y, hy))

def SAFE.b(+w0: Fs.World, +d: Nat, -t0: Tar.Mt, c: X13.MP(w0, t0)) -> {T.all_inside(T.xr_ms(T.xrun(Tar.mt_tr(Tar.m_run(d, t0)), w0))) == True{} : Bool}:
  match c:
    case (y, q):
      match q:
        case (e, hy):
          %Equal.sym(Tar.Mt, t0, y, e) : {T.all_inside(T.xr_ms(T.xrun(Tar.mt_tr(Tar.m_run(d, _)), w0))) == True{} : Bool}
          X13.FINB(w0, Tar.m_run(d, y), RUN(w0, d, y, hy))

# Laws.tar_safe: every change tar x makes on the model is inside
def SAFE(+bytes: List<&2, U32>, +gz: Bool, +file: String, +threads: U32, +w: Fs.World) -> {Wo.all_inside(Tar.extract_muts(bytes, gz, file, threads, w)) == True{} : Bool}:
  SAFE.b(w, Tar.xdepth_in(bytes), Tar.m_turn(Tar.Go{Tar.QWho{}, Tar.SXWho{gz, False{}, file}}, Tar.mw_new(Tar.OqM{}, w, bytes, threads)), X13.START(bytes, gz, file, threads, w))
