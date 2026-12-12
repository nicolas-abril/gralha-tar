# bridge-xgz 2, layer 4: the gzip source's moves on the standard input at
# run level, any oracle (QFillIn goes to m_other).
#   FILLI: a fill request of the gzip source on "/dev/stdin" (rd_step's
#     gz_fill asks QFillIn), answered by the model from its input z, is
#     gzr1's fq: the reader goes on with fq(a, off, start, k, gs, z) one
#     walk fuel unit later (xg3 GQFI steps GQ over it).
#   PARKR: a look at the source with no inner fuel parks (QThreads) and
#     comes back with xinner(o - 1), o - 1 (rl48 PARKq for AcRd).
#   RDYR: any look at the source is, after at most one model step, a look
#     with inner fuel 1 + f2; lw does not drop (lw(f, o) <= lw(1 + f2, o2)).
# (The window request's look is xf19 RDW, any path.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./gzr1.bend as GZR1
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl34.bend as RL34
import ./tm2.bend as T2
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# Exported: the standard input's fill, one model step
def FILLI(p: Nat, +o: U64.U64, -w: Tar.Want, -a: Array<U32>, +off: U64.U64, +start: U32, +k: U32, -gs: Rr.Gs, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +z: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>)
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(1n+p, o, Tar.AcRd{w, Rr.GFill{a, off, start, k, gs}, "/dev/stdin"}, x, v), Tar.Mw{os, ps, z, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(p, o, Tar.AcRd{w, GZR1.fq(a, off, start, k, gs, z), "/dev/stdin"}, x, v), Tar.Mw{os, ps, z, out, th, tr, ms, log}) : Tar.Mt}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# Exported: a park at a look at the source
def PARKR(+o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +ip: String, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {U64.is_zero(o) == False{} : Bool})
    -> {Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}:
  %Equal.sym(Bool, U64.is_zero(o), False{}, hz) : {Tar.m_steps(1n, Tar.m_turn(Tar.park_rd(_, o, w, q, ip, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(Tar.xinner(U64.sub_u32(o, 1)), U64.sub_u32(o, 1), Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}
  {==}

def RDYR.t(+f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +ip: String, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Nat, c => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 =>
    Sigma<&1, &1, {Tar.m_steps(c, Tar.m_turn(Tar.pl_go(f, o, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}))
        == Tar.m_turn(Tar.pl_go(1n+f2, o2, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
      e => {Nat.is_lt(RL29.lw(f, o), 1n+RL29.lw(1n+f2, o2)) == True{} : Bool}>>>>

# Exported: a look at the source made ready (inner fuel 1 + f2)
def RDYR(f: Nat, +o: U64.U64, -w: Tar.Want, -q: Rr.Gq, +ip: String, +x: Tar.Xs, +v: Bool,
    -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hz: {RL28.kz(f, o) == False{} : Bool}) -> RDYR.t(f, o, w, q, ip, x, v, os, ps, inp, out, th, tr, ms, log):
  match f:
    case 1n+(+p):
      (0n, (p, (o, ({==}, Nt.le.refl(RL29.lw(1n+p, o))))))
    case 0n:
      +o2 = U64.sub_u32(o, 1)
      +X = Tar.xinner(o2)
      +O2 = U64.to_nat(o2)
      +eq = Equal.trans(Tar.Mt, Tar.m_steps(1n, Tar.m_turn(Tar.pl_go(0n, o, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})),
        Tar.m_turn(Tar.pl_go(X, o2, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
        Tar.m_turn(Tar.pl_go(1n+RL34.pf(X), o2, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}),
        PARKR(o, w, q, ip, x, v, os, ps, inp, out, th, tr, ms, log, hz),
        Equal.cong(Nat, Tar.Mt, k => Tar.m_turn(Tar.pl_go(k, o2, Tar.AcRd{w, q, ip}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}), X, 1n+RL34.pf(X), RL34.FS(X, RL34.XNZ(o2))))
      +bd = Equal.trans(Bool, Nat.is_lt(U64.to_nat(o), 2n+Nat.add(RL34.pf(X), O2)), Nat.is_lt(1n+O2, 2n+Nat.add(RL34.pf(X), O2)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, 2n+Nat.add(RL34.pf(X), O2)), U64.to_nat(o), 1n+O2, T2.YE(o, hz)),
        Nt.le.addl(RL34.pf(X), O2))
      (1n, (RL34.pf(X), (o2, (eq, bd))))
