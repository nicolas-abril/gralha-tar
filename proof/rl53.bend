# bridge-real, layer 53: tar x's run over the archive's members, by
# induction on ms, from a look at a member's head (WHead{t}) on the
# standard input (OqM) to the stop, against the model's fs_apply. The
# member step and the end are named hypothesis-shaped types (MS, ES):
# their proofs (rl52 DIRECT / bridge-pax's streamed path -> rl51 XQE, the
# fs layer per kind (rl24 MEM_* via rl28 GXE_W), rl36 FIRST + rl46 DL,
# rl48 SJ_WJ / SJ_PAD for MS; rl48 HEAD + rl49 HENDM + the end pass rl32
# FIN_L for ES) are separate; RUN only threads them (ls13's twin for tar t).
#   Lx:   the look's data (fuel f, o; window T, t, n, base, eof; x; the
#         Mw's ps, trace, mutations and log). look(q, inp, out, th) is the
#         Mt at WHead{t} under OqM, the standard input.
#   INV(q, inp, S, X): rl48 SJ for the stream left S, t < 512 + n (HEAD's
#         ht), 4 | t, na: the input ended or the window is full (n ==
#         wcap; bridge-pax's BAD case needs it), rl4 RX(x, ps, X) (x and the world match the model
#         state X), and xq(x): extraction on, no global records.
#   qfl(q): the model's descriptor count (flen of the look's fds; tar's
#         descriptor words are U32: the law's xsmall bounds the opens by
#         U = 2^32, small.bend xfd). dres(X): the end pass's opens for the
#         deferred directories (1 + |cs| each, small.bend x_dir's part).
#   MS(m, t, z, c, U): from any look with INV for plain(m <> t, z) at X,
#         the member tame at xw(X) (fsm39 tame_e), qfl + x_one(rd m) +
#         dres(X) < U and lw > c, C steps to a look with INV for plain(t,
#         z) at M.x_ent(rd(m), X), lw' + qfc <= lw + c - qfc' (the member's
#         steps plus the end-pass fuel it adds cost at most c), qfl' + dres' <=
#         qfl + x_one(rd m) + dres(X).
#   ES(z, U): from any look with INV for zeros(z) at X, qfl + dres(X) <
#         U and 8 + qfc < lw (qfc: rl31 fc of the deferred list at the
#         stack's depth, the end pass's fuel; bridge-ext rl60 ESP), the run
#         stops with the world ps_w(xs_fin(X)).
#   HYP(ms, cs): one MS per member, member i costing cs[i].
#   RUN: with fsm39 tame_all(rdall ms, X), qfl + xfd_go(rdall ms) +
#         dres(X) < U and fs(cs, 8) + qfc < lw, C steps reach a stopped Mt whose world is
#         M.ps_w(M.xs_fin(M.x_all(rdall(ms), X))) (fs_apply's fold).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl31.bend as RL31
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl48.bend as RL48
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ../small.bend as SM
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

type Lx is Data:
  Lx{f: Nat, o: U64.U64, T: Arr.D.BT, t: U32, n: U32, base: U64.U64, eof: Bool, x: Tar.Xs, ps: M.Ps, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>}

def look(q: Lx, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Tar.Mt:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x, False{}), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})

def qlw(q: Lx) -> Nat:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      RL29.lw(f, o)

# the model's descriptor count at a look
def qfl(q: Lx) -> Nat:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      M.flen(M.ps_fds(ps))

# the end pass's fuel for the deferred list (rl31 fc at the stack's depth)
def qfc(q: Lx) -> Nat:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x)))

# the end pass's opens for the deferred directories
def dres(dfs: List<&2, M.Df>) -> Nat:
  match dfs:
    case Nil{}:
      0n
    case Con{d, r}:
      match d:
        case M.Df{cs, m, un, gn}:
          Nat.add(1n+List.length(&2, String, cs), dres(r))

def dresX(+X: M.Xs) -> Nat:
  dres(F6.xdf(X))

# extraction on, no global records
def xq(+x: Tar.Xs) -> Bool:
  Bool.and(Tar.xs_on(x), List.is_empty(&2, Tar.Kv, Tar.xs_gk(x)))

def INV(q: Lx, +inp: List<&2, U32>, +S: List<&2, U32>, +X: M.Xs) -> Type:
  match q:
    case Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      Sigma<&1, &1, RL48.SJ(T, t, n, base, eof, inp, S), j =>
      Sigma<&1, &1, {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool}, ht =>
      Sigma<&1, &1, Sigma<&1, &1, Nat, qt => {U32.to_nat(t) == RL41.dd(qt) : Nat}>, hq =>
      Sigma<&1, &1, {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool}, na =>
      Sigma<&1, &1, RL4.RX(x, ps, X), rx =>
      {xq(x) == True{} : Bool}>>>>>

# the world tar x leaves: fs_apply's, from X on over the entries
def xw(+es: List<&2, Fs.Xe>, +X: M.Xs) -> Fs.World:
  M.ps_w(M.xs_fin(M.x_all(es, X)))

# the run from a look: C steps to a stopped Mt with the model's world
def RT(+ms: List<&2, CE1.Mm>, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  Sigma<&1, &1, Nat, C =>
  Sigma<&1, &1, {Tar.mt_world(Tar.m_steps(C, look(q, inp, out, th))) == xw(CE2.rdall(ms), X) : Fs.World}, w =>
  {Tar.mt_stop(Tar.m_steps(C, look(q, inp, out, th))) == True{} : Bool}>>

# one member's step from a look to the next
def MST(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Lx, q2 =>
  Sigma<&1, &1, {Tar.m_steps(C, look(q, inp, out, th)) == look(q2, inp, out, th) : Tar.Mt}, e =>
  Sigma<&1, &1, INV(q2, inp, CE2.plain(t, z), M.x_ent(CE1.rd(m), X)), i2 =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(qfl(q2), dresX(M.x_ent(CE1.rd(m), X))), 1n+Nat.add(qfl(q), Nat.add(SM.x_one(CE1.rd(m)), dresX(X)))) == True{} : Bool}, fb2 =>
  {Nat.is_lt(Nat.add(qlw(q), qfc(q2)), 1n+Nat.add(c, Nat.add(qlw(q2), qfc(q)))) == True{} : Bool}>>>>>

def MS(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +U: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  @+q: Lx -> @+X: M.Xs -> @i: INV(q, inp, CE2.plain(Con{m, t}, z), X) ->
  @+tm: {F39.tame_e(CE1.rd(m), F6.xw(X)) == True{} : Bool} ->
  @+fb: {Nat.is_lt(Nat.add(qfl(q), Nat.add(SM.x_one(CE1.rd(m)), dresX(X))), U) == True{} : Bool} ->
  @+hf: {Nat.is_lt(c, qlw(q)) == True{} : Bool} -> MST(m, t, z, c, q, X, inp, out, th)

def ES(+z: Nat, +U: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  @+q: Lx -> @+X: M.Xs -> @i: INV(q, inp, CE2.plain([], z), X) ->
  @+fb: {Nat.is_lt(Nat.add(qfl(q), dresX(X)), U) == True{} : Bool} -> @+hf: {Nat.is_lt(Nat.add(8n, qfc(q)), qlw(q)) == True{} : Bool} -> RT([], q, X, inp, out, th)

def HYP(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +U: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, MS(m, t, z, c, U, inp, out, th), s => HYP(t, r, z, U, inp, out, th)>

# the fuel the run needs: the members' costs, then E
def fs(cs: List<&2, Nat>, +E: Nat) -> Nat:
  match cs:
    case Nil{}:
      E
    case Con{c, r}:
      Nat.add(c, fs(r, E))

# c + R < L gives c < L
def FST(+c: Nat, +R: Nat, +L: Nat, +h: {Nat.is_lt(Nat.add(c, R), L) == True{} : Bool}) -> {Nat.is_lt(c, L) == True{} : Bool}:
  Nt.lt.k(R, c, L, Nt.lt.sub(Nat.add(R, c), Nat.add(c, R), L, Nt.add.comm(R, c), h))

# c + R < L <= c + L2 gives R < L2
def SND(+c: Nat, +R: Nat, +L: Nat, +L2: Nat, +h: {Nat.is_lt(Nat.add(c, R), L) == True{} : Bool}, +d: {Nat.is_lt(L, 1n+Nat.add(c, L2)) == True{} : Bool}) -> {Nat.is_lt(R, L2) == True{} : Bool}:
  Nt.lt.addl.inv(c, R, L2, Nt.lt.le(L, Nat.add(c, R), Nat.add(c, L2), h, d))

# rewrite both sides of a <
def RWLT(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a2, b2) == True{} : Bool}:
  +e1 = Equal.cong(Nat, Bool, y => Nat.is_lt(y, b), a, a2, ea)
  +e2 = Equal.cong(Nat, Bool, y => Nat.is_lt(a2, y), b, b2, eb)
  Equal.trans(Bool, Nat.is_lt(a2, b2), Nat.is_lt(a, b), True{}, Equal.sym(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b2), Equal.trans(Bool, Nat.is_lt(a, b), Nat.is_lt(a2, b), Nat.is_lt(a2, b2), e1, e2)), h)

# x + (y + z) == y + (x + z)
def SW(+x: Nat, +y: Nat, +z: Nat) -> {Nat.add(x, Nat.add(y, z)) == Nat.add(y, Nat.add(x, z)) : Nat}:
  Equal.trans(Nat, Nat.add(x, Nat.add(y, z)), Nat.add(Nat.add(x, y), z), Nat.add(y, Nat.add(x, z)),
    Equal.sym(Nat, Nat.add(Nat.add(x, y), z), Nat.add(x, Nat.add(y, z)), Arr.C4.Nat.add_assoc(x, y, z)),
    Equal.trans(Nat, Nat.add(Nat.add(x, y), z), Nat.add(Nat.add(y, x), z), Nat.add(y, Nat.add(x, z)),
      Equal.cong(Nat, Nat, k => Nat.add(k, z), Nat.add(x, y), Nat.add(y, x), Nt.add.comm(x, y)),
      Arr.C4.Nat.add_assoc(y, x, z)))

# the fuel invariant after a member: (c + R) + P < L and L + P2 <= c + (L2 + P) give R + P2 < L2
def FUEL(+c: Nat, +R: Nat, +P: Nat, +L: Nat, +P2: Nat, +L2: Nat,
    +h: {Nat.is_lt(Nat.add(Nat.add(c, R), P), L) == True{} : Bool},
    +d: {Nat.is_lt(Nat.add(L, P2), 1n+Nat.add(c, Nat.add(L2, P))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(R, P2), L2) == True{} : Bool}:
  +X = Nat.add(Nat.add(c, R), P)
  +h1 = Nt.add.le.l(1n+X, L, P2, h)
  +h2 = Nt.lt.le(Nat.add(L, P2), Nat.add(X, P2), Nat.add(c, Nat.add(L2, P)), h1, d)
  +e1 = Equal.trans(Nat, Nat.add(X, P2), Nat.add(Nat.add(c, R), Nat.add(P, P2)), Nat.add(Nat.add(c, P), Nat.add(R, P2)), Arr.C4.Nat.add_assoc(Nat.add(c, R), P, P2),
    Equal.trans(Nat, Nat.add(Nat.add(c, R), Nat.add(P, P2)), Nat.add(c, Nat.add(R, Nat.add(P, P2))), Nat.add(Nat.add(c, P), Nat.add(R, P2)), Arr.C4.Nat.add_assoc(c, R, Nat.add(P, P2)),
      Equal.trans(Nat, Nat.add(c, Nat.add(R, Nat.add(P, P2))), Nat.add(c, Nat.add(P, Nat.add(R, P2))), Nat.add(Nat.add(c, P), Nat.add(R, P2)),
        Equal.cong(Nat, Nat, y => Nat.add(c, y), Nat.add(R, Nat.add(P, P2)), Nat.add(P, Nat.add(R, P2)), SW(R, P, P2)),
        Equal.sym(Nat, Nat.add(Nat.add(c, P), Nat.add(R, P2)), Nat.add(c, Nat.add(P, Nat.add(R, P2))), Arr.C4.Nat.add_assoc(c, P, Nat.add(R, P2))))))
  +e2 = Equal.trans(Nat, Nat.add(c, Nat.add(L2, P)), Nat.add(c, Nat.add(P, L2)), Nat.add(Nat.add(c, P), L2),
    Equal.cong(Nat, Nat, y => Nat.add(c, y), Nat.add(L2, P), Nat.add(P, L2), Nt.add.comm(L2, P)),
    Equal.sym(Nat, Nat.add(Nat.add(c, P), L2), Nat.add(c, Nat.add(P, L2)), Arr.C4.Nat.add_assoc(c, P, L2)))
  Nt.lt.addl.inv(Nat.add(c, P), Nat.add(R, P2), L2, RWLT(Nat.add(X, P2), Nat.add(Nat.add(c, P), Nat.add(R, P2)), Nat.add(c, Nat.add(L2, P)), Nat.add(Nat.add(c, P), L2), e1, e2, h2))

# c + R + P < L gives c < L
def FST3(+c: Nat, +R: Nat, +P: Nat, +L: Nat, +h: {Nat.is_lt(Nat.add(Nat.add(c, R), P), L) == True{} : Bool}) -> {Nat.is_lt(c, L) == True{} : Bool}:
  Nt.le.lt(c, Nat.add(Nat.add(c, R), P), L, Nt.le.trans(c, Nat.add(c, R), Nat.add(Nat.add(c, R), P), Nt.le.addr(c, R), Nt.le.addr(Nat.add(c, R), P)), h)

# the run's descriptor budget gives the member's
def FB1(+F: Nat, +A: Nat, +Rr: Nat, +D: Nat, +U: Nat, +h: {Nat.is_lt(Nat.add(F, Nat.add(Nat.add(A, Rr), D)), U) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(F, Nat.add(A, D)), U) == True{} : Bool}:
  Nt.le.lt(Nat.add(F, Nat.add(A, D)), Nat.add(F, Nat.add(Nat.add(A, Rr), D)), U,
    Nt.add.le.r(F, Nat.add(A, D), Nat.add(Nat.add(A, Rr), D), Nt.add.le.l(A, Nat.add(A, Rr), D, Nt.le.addr(A, Rr))), h)

# and the rest's after it
def FB2(+F: Nat, +A: Nat, +Rr: Nat, +D: Nat, +F2: Nat, +D2: Nat, +U: Nat,
    +h: {Nat.is_lt(Nat.add(F, Nat.add(Nat.add(A, Rr), D)), U) == True{} : Bool},
    +d: {Nat.is_lt(Nat.add(F2, D2), 1n+Nat.add(F, Nat.add(A, D))) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(F2, Nat.add(Rr, D2)), U) == True{} : Bool}:
  +e2 = Equal.trans(Nat, Nat.add(Rr, Nat.add(F, Nat.add(A, D))), Nat.add(F, Nat.add(Rr, Nat.add(A, D))), Nat.add(F, Nat.add(Nat.add(A, Rr), D)),
    SW(Rr, F, Nat.add(A, D)),
    Equal.cong(Nat, Nat, k => Nat.add(F, k), Nat.add(Rr, Nat.add(A, D)), Nat.add(Nat.add(A, Rr), D),
      Equal.trans(Nat, Nat.add(Rr, Nat.add(A, D)), Nat.add(A, Nat.add(Rr, D)), Nat.add(Nat.add(A, Rr), D), SW(Rr, A, D),
        Equal.sym(Nat, Nat.add(Nat.add(A, Rr), D), Nat.add(A, Nat.add(Rr, D)), Arr.C4.Nat.add_assoc(A, Rr, D)))))
  Nt.le.lt(Nat.add(F2, Nat.add(Rr, D2)), Nat.add(F, Nat.add(Nat.add(A, Rr), D)), U,
    Nt.le.rwb(Nat.add(F2, Nat.add(Rr, D2)), Nat.add(Rr, Nat.add(F, Nat.add(A, D))), Nat.add(F, Nat.add(Nat.add(A, Rr), D)), e2,
      Nt.le.rw(Nat.add(F2, Nat.add(Rr, D2)), Nat.add(Rr, Nat.add(F2, D2)), Nat.add(Rr, Nat.add(F, Nat.add(A, D))), SW(F2, Rr, D2),
        Nt.add.le.r(Rr, Nat.add(F2, D2), Nat.add(F, Nat.add(A, D)), d))), h)

# the member's steps, then the rest's run
def STEP2(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +C1: Nat, +q2: Lx, +e: {Tar.m_steps(C1, look(q, inp, out, th)) == look(q2, inp, out, th) : Tar.Mt},
    r: RT(t, q2, M.x_ent(CE1.rd(m), X), inp, out, th)) -> RT(Con{m, t}, q, X, inp, out, th):
  match r:
    case (+C2, r1):
      match r1:
        case (+ew, +es):
          +eS = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th)), Tar.m_steps(C2, Tar.m_steps(C1, look(q, inp, out, th))), Tar.m_steps(C2, look(q2, inp, out, th)),
            RL29.MS_ADD(C1, C2, look(q, inp, out, th)),
            Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(C2, y), Tar.m_steps(C1, look(q, inp, out, th)), look(q2, inp, out, th), e))
          +ew2 = Equal.trans(Fs.World, Tar.mt_world(Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th))), Tar.mt_world(Tar.m_steps(C2, look(q2, inp, out, th))), xw(CE2.rdall(t), M.x_ent(CE1.rd(m), X)),
            Equal.cong(Tar.Mt, Fs.World, y => Tar.mt_world(y), Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th)), Tar.m_steps(C2, look(q2, inp, out, th)), eS), ew)
          +es2 = Equal.trans(Bool, Tar.mt_stop(Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th))), Tar.mt_stop(Tar.m_steps(C2, look(q2, inp, out, th))), True{},
            Equal.cong(Tar.Mt, Bool, y => Tar.mt_stop(y), Tar.m_steps(Nat.add(C1, C2), look(q, inp, out, th)), Tar.m_steps(C2, look(q2, inp, out, th)), eS), es)
          (Nat.add(C1, C2), (ew2, es2))

def STEP(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +R: Nat, +U: Nat, +q: Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    mst: MST(m, t, z, c, q, X, inp, out, th), +hf: {Nat.is_lt(Nat.add(Nat.add(c, R), qfc(q)), qlw(q)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(qfl(q), Nat.add(Nat.add(SM.x_one(CE1.rd(m)), SM.xfd_go(CE2.rdall(t))), dresX(X))), U) == True{} : Bool},
    k: @+q2: Lx -> @i2: INV(q2, inp, CE2.plain(t, z), M.x_ent(CE1.rd(m), X)) -> @+fb2: {Nat.is_lt(Nat.add(qfl(q2), Nat.add(SM.xfd_go(CE2.rdall(t)), dresX(M.x_ent(CE1.rd(m), X)))), U) == True{} : Bool} -> @+hf2: {Nat.is_lt(Nat.add(R, qfc(q2)), qlw(q2)) == True{} : Bool} -> RT(t, q2, M.x_ent(CE1.rd(m), X), inp, out, th))
    -> RT(Con{m, t}, q, X, inp, out, th):
  match mst:
    case (+C1, m1):
      match m1:
        case (+q2, m2):
          match m2:
            case (+e, m3):
              match m3:
                case (i2, m4):
                  match m4:
                    case (+d2, +d):
                      STEP2(m, t, q, X, inp, out, th, C1, q2, e,
                        k(q2, i2, FB2(qfl(q), SM.x_one(CE1.rd(m)), SM.xfd_go(CE2.rdall(t)), dresX(X), qfl(q2), dresX(M.x_ent(CE1.rd(m), X)), U, fb, d2),
                          FUEL(c, R, qfc(q), qlw(q), qfc(q2), qlw(q2), hf, d)))

def RUN(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +z: Nat, +U: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +q: Lx, +X: M.Xs, H: HYP(ms, cs, z, U, inp, out, th), es: ES(z, U, inp, out, th),
    i: INV(q, inp, CE2.plain(ms, z), X), +ta: {F39.tame_all(CE2.rdall(ms), X) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(qfl(q), Nat.add(SM.xfd_go(CE2.rdall(ms)), dresX(X))), U) == True{} : Bool},
    +hf: {Nat.is_lt(Nat.add(fs(cs, 8n), qfc(q)), qlw(q)) == True{} : Bool}) -> RT(ms, q, X, inp, out, th):
  match ms, cs:
    case Nil{}, Nil{}:
      es(q, X, i, fb, hf)
    case Nil{}, Con{c, r}:
      match H:
    case Con{m, t}, Nil{}:
      match H:
    case Con{+m, +t}, Con{+c, +r}:
      match H:
        case (s, hr):
          +tm = Arr.BP.and.l(F39.tame_e(CE1.rd(m), F6.xw(X)), F39.tame_all(CE2.rdall(t), M.x_ent(CE1.rd(m), X)), ta)
          +tr = Arr.BP.and.r(F39.tame_e(CE1.rd(m), F6.xw(X)), F39.tame_all(CE2.rdall(t), M.x_ent(CE1.rd(m), X)), ta)
          STEP(m, t, z, c, fs(r, 8n), U, q, X, inp, out, th,
            s(q, X, i, tm, FB1(qfl(q), SM.x_one(CE1.rd(m)), SM.xfd_go(CE2.rdall(t)), dresX(X), U, fb), FST3(c, fs(r, 8n), qfc(q), qlw(q), hf)), hf, fb,
            q2 => i2 => fb2 => hf2 => RUN(t, r, z, U, inp, out, th, q2, M.x_ent(CE1.rd(m), X), hr, es, i2, tr, fb2, hf2))
