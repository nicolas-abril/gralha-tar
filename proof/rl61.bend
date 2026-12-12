# bridge-ext, layer 61: the end step's descriptor bound from the run's
# budget, and the end step in the form rl53's run hands on (ES with the
# end pass's fuel as a premise).
#   BND: a deferred list matching the model's (rl4 dfr) costs the end pass
#     at most n + dres(dfs) descriptors: bnd(ds, n) < 1 + n + dres(dfs)
#     (rl31 bnd adds |comps| per directory, dres 1 + |cs|; dfr's seq gives
#     |comps| == |cs|).
#   QB: at a look with rl53 INV, rl60's qbnd(q) < U from qfl(q) + dresX(X) < U.
#   ESFP(e2z, U, eU, inp, .., hI, h8) : RL53.ES(512 + e2z, U, inp, out, th)
#     (rl53 117f184's ES: fb: qfl(q) + dresX(X) < U, hf: 8 + qfc(q) < qlw(q);
#     rl60 ESP with QB).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./fsm16.bend as F16
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl31.bend as RL31
import ./rl40.bend as RL40
import ./rl53.bend as RL53
import ./rl60.bend as RL60
import ./ce2.bend as CE2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# seq'd lists have equal lengths
def SEQN(xs: List<&2, String>, ys: List<&2, String>, +h: {M.seq(xs, ys) == True{} : Bool}) -> {List.length(&2, String, xs) == List.length(&2, String, ys) : Nat}:
  match xs, ys:
    case Nil{}, Nil{}:
      {==}
    case Con{+a, +t}, Con{+b, +u}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, String, t), List.length(&2, String, u),
        SEQN(t, u, Arr.BP.and.r(String.eq(a, b), M.seq(t, u), h)))
    case Nil{}, Con{b, u}:
      Arr.C1.Bool.clash.ft({List.length(&2, String, Nil{}) == List.length(&2, String, Con{b, u}) : Nat}, h)
    case Con{a, t}, Nil{}:
      Arr.C1.Bool.clash.ft({List.length(&2, String, Con{a, t}) == List.length(&2, String, Nil{}) : Nat}, h)

# npl adds the list's length
def NPLE(l: List<&2, String>, +n: Nat) -> {RL13.npl(l, n) == Nat.add(n, List.length(&2, String, l)) : Nat}:
  match l:
    case Nil{}:
      Equal.sym(Nat, Nat.add(n, 0n), n, Arr.C4.Nat.add_zero(n))
    case Con{c, t}:
      Equal.trans(Nat, RL13.npl(t, 1n+n), 1n+Nat.add(n, List.length(&2, String, t)), Nat.add(n, 1n+List.length(&2, String, t)),
        NPLE(t, 1n+n),
        Equal.sym(Nat, Nat.add(n, 1n+List.length(&2, String, t)), 1n+Nat.add(n, List.length(&2, String, t)), Arr.C4.Nat.add_succ(n, List.length(&2, String, t))))

# the step: X = (n + L) + D <= n + ((1 + L) + D)
def BSTEP(+n: Nat, +L: Nat, +D: Nat, +b: Nat, +P: Nat, +eP: {P == Nat.add(n, L) : Nat},
    +h: {Nat.is_lt(b, 1n+Nat.add(P, D)) == True{} : Bool}) -> {Nat.is_lt(b, 1n+Nat.add(n, Nat.add(1n+L, D))) == True{} : Bool}:
  +eX = Equal.trans(Nat, Nat.add(P, D), Nat.add(Nat.add(n, L), D), Nat.add(n, Nat.add(L, D)),
    Equal.cong(Nat, Nat, k => Nat.add(k, D), P, Nat.add(n, L), eP), Arr.C4.Nat.add_assoc(n, L, D))
  +h2 = Nt.le.rw(Nat.add(P, D), Nat.add(n, Nat.add(L, D)), Nat.add(n, Nat.add(1n+L, D)), eX,
    Nt.add.le.r(n, Nat.add(L, D), 1n+Nat.add(L, D), Nt.lt.succ(Nat.add(L, D), 1n+Nat.add(L, D), Nt.lt.self(Nat.add(L, D)))))
  Nt.lt.le(1n+Nat.add(P, D), b, 1n+Nat.add(n, Nat.add(1n+L, D)), h, h2)

# the end pass's descriptor words, bounded by the model's deferred list
def BND(ds: List<&2, Tar.Dm>, dfs: List<&2, M.Df>, +ns: List<&2, Fs.Node>, +cwd: Nat, +r: Bool, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +n: Nat,
    +h: {RL4.dfr(ds, dfs, ns, cwd, r, us, gs) == True{} : Bool}) -> {Nat.is_lt(RL31.bnd(ds, n), 1n+Nat.add(n, RL53.dres(dfs))) == True{} : Bool}:
  match ds, dfs:
    case Nil{}, Nil{}:
      Nt.le.addr(n, 0n)
    case Con{Tar.Dm{+comps, +hh, +dev, +ino}, +s}, Con{M.Df{+cs, +m, +un, +gn}, +t}:
      +hd = Arr.BP.and.l(RL4.dm_df(Tar.Dm{comps, hh, dev, ino}, M.Df{cs, m, un, gn}, ns, cwd, r, us, gs), RL4.dfr(s, t, ns, cwd, r, us, gs), h)
      +hr = Arr.BP.and.r(RL4.dm_df(Tar.Dm{comps, hh, dev, ino}, M.Df{cs, m, un, gn}, ns, cwd, r, us, gs), RL4.dfr(s, t, ns, cwd, r, us, gs), h)
      +ha = Arr.BP.and.l(Bool.and(Bool.and(M.seq(comps, cs), Bool.not(Tar.lnil(cs))), RL4.dm_meta(hh, m, un, gn, r, us, gs)), Bool.and(U64.eq(dev, U64.U64{0, 1}), RL4.ino_at(F16.tres(cs, ns, cwd), ino)), hd)
      +hq = Arr.BP.and.l(M.seq(comps, cs), Bool.not(Tar.lnil(cs)), Arr.BP.and.l(Bool.and(M.seq(comps, cs), Bool.not(Tar.lnil(cs))), RL4.dm_meta(hh, m, un, gn, r, us, gs), ha))
      +eL = SEQN(comps, cs, hq)
      +eP = Equal.trans(Nat, RL13.npl(comps, n), Nat.add(n, List.length(&2, String, comps)), Nat.add(n, List.length(&2, String, cs)),
        NPLE(comps, n), Equal.cong(Nat, Nat, k => Nat.add(n, k), List.length(&2, String, comps), List.length(&2, String, cs), eL))
      BSTEP(n, List.length(&2, String, cs), RL53.dres(t), RL31.bnd(s, RL13.npl(comps, n)), RL13.npl(comps, n), eP,
        BND(s, t, ns, cwd, r, us, gs, RL13.npl(comps, n), hr))
    case Nil{}, Con{f, t}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(RL31.bnd(Nil{}, n), 1n+Nat.add(n, RL53.dres(Con{f, t}))) == True{} : Bool}, h)
    case Con{d, s}, Nil{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(RL31.bnd(Con{d, s}, n), 1n+Nat.add(n, RL53.dres(Nil{}))) == True{} : Bool}, h)

# at a look with rl53 INV: rl60's qbnd below U from the run's budget
def QB.x(+on: Bool, +stk: List<&2, Tar.Pd>, +defer: List<&2, Tar.Dm>, +R: Bool, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>,
    +w: Fs.World, +fds: List<&2, M.Fd>, +X: M.Xs, +U: Nat,
    +hrx: {RL4.rx_b(Tar.Xs{on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk}, M.Ps{w, fds}, X) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(M.flen(fds), RL53.dresX(X)), U) == True{} : Bool})
    -> {Nat.is_lt(RL31.bnd(defer, M.flen(fds)), U) == True{} : Bool}:
  +A = Bool.and(on, RL4.b_eq(R, M.is_root(w)))
  +S = Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(stk, fds, Fs.nodes(w), Fs.cwd(w))), RL4.sdec(stk, M.flen(fds)))
  +D = RL4.dfr(defer, F6.xdf(X), Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w))
  +Cc = Bool.and(RL4.ic_ok(cu, Fs.users(w)), RL4.ic_ok(cg, Fs.groups(w)))
  +hab = Arr.BP.and.l(Bool.and(A, Bool.and(S, D)), Cc, hrx)
  +hd = Arr.BP.and.r(S, D, Arr.BP.and.r(A, Bool.and(S, D), hab))
  +hB = BND(defer, F6.xdf(X), Fs.nodes(w), Fs.cwd(w), M.is_root(w), Fs.users(w), Fs.groups(w), M.flen(fds), hd)
  Nt.lt.le(1n+Nat.add(M.flen(fds), RL53.dresX(X)), RL31.bnd(defer, M.flen(fds)), U, hB, fb)

def QB(+q: RL53.Lx, +X: M.Xs, +inp: List<&2, U32>, +S: List<&2, U32>, +U: Nat, i: RL53.INV(q, inp, S, X),
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), RL53.dresX(X)), U) == True{} : Bool}) -> Sigma<&1, &1, RL53.INV(q, inp, S, X), _ => {Nat.is_lt(RL60.qbnd(q), U) == True{} : Bool}>:
  match q:
    case RL53.Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      match x:
        case Tar.Xs{+on, +stk, +defer, +R, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}:
          match ps:
            case M.Ps{+w, +fds}:
              match i:
                case (j, i1):
                  match i1:
                    case (+ht, i2):
                      match i2:
                        case (hq, i3):
                          match i3:
                            case (+na, i4):
                              match i4:
                                case (rx, +hx):
                                  match rx:
                                    case (+ea, +hrx):
                                      ((j, (ht, (hq, (na, ((ea, hrx), hx))))), QB.x(on, stk, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk, w, fds, X, U, hrx, fb))

# rl53's qfc is rl60's
def HFC(+q: RL53.Lx, +hf: {Nat.is_lt(Nat.add(8n, RL53.qfc(q)), RL53.qlw(q)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(8n, RL60.qfc(q)), RL53.qlw(q)) == True{} : Bool}:
  match q:
    case RL53.Lx{+f, +o, +T, +t, +n, +base, +eof, +x, +ps, +tr, +ms, +log}:
      hf

# rl53's end step with the end pass's fuel premise
def ESFP.k(+e2z: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}, +q: RL53.Lx, +X: M.Xs,
    +hf: {Nat.is_lt(Nat.add(8n, RL53.qfc(q)), RL53.qlw(q)) == True{} : Bool},
    p: Sigma<&1, &1, RL53.INV(q, inp, CE2.plain([], Nat.add(512n, e2z)), X), _ => {Nat.is_lt(RL60.qbnd(q), U) == True{} : Bool}>) -> RL53.RT([], q, X, inp, out, th):
  match p:
    case (i, +hb):
      RL60.ESP(e2z, U, eU, inp, out, th, hI, h8)(q, X, i, HFC(q, hf), hb)

def ESFP(+e2z: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>})
    -> RL53.ES(Nat.add(512n, e2z), U, inp, out, th):
  q => X => i => fb => hf => ESFP.k(e2z, U, eU, inp, out, th, hI, h8, q, X, hf, QB(q, X, inp, CE2.plain([], Nat.add(512n, e2z)), U, i, fb))
