# tar t (run_list), part 14: the end step's pieces on the standard input
# (the step itself, ESPI, is wre's: READY_Y -> HEADA -> READY_Y -> rl49
# HENDM -> wre ENDR):
#   DDSUB: dd(a) - dd(b) == dd(a - b). TALQ/TALR: the refilled t's quarter.
#   HDTA/MKHDTA/HEADA.r/HEADA: rl48 HDT/MKHDT/HEAD.r/HEAD (copied) with
#     Sigma qt2. to_nat(t2) == dd(qt2) before the fuel conjunct.
#   ZA: zeros(a + b) == zeros(a) ++ zeros(b). ISE: an empty list is [].
#   CH: m_steps(a, X) == Y gives m_steps(a + b, X) == m_steps(b, Y).
#   AR8: 8 < L < 2 + (1 + A) + B gives 5 < A + B.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl48.bend as RL48
import ./rl49.bend as RL49
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ls1.bend as L1
import ./ls6.bend as L6
import ./ls11.bend as L11
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./wr.bend as WR
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

def DDSUB(a: Nat, b: Nat) -> {Nat.sub(RL41.dd(a), RL41.dd(b)) == RL41.dd(Nat.sub(a, b)) : Nat}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+p, 0n:
      {==}
    case 1n+p, 1n+q:
      DDSUB(p, q)

def TALQ(+t: U32, +n: U32, +qt: Nat) -> Nat:
  Nat.sub(qt, Pk.q4(U32.to_nat(Tar.umin(t, n))))

def TALR(+t: U32, +n: U32, +qt: Nat, +eq: {U32.to_nat(t) == RL41.dd(qt) : Nat}) -> {U32.to_nat((t - RL43.ssv(t, n) : U32)) == RL41.dd(TALQ(t, n, qt)) : Nat}:
  +m = Pk.q4(U32.to_nat(Tar.umin(t, n)))
  +s = U32.to_nat(RL43.ssv(t, n))
  Equal.trans(Nat, U32.to_nat((t - RL43.ssv(t, n) : U32)), Nat.sub(U32.to_nat(t), s), RL41.dd(Nat.sub(qt, m)),
    Arr.BP.U.sub(t, RL43.ssv(t, n), RL42.SS_S(t, n)),
    Equal.trans(Nat, Nat.sub(U32.to_nat(t), s), Nat.sub(RL41.dd(qt), s), RL41.dd(Nat.sub(qt, m)),
      Equal.cong(Nat, Nat, a => Nat.sub(a, s), U32.to_nat(t), RL41.dd(qt), eq),
      Equal.trans(Nat, Nat.sub(RL41.dd(qt), s), Nat.sub(RL41.dd(qt), RL41.dd(m)), RL41.dd(Nat.sub(qt, m)),
        Equal.cong(Nat, Nat, b => Nat.sub(RL41.dd(qt), b), s, RL41.dd(m), RL42.SS_Q(t, n)),
        DDSUB(qt, m))))

def HDTA(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(f2, o, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}, e =>
  Sigma<&1, &1, RL48.SJ(T2, t2, n2, base2, eof2, inp, S), j =>
  Sigma<&1, &1, RL48.RDYH(eof2, t2, n2), r =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, qt2 => {U32.to_nat(t2) == RL41.dd(qt2) : Nat}>, a2 =>
  {Nat.is_lt(f, 1n+f2) == True{} : Bool}>>>>>>>>>>>

def MKHDTA(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>, +C: Nat, +f2: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e: {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(Tar.pl_go(f2, o, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    j: RL48.SJ(T2, t2, n2, base2, eof2, inp, S), r: RL48.RDYH(eof2, t2, n2), +qt2: Nat, +eq2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat}, +hf: {Nat.is_lt(f, 1n+f2) == True{} : Bool}) -> HDTA(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, S):
  (C, (f2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (r, ((qt2, eq2), hf)))))))))))

def HEADA.r(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>, r: Bool, +hr: {RL48.hroom(t, n) == r : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    j: RL48.SJ(T, t, n, base, False{}, inp, S)) -> HDTA(f, o, T, t, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S):
  match r:
    case True{}:
      MKHDTA(f, o, T, t, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, 0n, 1n+f, T, t, n, base, False{}, {==}, j, hr, qt, eqt, Nt.lt.succ(f, 1n+f, Nt.lt.self(f)))
    case False{}:
      match j:
        case (+hp, j1):
          match j1:
            case (+hJ, j2):
              match j2:
                case (+hN, j3):
                  match j3:
                    case (+hB, j4):
                      match j4:
                        case (hq, he):
                          match hq:
                            case (+q, +eq):
                              MKHDTA(f, o, T, t, n, base, False{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, 1n, f, RL43.ntv(18n, Tar.wcap(), T, inp, base, t, n), (t - RL43.ssv(t, n) : U32), (RL43.kv(t, n) + RL43.gv(Tar.wcap(), inp, base, t, n) : U32), U64.add_u32(base, RL43.ssv(t, n)), U32.is_lt(RL43.gv(Tar.wcap(), inp, base, t, n), RL43.wv(Tar.wcap(), t, n)),
                                RL48.HSTEP(f, o, t, T, hp, n, base, ip, x, v, os, ps, inp, out, th, tr, ms, log, hN, hr),
                                RL48.SJ_IN.a(T, t, n, base, False{}, inp, S, hI, h8, hp, hJ, hN, hB, q, eq),
                                RL48.RDY_AFTER(inp, base, t, n, hN, ht),
                                TALQ(t, n, qt), TALR(t, n, qt, eqt),
                                Nt.lt.self(f))

def HEADA(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, eof: Bool, +ip: String, +x: Tar.Xs, +v: Bool, os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +S: List<&2, U32>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat},
    +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    j: RL48.SJ(T, t, n, base, eof, inp, S)) -> HDTA(f, o, T, t, n, base, eof, ip, x, v, os, ps, inp, out, th, tr, ms, log, S):
  match eof:
    case True{}:
      MKHDTA(f, o, T, t, n, base, True{}, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, 0n, 1n+f, T, t, n, base, True{}, {==}, j, Unit{}, qt, eqt, Nt.lt.succ(f, 1n+f, Nt.lt.self(f)))
    case False{}:
      HEADA.r(f, o, T, t, n, base, ip, x, v, os, ps, inp, out, th, tr, ms, log, S, RL48.hroom(t, n), {==}, hI, h8, qt, eqt, ht, j)


def ZA(a: Nat, +b: Nat) -> {BL.zeros(Nat.add(a, b)) == BL.app(BL.zeros(a), BL.zeros(b)) : List<&2, U32>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => 0 <> l, BL.zeros(Nat.add(p, b)), BL.app(BL.zeros(p), BL.zeros(b)), ZA(p, b))

def ISE(l: List<&2, Tar.Dm>, h: {List.is_empty(&2, Tar.Dm, l) == True{} : Bool}) -> {l == [] : List<&2, Tar.Dm>}:
  match l:
    case Nil{}:
      {==}
    case Con{d, t}:
      Arr.C1.Bool.clash.ft({Con{d, t} == [] : List<&2, Tar.Dm>}, h)

def HX(+x: Tar.Xs, +h: {L13.xq(x) == True{} : Bool}) -> {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>}:
  ISE(Tar.xs_take_defer(x), Arr.BP.and.r(Bool.not(Tar.xs_root(x)), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), h))

def CH(+a: Nat, +b: Nat, X: Tar.Mt, -Y: Tar.Mt, e: {Tar.m_steps(a, X) == Y : Tar.Mt}) -> {Tar.m_steps(Nat.add(a, b), X) == Tar.m_steps(b, Y) : Tar.Mt}:
  Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(a, b), X), Tar.m_steps(b, Tar.m_steps(a, X)), Tar.m_steps(b, Y), L1.MS_ADD(a, b, X), Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(b, y), Tar.m_steps(a, X), Y, e))

# 8 < L < 2 + (1 + A) + B gives 5 < A + B (A, B opaque: B = to_nat(o) xinner(o), rl29's lw)
def AR8(+L: Nat, +A: Nat, +B: Nat, +hf: {Nat.is_lt(8n, L) == True{} : Bool}, +d: {Nat.is_lt(L, 2n+Nat.add(1n+A, B)) == True{} : Bool}) -> {Nat.is_lt(5n, Nat.add(A, B)) == True{} : Bool}:
  Nt.lt.le(L, 8n, 2n+Nat.add(1n+A, B), hf, Nt.lt.succ(L, 2n+Nat.add(1n+A, B), d))
