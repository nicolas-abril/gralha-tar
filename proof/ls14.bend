# tar t (run_list), part 14: the end step ES of ls13, proved. From a look
# at WHead{t} whose stream is zeros(512 + e2) (INV), with lw > 8:
#   READY_Y (ls6) -> HEADA (rl48 HEAD with t's alignment carried: a refill
#   moves t to t - ssv(t, n), a multiple of 4 when t is: TALR) -> READY_Y ->
#   rl49 HENDM (the zero block: the look at WEnd) -> ls11 ENDR (nothing
#   deferred: INV's xq) -> stopped, the log kept.
#   DDSUB: dd(a) - dd(b) == dd(a - b). TALQ/TALR: the refilled t's quarter.
#   HDTA/MKHDTA/HEADA.r/HEADA: rl48 HDT/MKHDT/HEAD.r/HEAD (copied) with
#     Sigma qt2. to_nat(t2) == dd(qt2) before the fuel conjunct.
#   ZA: zeros(a + b) == zeros(a) ++ zeros(b). ISE: an empty list is [].
#   CH: m_steps(a, X) == Y gives m_steps(a + b, X) == m_steps(b, Y).
#   ESP(e2, inp, .., hI, h8): ls13 ES(512 + e2, 8, ..).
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

# the look at WEnd
def lend(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}}, x, False{}), CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log))

def ES5(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool, +c3: Nat, +f4: Nat, +o4: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e3: {Tar.m_steps(c3, L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +eH: {L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) == lend(f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log) : Tar.Mt},
    en: L11.ENDT(f4, o4, T2, n2, base2, eof2, "/dev/stdin", x, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match en:
    case (+c5, s5):
      (Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), (k, L11.END.a(
        Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
        Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
        k, L12.ps0(), inp, out, th, tr, mss, log,
        Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, c5))), L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
          Tar.m_steps(Nat.add(C2, Nat.add(c3, c5)), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
          Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
          CH(c1, Nat.add(C2, Nat.add(c3, c5)), L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), e1),
          Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C2, Nat.add(c3, c5)), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
            Tar.m_steps(Nat.add(c3, c5), L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
            Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
            CH(C2, Nat.add(c3, c5), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), e2),
            Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c3, c5), L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
              Tar.m_steps(c5, L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
              Tar.m_steps(c5, lend(f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log)),
              CH(c3, c5, L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), e3),
              Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(c5, y), L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), lend(f4, o4, T2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log), eH)))),
        s5)))

def ES4(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    j2: RL48.SJ(T2, t2, n2, base2, eof2, inp, BL.zeros(Nat.add(512n, e2z))), r2: RL48.RDYH(eof2, t2, n2), +qt2: Nat, +eq2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f3, o2)) == True{} : Bool},
    r3: L6.RDY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match r3:
    case (+c3, r31):
      match r31:
        case (+f4, r32):
          match r32:
            case (+o4, r33):
              match r33:
                case (+e3, +d3):
                  +h2 = Nt.lt.le(RL29.lw(f3, o2), 5n, 2n+RL29.lw(1n+f4, o4), h5, Nt.lt.succ(RL29.lw(f3, o2), 2n+RL29.lw(1n+f4, o4), d3))
                  +hz = RL29.KZF(f4, o4, 0n, Nt.lt.succ(1n, RL29.lw(f4, o4), Nt.lt.k(1n, 1n, RL29.lw(f4, o4), h2)))
                  +eH = Equal.cong(Tar.Go, Tar.Mt, g => Tar.m_turn(g, CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log)),
                    Tar.pl_go(1n+f4, o4, Tar.AcWin{Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}}, x, False{}),
                    Tar.pl_go(f4, o4, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}}, x, False{}),
                    RL49.HENDM(f4, o4, T2, t2, n2, base2, eof2, "/dev/stdin", x, False{}, inp, BL.zeros(Nat.add(512n, e2z)), BL.zeros(e2z), j2, r2, ZA(512n, e2z), qt2, eq2))
                  ES5(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, eof2, c3, f4, o4, e1, e2, e3, eH,
                    L11.ENDR(f4, o4, T2, n2, base2, eof2, "/dev/stdin", x, k, L12.ps0(), inp, out, th, tr, mss, log, HX(x, hx), hz))

def ES3(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    hd: HDTA(f2, o2, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match hd:
    case (+C2, h1):
      match h1:
        case (+f3, h2):
          match h2:
            case (+T2, h3):
              match h3:
                case (+t2, h4):
                  match h4:
                    case (+n2, h5b):
                      match h5b:
                        case (+base2, h6):
                          match h6:
                            case (+eof2, h7):
                              match h7:
                                case (+e2, h8):
                                  match h8:
                                    case (j2, h9):
                                      match h9:
                                        case (r2, h10):
                                          match h10:
                                            case (a2, +d2):
                                              match a2:
                                                case (+qt2, +eq2):
                                                  +hle = Nt.add.le.l(f2, f3, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), d2)
                                                  +h5c = Nt.lt.le2(5n, RL29.lw(f2, o2), RL29.lw(f3, o2), h5, hle)
                                                  ES4(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, C2, f3, T2, t2, n2, base2, eof2, e1, e2, j2, r2, qt2, eq2, hx, h5c,
                                                    L6.READY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log,
                                                      RL29.KZF(f3, o2, 0n, Nt.lt.succ(1n, RL29.lw(f3, o2), Nt.lt.k(4n, 1n, RL29.lw(f3, o2), h5c)))))

# 8 < L < 2 + (1 + A) + B gives 5 < A + B (A, B opaque: B = to_nat(o) xinner(o), rl29's lw)
def AR8(+L: Nat, +A: Nat, +B: Nat, +hf: {Nat.is_lt(8n, L) == True{} : Bool}, +d: {Nat.is_lt(L, 2n+Nat.add(1n+A, B)) == True{} : Bool}) -> {Nat.is_lt(5n, Nat.add(A, B)) == True{} : Bool}:
  Nt.lt.le(L, 8n, 2n+Nat.add(1n+A, B), hf, Nt.lt.succ(L, 2n+Nat.add(1n+A, B), d))

def ES2b(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +hx: {L13.xq(x) == True{} : Bool}, +h5: {Nat.is_lt(5n, RL29.lw(f2, o2)) == True{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    j: RL48.SJ(T, t, n, base, eof, inp, BL.zeros(Nat.add(512n, e2z))))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  ES3(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, e1, hx, h5,
    HEADA(f2, o2, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, BL.zeros(Nat.add(512n, e2z)), hI, h8, qt, eqt, ht, j))

def ES2(+e2z: Nat, +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    j: RL48.SJ(T, t, n, base, eof, inp, BL.zeros(Nat.add(512n, e2z))), +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +hx: {L13.xq(x) == True{} : Bool}, +hf: {Nat.is_lt(8n, RL29.lw(f, o)) == True{} : Bool},
    r: L6.RDY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> WR.RT(WR.RsI{}, [], L13.Lq{f, o, T, t, n, base, eof, x, k}, log, inp, out, th, tr, mss):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +d1):
                  ES2b(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, c1, f2, o2, e1, hx, AR8(RL29.lw(f, o), f2, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), hf, d1), hI, h8, qt, eqt, ht, j)

# INV's window for plain([], z) is the one for zeros(z) (an explicit rewrite:
# the checker overflows converting the two)
def PZ(+z: Nat) -> {CE2.plain([], z) == BL.zeros(z) : List<&2, U32>}:
  {==}

def TRJ(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +inp: List<&2, U32>, +z: Nat, j: RL48.SJ(T, t, n, base, eof, inp, CE2.plain([], z)))
    -> RL48.SJ(T, t, n, base, eof, inp, BL.zeros(z)):
  %PZ(z) : RL48.SJ(T, t, n, base, eof, inp, _)
  j

def ESQ(+e2z: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +B: Nat, +q: L13.Lq, +log: List<&2, Fs.Xe>, i: L13.INV(q, inp, CE2.plain([], Nat.add(512n, e2z)), B), +hf: {Nat.is_lt(8n, L13.qlw(q)) == True{} : Bool})
    -> WR.RT(WR.RsI{}, [], q, log, inp, out, th, tr, mss):
  match q:
    case L13.Lq{+f, +o, +T, +t, +n, +base, +eof, +x, +k}:
      match i:
        case (j, i1):
          match i1:
            case (+ht, i2):
              match i2:
                case (hq, i3):
                  match hq:
                    case (+qt, +eqt):
                      match i3:
                        case (+na, i4):
                          match i4:
                            case (+hx, iv):
                            ES2(e2z, f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, hI, h8, TRJ(T, t, n, base, eof, inp, Nat.add(512n, e2z), j), ht, qt, eqt, hx, hf,
                              L6.READY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log,
                                RL29.KZF(f, o, 0n, Nt.lt.succ(1n, RL29.lw(f, o), Nt.lt.k(7n, 1n, RL29.lw(f, o), hf)))))

# ls13's ES at z = 512 + e2z, E = 8
def ESP(+e2z: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +B: Nat) -> WR.ES(WR.RsI{}, Nat.add(512n, e2z), 8n, B, inp, out, th, tr, mss):
  q => log => i => hf => ESQ(e2z, inp, out, th, tr, mss, hI, h8, B, q, log, i, hf)
