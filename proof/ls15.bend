# tar t (run_list), part 15: a member's head, from ls13's look at WHead{t}
# to x_begin's QEntry (rl51 XQE), under OqY / ps0 on the standard input.
#   READY_Y (ls6) -> HEADA (ls14: rl48 HEAD with t's alignment) -> READY_Y
#   -> at the ready look either the direct read (rl52 DIRECT: the window
#   holds the head whole, rl49 FITQ) or the streamed pax read (PXH, a named
#   hypothesis for bridge-pax's exit lemma: rl51 HX at the same look when
#   the head is NOT held whole, at cost 3 + RP7.pc(h), bridge-pax's
#   RP13.PXH_FINAL; the direct read costs 1 and is weakened to it).
#   PXH(h, c): bridge-pax's streamed read as a type (ready look, eof
#     False, n < t + |head h|) -> rl51 HX(.., h, Q, c).
#   RH: the ready look -> HX(.., 3 + RP7.pc(h)) (DIRECT weakened by HXW,
#     or PXH).
#   MHT(.., h, Q, c): from ls13's look, C steps to XQE's turn, the window
#     from off + 512 holding Q (rl45 WJ), off + 512 no wrap, base and off
#     multiples of 4, na2 = or(eof2, n2 == wcap) (rl51 HX's), lw down by at most c.
#   FH*: the fuel chain (a = lw at the look, b, b2, d = lw at the ready
#     look's f4): 5 + L < a gives the KZFs and HX's fuel, and a < 5 + c_h + e.
#   HDM(.., j, ht, qt, h, hS, header facts, px, hf: 4 + (3 + P) < lw) :
#     MHT(.., h, Q, 4 + (3 + P)),  P = RP7.pc(h) (the FH* lemmas at L = 2 + P).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rx0.bend as RX0
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl49.bend as RL49
import ./rl51.bend as RL51
import ./rl52.bend as RL52
import ./ce3.bend as CE3
import ./ls1.bend as L1
import ./ls6.bend as L6
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./ls14.bend as L14
import ./rl54.bend as RL54
import ./rp7.bend as RP7
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# |str_bytes(head h)|
def hl(+h: Hd.Mh) -> Nat:
  Pk.lenn(BL.str_bytes(Hd.head(h)))

# bridge-pax's streamed read, as a hypothesis (until its exit lemma lands)
def PXH(+h: Hd.Mh, +c: Nat) -> Type:
  @+f: Nat -> @+o: U64.U64 -> @+T: Arr.D.BT -> @+t: U32 -> @+n: U32 -> @+base: U64.U64 -> @+x: Tar.Xs -> @+k: U32 ->
  @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 -> @+tr: List<&2, Ft.Ev> -> @+mss: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> ->
  @+hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool} -> @+h8: {RL40.m8(inp) == inp : List<&2, U32>} ->
  @+S: List<&2, U32> -> @+Q: List<&2, U32> ->
  @j: RL48.SJ(T, t, n, base, False{}, inp, S) -> @rd: RL48.RDYH(False{}, t, n) ->
  @+hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>} ->
  @+q: Nat -> @+eq: {U32.to_nat(t) == RL41.dd(q) : Nat} ->
  @+na: {U32.is_eq(n, Tar.wcap()) == True{} : Bool} ->
  @+hnf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), hl(h))) == True{} : Bool} ->
  @+hon: {Tar.xs_on(x) == True{} : Bool} -> @+hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>} ->
  @+hf: {Nat.is_lt(c, RL29.lw(1n+f, o)) == True{} : Bool} ->
  RL51.HX(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, c)

# eof False: split on the fit
def RHF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    b: Bool, +hb: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), hl(h))) == b : Bool},
    j: RL48.SJ(T, t, n, base, False{}, inp, S), rd: RL48.RDYH(False{}, t, n),
    +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>}, +q: Nat, +eq: {U32.to_nat(t) == RL41.dd(q) : Nat}, +na: {U32.is_eq(n, Tar.wcap()) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool},
    +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hp: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool},
    +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    px: PXH(h, 3n+RP7.pc(h)), +hf: {Nat.is_lt(3n+RP7.pc(h), RL29.lw(1n+f, o)) == True{} : Bool})
    -> RL51.HX(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 3n+RP7.pc(h)):
  match b:
    case True{}:
      px(f, o, T, t, n, base, x, k, inp, out, th, tr, mss, log, hI, h8, S, Q, j, rd, hS, q, eq, na, hb, hon, hg, hf)
    case False{}:
      RL51.HXW(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 1n, 3n+RP7.pc(h), {==},
        RL52.DIRECT(f, o, T, t, n, base, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, S, Q, j, rd, h, hS, q, eq, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, hb, na))

# the ready look -> HX at cost 3 + RP7.pc(h)
def RH(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    j: RL48.SJ(T, t, n, base, eof, inp, S), rd: RL48.RDYH(eof, t, n),
    +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>}, +q: Nat, +eq: {U32.to_nat(t) == RL41.dd(q) : Nat}, +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool},
    +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hp: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool},
    +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    px: PXH(h, 3n+RP7.pc(h)), +hf: {Nat.is_lt(3n+RP7.pc(h), RL29.lw(1n+f, o)) == True{} : Bool})
    -> RL51.HX(f, o, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 3n+RP7.pc(h)):
  match eof:
    case True{}:
      RL51.HXW(f, o, T, t, n, base, True{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, 1n, 3n+RP7.pc(h), {==},
        RL52.DIRECT(f, o, T, t, n, base, True{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, S, Q, j, rd, h, hS, q, eq, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, Unit{}, na))
    case False{}:
      RHF(f, o, T, t, n, base, x, k, inp, out, th, tr, mss, log, S, Q, h, hI, h8, Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), hl(h))), {==},
        j, rd, hS, q, eq, na, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, px, hf)

# The look -> XQE
# ---------------

def MHT(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 => Sigma<&1, &1, U32, off => Sigma<&1, &1, U32, g => Sigma<&1, &1, List<&2, Tar.Kv>, kv =>
  Sigma<&1, &1, {Tar.m_steps(C, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, f2, o2, x, False{}, off, n2, g, kv), CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log)) : Tar.Mt}, e =>
  Sigma<&1, &1, RL45.WJ(T2, (off + 512 : U32), n2, base2, eof2, inp, Q), w =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, ho =>
  Sigma<&1, &1, {Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, na2 =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {U64.to_nat(base2) == RL41.dd(q) : Nat}>, hq =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, qo => {U32.to_nat(off) == RL41.dd(qo) : Nat}>, hqo =>
  {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool}>>>>>>>>>>>>>>>>

# Fuel
# ----

# a <= 4 + d from the chain
def FHA(+a: Nat, +b: Nat, +b2: Nat, +d: Nat,
    +d1: {Nat.is_lt(a, 2n+(1n+b)) == True{} : Bool}, +d2: {Nat.is_lt(b, 1n+b2) == True{} : Bool}, +d3: {Nat.is_lt(b2, 2n+(1n+d)) == True{} : Bool})
    -> {Nat.is_lt(a, 1n+(4n+d)) == True{} : Bool}:
  Nt.le.trans(a, 2n+b2, 4n+d, Nt.le.trans(a, 2n+b, 2n+b2, d1, d2), d3)

# 0 < b2 for the second READY_Y
def FHB(+a: Nat, +b: Nat, +b2: Nat, +L: Nat,
    +d1: {Nat.is_lt(a, 2n+(1n+b)) == True{} : Bool}, +d2: {Nat.is_lt(b, 1n+b2) == True{} : Bool}, +hf: {Nat.is_lt(5n+L, a) == True{} : Bool})
    -> {Nat.is_lt(0n, b2) == True{} : Bool}:
  +h1 = Nt.lt.le(a, 5n+L, 2n+b2, hf, Nt.le.trans(a, 2n+b, 2n+b2, d1, d2))
  Nt.le.lt(0n, 3n+L, b2, {==}, h1)

# HX's fuel at the ready look: 1 + L < 1 + d
def FHC(+a: Nat, +d: Nat, +L: Nat, +h4: {Nat.is_lt(a, 1n+(4n+d)) == True{} : Bool}, +hf: {Nat.is_lt(5n+L, a) == True{} : Bool})
    -> {Nat.is_lt(1n+L, 1n+d) == True{} : Bool}:
  Nt.lt.k(1n, L, d, Nt.lt.le(a, 5n+L, 4n+d, hf, h4))

# the whole cost
def FHD(+a: Nat, +d: Nat, +ch: Nat, +e: Nat, +h4: {Nat.is_lt(a, 1n+(4n+d)) == True{} : Bool}, +hl4: {Nat.is_lt(1n+d, 1n+Nat.add(ch, e)) == True{} : Bool})
    -> {Nat.is_lt(a, 1n+Nat.add(Nat.add(4n, ch), e)) == True{} : Bool}:
  Nt.lt.le2(a, 5n+d, 5n+Nat.add(ch, e), h4, Nt.lt.succ(d, Nat.add(ch, e), hl4))

# 0 < a from 5 + L < a
def FH0(+a: Nat, +L: Nat, +hf: {Nat.is_lt(5n+L, a) == True{} : Bool}) -> {Nat.is_lt(1n, 1n+a) == True{} : Bool}:
  Nt.le.lt(0n, 5n+L, a, {==}, hf)

# The composition
# ---------------

def MH5(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +h: Hd.Mh, +Q: List<&2, U32>, +ch: Nat,
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool, +c3: Nat, +f4: Nat, +o4: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e3: {Tar.m_steps(c3, L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +h4: {Nat.is_lt(RL29.lw(f, o), 1n+(4n+RL29.lw(f4, o4))) == True{} : Bool},
    hx: RL51.HX(f4, o4, T2, t2, n2, base2, eof2, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, h, Q, ch))
    -> MHT(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, h, Q, Nat.add(4n, ch)):
  match hx:
    case (+C4, r1):
      match r1:
        case (+f5, r2):
          match r2:
            case (+o5, r3):
              match r3:
                case (+T5, r4):
                  match r4:
                    case (+n5, r5):
                      match r5:
                        case (+base5, r6):
                          match r6:
                            case (+eof5, r7):
                              match r7:
                                case (+off, r8):
                                  match r8:
                                    case (+g, r9):
                                      match r9:
                                        case (+kv, r10):
                                          match r10:
                                            case (+e4, r11):
                                              match r11:
                                                case (w, r12):
                                                  match r12:
                                                    case (+ho, r13a):
                                                      match r13a:
                                                        case (+na5, r13):
                                                          match r13:
                                                            case (hq, r14):
                                                              match r14:
                                                                case (hqo, +hl4):
                                                                  (Nat.add(c1, Nat.add(C2, Nat.add(c3, C4))), (f5, (o5, (T5, (n5, (base5, (eof5, (off, (g, (kv,
                                                                    (Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c1, Nat.add(C2, Nat.add(c3, C4))), L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
                                                                      Tar.m_steps(Nat.add(C2, Nat.add(c3, C4)), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
                                                                      Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T5), Tar.CIn{n5, base5, eof5, "/dev/stdin"}, f5, o5, x, False{}, off, n5, g, kv), CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log)),
                                                                      L14.CH(c1, Nat.add(C2, Nat.add(c3, C4)), L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), e1),
                                                                      Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C2, Nat.add(c3, C4)), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)),
                                                                        Tar.m_steps(Nat.add(c3, C4), L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
                                                                        Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T5), Tar.CIn{n5, base5, eof5, "/dev/stdin"}, f5, o5, x, False{}, off, n5, g, kv), CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log)),
                                                                        L14.CH(C2, Nat.add(c3, C4), L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log), L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), e2),
                                                                        Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(c3, C4), L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
                                                                          Tar.m_steps(C4, L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log)),
                                                                          Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T5), Tar.CIn{n5, base5, eof5, "/dev/stdin"}, f5, o5, x, False{}, off, n5, g, kv), CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log)),
                                                                          L14.CH(c3, C4, L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), L13.look(L13.Lq{1n+f4, o4, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log), e3),
                                                                          e4))),
                                                                    (w, (ho, (na5, (hq, (hqo, FHD(RL29.lw(f, o), RL29.lw(f4, o4), ch, RL29.lw(f5, o5), h4, hl4)))))))))))))))))

# after HEADA: the second READY_Y and the ready look
def MH4(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +c1: Nat, +f2: Nat, +o2: U64.U64, +C2: Nat, +f3: Nat, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +eof2: Bool,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +e2: {Tar.m_steps(C2, L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{f3, o2, T2, t2, n2, base2, eof2, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    j2: RL48.SJ(T2, t2, n2, base2, eof2, inp, S), r2: RL48.RDYH(eof2, t2, n2), +qt2: Nat, +eq2: {U32.to_nat(t2) == RL41.dd(qt2) : Nat},
    +na2: {Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{} : Bool},
    +d1: {Nat.is_lt(RL29.lw(f, o), 2n+(1n+RL29.lw(f2, o2))) == True{} : Bool}, +d2: {Nat.is_lt(RL29.lw(f2, o2), 1n+RL29.lw(f3, o2)) == True{} : Bool},
    +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool},
    +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hp: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool},
    +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    px: PXH(h, 3n+RP7.pc(h)), +hf: {Nat.is_lt(Nat.add(4n, 3n+RP7.pc(h)), RL29.lw(f, o)) == True{} : Bool},
    r3: L6.RDY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> MHT(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, h, Q, Nat.add(4n, 3n+RP7.pc(h))):
  match r3:
    case (+c3, r31):
      match r31:
        case (+f4, r32):
          match r32:
            case (+o4, r33):
              match r33:
                case (+e3, +d3):
                  +h4 = FHA(RL29.lw(f, o), RL29.lw(f2, o2), RL29.lw(f3, o2), RL29.lw(f4, o4), d1, d2, d3)
                  MH5(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, h, Q, 3n+RP7.pc(h), c1, f2, o2, C2, f3, T2, t2, n2, base2, eof2, c3, f4, o4, e1, e2, e3, h4,
                    RH(f4, o4, T2, t2, n2, base2, eof2, x, k, inp, out, th, tr, mss, log, S, Q, h, hI, h8, j2, r2, hS, qt2, eq2, na2, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, px,
                      FHC(RL29.lw(f, o), RL29.lw(f4, o4), 2n+RP7.pc(h), h4, hf)))

# after the first READY_Y: HEADA
def MH3(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +c1: Nat, +f2: Nat, +o2: U64.U64,
    +e1: {Tar.m_steps(c1, L13.look(L13.Lq{f, o, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log)) == L13.look(L13.Lq{1n+f2, o2, T, t, n, base, eof, x, k}, inp, out, th, tr, mss, log) : Tar.Mt},
    +d1: {Nat.is_lt(RL29.lw(f, o), 2n+(1n+RL29.lw(f2, o2))) == True{} : Bool},
    +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool},
    +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hp: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool},
    +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    px: PXH(h, 3n+RP7.pc(h)), +hf: {Nat.is_lt(Nat.add(4n, 3n+RP7.pc(h)), RL29.lw(f, o)) == True{} : Bool},
    hd: RL54.HDTN(f2, o2, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, S))
    -> MHT(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, h, Q, Nat.add(4n, 3n+RP7.pc(h))):
  match hd:
    case (+C2, y1):
      match y1:
        case (+f3, y2):
          match y2:
            case (+T2, y3):
              match y3:
                case (+t2, y4):
                  match y4:
                    case (+n2, y5):
                      match y5:
                        case (+base2, y6):
                          match y6:
                            case (+eof2, y7):
                              match y7:
                                case (+e2, y8):
                                  match y8:
                                    case (j2, y9):
                                      match y9:
                                        case (r2, y10):
                                          match y10:
                                            case (a2, y11):
                                              match a2:
                                               case (+qt2, +eq2):
                                                match y11:
                                                 case (+na2, +dd2):
                                                  +d2 = Nt.add.le.l(f2, f3, Nat.mul(U64.to_nat(o2), Tar.xinner(o2)), dd2)
                                                  +hb2 = FHB(RL29.lw(f, o), RL29.lw(f2, o2), RL29.lw(f3, o2), 2n+RP7.pc(h), d1, d2, hf)
                                                  MH4(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, S, Q, h, hI, h8, c1, f2, o2, C2, f3, T2, t2, n2, base2, eof2, e1, e2, j2, r2, qt2, eq2, na2, d1, d2,
                                                    hS, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, px, hf,
                                                    L6.READY_Y(f3, o2, Tar.WHead{t2}, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log,
                                                      RL29.KZF(f3, o2, 0n, hb2)))

def MH2(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    j: RL48.SJ(T, t, n, base, eof, inp, S), +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool},
    +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool},
    +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hp: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool},
    +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    px: PXH(h, 3n+RP7.pc(h)), +hf: {Nat.is_lt(Nat.add(4n, 3n+RP7.pc(h)), RL29.lw(f, o)) == True{} : Bool},
    r: L6.RDY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log))
    -> MHT(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, h, Q, Nat.add(4n, 3n+RP7.pc(h))):
  match r:
    case (+c1, r1):
      match r1:
        case (+f2, r2):
          match r2:
            case (+o2, r3):
              match r3:
                case (+e1, +d1):
                  MH3(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, S, Q, h, hI, h8, c1, f2, o2, e1, d1, hS, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, px, hf,
                    RL54.HEADN(f2, o2, T, t, n, base, eof, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), inp, out, th, tr, mss, log, S, hI, h8, qt, eqt, ht, na, j))

# HDM: a member's head from ls13's look
def HDM(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +eof: Bool, +x: Tar.Xs, +k: U32,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +S: List<&2, U32>, +Q: List<&2, U32>, +h: Hd.Mh,
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    j: RL48.SJ(T, t, n, base, eof, inp, S), +ht: {Nat.is_lt(U32.to_nat(t), 512n+U32.to_nat(n)) == True{} : Bool},
    +qt: Nat, +eqt: {U32.to_nat(t) == RL41.dd(qt) : Nat}, +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool},
    +hS: {S == BL.app(BL.str_bytes(Hd.head(h)), Q) : List<&2, U32>},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {UT.h_okn(N, h) == True{} : Bool}, +mok: {RX0.mok(h) == True{} : Bool},
    +hm: {Tar.meta_kind(UT.mh_kind(h)) == False{} : Bool}, +hp: {U32.is_lt(65536, Ustar.slen(UT.mh_path(h), 0)) == False{} : Bool},
    +kb: {U32.is_eq(UT.mh_kind(h), Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>},
    +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat},
    px: PXH(h, 3n+RP7.pc(h)), +hf: {Nat.is_lt(Nat.add(4n, 3n+RP7.pc(h)), RL29.lw(f, o)) == True{} : Bool})
    -> MHT(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, h, Q, Nat.add(4n, 3n+RP7.pc(h))):
  MH2(f, o, T, t, n, base, eof, x, k, inp, out, th, tr, mss, log, S, Q, h, hI, h8, j, ht, qt, eqt, na, hS, N, eN, ok, mok, hm, hp, kb, hon, hg, U, eU, px, hf,
    L6.READY_Y(f, o, Tar.WHead{t}, Arr.AR.toArr(T), Tar.CIn{n, base, eof, "/dev/stdin"}, x, False{}, k, L12.ps0(), inp, out, th, tr, mss, log,
      RL29.KZF(f, o, 0n, FH0(RL29.lw(f, o), 2n+RP7.pc(h), hf))))
