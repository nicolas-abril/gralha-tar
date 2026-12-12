# bridge-xgz 7, layer 21: tar t (run_list) over a gzip'd standard input,
# the walk's invariant and its run over the members (ls13 INV / RUN's twin
# on the gzip source; xg15 GINV / GRUN's twin under OqY, the list's oracle).
#   Lz: the look's Data (ls13 Lq with the reader's base b and moves c in
#     place of CIn's base; OqY's counter k). The reader's state gs (Rr.Gs,
#     not Data) is passed beside it.
#   THE LOOK (written out, as xg15 GL):
#     LL(q, gs, log) := Tar.m_turn(Tar.pl_go(lf(q), lo(q), Tar.AcWin{Tar.WHead{lt(q)},
#       Arr.AR.toArr(lT(q)), Tar.CGz{gs, ln(q), le(q), "/dev/stdin"}}, lx(q), False{}),
#       CE3.mwy(lk(q), L12.ps0(), z, out, th, tr, mss, log))   (the input is z itself)
#   LGINV(q, gs, z, D, S, Bp): xg3 GQ<False, z, D, GWin{toArr T, n, eof, gs},
#     b, c>, drop(D, b + t) == S, 4 | b, 4 | t, ls13 xq(x) and xv(x, Bp).
#   lpot(q) = (c + c) + lw(f, o) (xg15 gpot).
#   LGRT(ms, q, gs, log, ..): C steps to a stopped Mt whose log is
#     reverse.go(rdall ms, log) (ls13 RT).
#   LGMS(m, t, zz, c, A, Bp, ..): from any look with LGINV for plain(m <>
#     t, zz) and c + A < lpot(q): xg4 SE(C) to a look at Con{rd m, log}
#     with LGINV for plain(t, zz), lpot(q) <= c + lpot(q2).
#   LGES(zz, A, Bp, ..): from any look with LGINV for plain([], zz) and A +
#     8 < lpot(q): LGRT([], ..). LGES_P proves it at zz = 512 + e (xg16 HE
#     with os := OqY{k}, R := 0: the zero block, then ls11 FIN0 / STOPE).
#   LGHYP(ms, cs, ..): one LGMS per member; LGRUN: fs(cs, A + 8) < lpot(q)
#     gives LGRT(ms, q, ..) (ls13 RUN).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl41.bend as RL41
import ./rl53.bend as RL53
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce3.bend as CE3
import ./ls11.bend as L11
import ./ls12.bend as L12
import ./ls13.bend as L13
import ./xg3.bend as XG3
import ./xg4.bend as XG4
import ./xg15.bend as XG15
import ./xg16.bend as XG16
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/gzip-frame/SPEC.bend as Gz
import ../../bend2-libs/gzip-frame/reader.bend as Rr
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64

type Lz is Data:
  Lz{f: Nat, o: U64.U64, T: Arr.D.BT, t: U32, n: U32, b: U64.U64, eof: Bool, c: Nat, x: Tar.Xs, k: U32}

# Exported: the fields
def lf(q: Lz) -> Nat:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      f

def lo(q: Lz) -> U64.U64:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      o

def lT(q: Lz) -> Arr.D.BT:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      T

def lt(q: Lz) -> U32:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      t

def ln(q: Lz) -> U32:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      n

def le(q: Lz) -> Bool:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      eof

def lx(q: Lz) -> Tar.Xs:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      x

def lk(q: Lz) -> U32:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      k

# Exported: the potential
def lpot(q: Lz) -> Nat:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      Nat.add(Nat.add(c, c), RL29.lw(f, o))

# Exported: the invariant at a look
def LGINV(q: Lz, gs: Rr.Gs, +z: List<&2, U32>, +D: List<&2, U32>, +S: List<&2, U32>, +Bp: Nat) -> Type:
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      Sigma<&1, &1, XG3.GQ<False{}, z, D, Rr.GWin{Arr.AR.toArr(T), n, eof, gs}, b, c>, g =>
      Sigma<&1, &1, {List.drop(&2, U32, D, Nat.add(U64.to_nat(b), U32.to_nat(t))) == S : List<&2, U32>}, hS =>
      Sigma<&1, &1, Sigma<&1, &1, Nat, qb => {U64.to_nat(b) == RL41.dd(qb) : Nat}>, ab =>
      Sigma<&1, &1, Sigma<&1, &1, Nat, qt => {U32.to_nat(t) == RL41.dd(qt) : Nat}>, at =>
      Sigma<&1, &1, {L13.xq(x) == True{} : Bool}, hx =>
      L13.xv(x, Bp)>>>>>

# Exported: the run from a look
def LGRT(+ms: List<&2, CE1.Mm>, +q: Lz, -gs: Rr.Gs, +log: List<&2, Fs.Xe>, +z: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, U32, k2 =>
    L11.STT(k2, L12.ps0(), z, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(ms), log),
      Tar.m_steps(C, Tar.m_turn(Tar.pl_go(lf(q), lo(q), Tar.AcWin{Tar.WHead{lt(q)}, Arr.AR.toArr(lT(q)), Tar.CGz{gs, ln(q), le(q), "/dev/stdin"}}, lx(q), False{}), CE3.mwy(lk(q), L12.ps0(), z, out, th, tr, mss, log))))>>

# Exported: one member's steps
def LGMST(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +zz: Nat, +c: Nat, +Bp: Nat, +q: Lz, -gs: Rr.Gs, +log: List<&2, Fs.Xe>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Lz, q2 => Sigma<&1, &1, Rr.Gs, gs2 =>
  Sigma<&1, &1, XG4.SE(C, Tar.m_turn(Tar.pl_go(lf(q), lo(q), Tar.AcWin{Tar.WHead{lt(q)}, Arr.AR.toArr(lT(q)), Tar.CGz{gs, ln(q), le(q), "/dev/stdin"}}, lx(q), False{}), CE3.mwy(lk(q), L12.ps0(), z, out, th, tr, mss, log)),
    Tar.m_turn(Tar.pl_go(lf(q2), lo(q2), Tar.AcWin{Tar.WHead{lt(q2)}, Arr.AR.toArr(lT(q2)), Tar.CGz{gs2, ln(q2), le(q2), "/dev/stdin"}}, lx(q2), False{}), CE3.mwy(lk(q2), L12.ps0(), z, out, th, tr, mss, Con{CE1.rd(m), log}))), e =>
  Sigma<&1, &1, LGINV(q2, gs2, z, D, CE2.plain(t, zz), Bp), i2 =>
  {Nat.is_lt(lpot(q), 1n+Nat.add(c, lpot(q2))) == True{} : Bool}>>>>>

# Exported: the member step (typed; the gzip twin of ls19 / ls21's MS)
def LGMS(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +zz: Nat, +c: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: Lz -> @gs: Rr.Gs -> @+log: List<&2, Fs.Xe> -> @i: LGINV(q, gs, z, D, CE2.plain(Con{m, t}, zz), Bp) ->
  @+hf: {Nat.is_lt(Nat.add(c, A), lpot(q)) == True{} : Bool} -> LGMST(m, t, zz, c, Bp, q, gs, log, z, D, out, th, tr, mss)

# Exported: the end (LGES_P proves it)
def LGES(+zz: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  @+q: Lz -> @gs: Rr.Gs -> @+log: List<&2, Fs.Xe> -> @i: LGINV(q, gs, z, D, CE2.plain([], zz), Bp) ->
  @+hf: {Nat.is_lt(Nat.add(A, 8n), lpot(q)) == True{} : Bool} -> LGRT([], q, gs, log, z, out, th, tr, mss)

# Exported: the members' steps
def LGHYP(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +zz: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>) -> Type:
  match ms, cs:
    case Nil{}, Nil{}:
      Unit
    case Nil{}, Con{c, r}:
      Empty
    case Con{m, t}, Nil{}:
      Empty
    case Con{+m, +t}, Con{+c, r}:
      Sigma<&1, &1, LGMS(m, t, zz, c, A, Bp, z, D, out, th, tr, mss), s => LGHYP(t, r, zz, A, Bp, z, D, out, th, tr, mss)>

# c + R < L and A + 8 <= R: c + A < L
def FA0(+c: Nat, +R: Nat, +L: Nat, +A: Nat, +hR: {Nat.is_lt(Nat.add(A, 8n), 1n+R) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(c, R), L) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(c, A), L) == True{} : Bool}:
  +hA = Nt.le.trans(A, Nat.add(A, 8n), R, Nt.le.addr(A, 8n), hR)
  Nt.le.lt(Nat.add(c, A), Nat.add(c, R), L, Nt.add.le.r(c, A, R, hA), h)

# the member's steps, then the rest's run
def STEP2(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +q: Lz, -gs: Rr.Gs, +log: List<&2, Fs.Xe>, +z: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +C1: Nat, +q2: Lz, -gs2: Rr.Gs,
    e: XG4.SE(C1, Tar.m_turn(Tar.pl_go(lf(q), lo(q), Tar.AcWin{Tar.WHead{lt(q)}, Arr.AR.toArr(lT(q)), Tar.CGz{gs, ln(q), le(q), "/dev/stdin"}}, lx(q), False{}), CE3.mwy(lk(q), L12.ps0(), z, out, th, tr, mss, log)),
      Tar.m_turn(Tar.pl_go(lf(q2), lo(q2), Tar.AcWin{Tar.WHead{lt(q2)}, Arr.AR.toArr(lT(q2)), Tar.CGz{gs2, ln(q2), le(q2), "/dev/stdin"}}, lx(q2), False{}), CE3.mwy(lk(q2), L12.ps0(), z, out, th, tr, mss, Con{CE1.rd(m), log}))),
    r: LGRT(t, q2, gs2, Con{CE1.rd(m), log}, z, out, th, tr, mss)) -> LGRT(Con{m, t}, q, gs, log, z, out, th, tr, mss):
  match r:
    case (+C2, r1):
      match r1:
        case (+k2, s):
          (Nat.add(C1, C2), (k2, L11.END.a(
            Tar.m_steps(Nat.add(C1, C2), Tar.m_turn(Tar.pl_go(lf(q), lo(q), Tar.AcWin{Tar.WHead{lt(q)}, Arr.AR.toArr(lT(q)), Tar.CGz{gs, ln(q), le(q), "/dev/stdin"}}, lx(q), False{}), CE3.mwy(lk(q), L12.ps0(), z, out, th, tr, mss, log))),
            Tar.m_steps(C2, Tar.m_turn(Tar.pl_go(lf(q2), lo(q2), Tar.AcWin{Tar.WHead{lt(q2)}, Arr.AR.toArr(lT(q2)), Tar.CGz{gs2, ln(q2), le(q2), "/dev/stdin"}}, lx(q2), False{}), CE3.mwy(lk(q2), L12.ps0(), z, out, th, tr, mss, Con{CE1.rd(m), log}))),
            k2, L12.ps0(), z, out, th, tr, mss, List.reverse.go(&2, Fs.Xe, CE2.rdall(t), Con{CE1.rd(m), log}), e(C2), s)))

def STEP(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +zz: Nat, +c: Nat, +Bp: Nat, +R: Nat, +q: Lz, -gs: Rr.Gs, +log: List<&2, Fs.Xe>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    mst: LGMST(m, t, zz, c, Bp, q, gs, log, z, D, out, th, tr, mss), +hf: {Nat.is_lt(Nat.add(c, R), lpot(q)) == True{} : Bool},
    k: @+q2: Lz -> @gs2: Rr.Gs -> @+log2: List<&2, Fs.Xe> -> @i2: LGINV(q2, gs2, z, D, CE2.plain(t, zz), Bp) -> @+hf2: {Nat.is_lt(R, lpot(q2)) == True{} : Bool} -> LGRT(t, q2, gs2, log2, z, out, th, tr, mss))
    -> LGRT(Con{m, t}, q, gs, log, z, out, th, tr, mss):
  match mst:
    case (+C1, m1):
      match m1:
        case (+q2, m2):
          match m2:
            case (gs2, m3):
              match m3:
                case (e, m4):
                  match m4:
                    case (i2, +d):
                      STEP2(m, t, q, gs, log, z, out, th, tr, mss, C1, q2, gs2, e,
                        k(q2, gs2, Con{CE1.rd(m), log}, i2, L13.SND(c, R, lpot(q), lpot(q2), hf, d)))

# Exported: the run over the members, then the end
def LGRUN(ms: List<&2, CE1.Mm>, cs: List<&2, Nat>, +zz: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +q: Lz, gs: Rr.Gs, +log: List<&2, Fs.Xe>, H: LGHYP(ms, cs, zz, A, Bp, z, D, out, th, tr, mss), es: LGES(zz, A, Bp, z, D, out, th, tr, mss),
    i: LGINV(q, gs, z, D, CE2.plain(ms, zz), Bp), +hf: {Nat.is_lt(RL53.fs(cs, Nat.add(A, 8n)), lpot(q)) == True{} : Bool}) -> LGRT(ms, q, gs, log, z, out, th, tr, mss):
  match ms, cs:
    case Nil{}, Nil{}:
      es(q, gs, log, i, hf)
    case Nil{}, Con{c, r}:
      match H:
    case Con{m, t}, Nil{}:
      match H:
    case Con{+m, +t}, Con{+c, +r}:
      match H:
        case (s, hr):
          +R = RL53.fs(r, Nat.add(A, 8n))
          STEP(m, t, zz, c, Bp, R, q, gs, log, z, D, out, th, tr, mss,
            s(q, gs, log, i, FA0(c, R, lpot(q), A, XG15.FSE(r, Nat.add(A, 8n)), hf)), hf,
            q2 => gs2 => log2 => i2 => hf2 => LGRUN(t, r, zz, A, Bp, z, D, out, th, tr, mss, q2, gs2, log2, hr, es, i2, hf2))

# The end
# -------

# A + 8 < P gives (A + 8) + 0 < P
def F80(+A: Nat, +P: Nat, +h: {Nat.is_lt(Nat.add(A, 8n), P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(A, 8n), 0n), P) == True{} : Bool}:
  RL53.RWLT(Nat.add(A, 8n), Nat.add(Nat.add(A, 8n), 0n), P, P, Equal.sym(Nat, Nat.add(Nat.add(A, 8n), 0n), Nat.add(A, 8n), Arr.C4.Nat.add_zero(Nat.add(A, 8n))), {==}, h)

# HE's x_fin turn, then the stop (nothing deferred), the log kept
def LGES.r(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +b: U64.U64, +eof: Bool, +c: Nat, -gs: Rr.Gs, +x: Tar.Xs, +k: U32, +log: List<&2, Fs.Xe>,
    +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hx: {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>},
    r: XG16.HEZ(f, o, t, T, n, eof, gs, 0n, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), z, z, D, out, th, tr, mss, log))
    -> LGRT([], Lz{f, o, T, t, n, b, eof, c, x, k}, gs, log, z, out, th, tr, mss):
  match r:
    case (+C, r1):
      match r1:
        case (+f4, r2):
          match r2:
            case (+o4, r3):
              match r3:
                case (se, +hR):
                  (Nat.add(C, 0n), (k, L11.END.a(
                    Tar.m_steps(Nat.add(C, 0n), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, "/dev/stdin"}}, x, False{}), CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log))),
                    Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log)),
                    k, L12.ps0(), z, out, th, tr, mss, log,
                    Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(C, 0n), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CGz{gs, n, eof, "/dev/stdin"}}, x, False{}), CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log))),
                      Tar.m_turn(Tar.x_fin(x, "", f4, o4), CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log)),
                      Tar.m_turn(Tar.x_end(True{}, Tar.xs_is_bad(Tar.xs_no_defer(x)), ""), CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log)),
                      se(0n), L11.FIN0(x, f4, o4, CE3.mwy(k, L12.ps0(), z, out, th, tr, mss, log), hx)),
                    L11.STOPE(Tar.xs_is_bad(Tar.xs_no_defer(x)), k, L12.ps0(), z, out, th, tr, mss, log))))

def LEM(l: List<&2, Tar.Dm>, h: {List.is_empty(&2, Tar.Dm, l) == True{} : Bool}) -> {l == [] : List<&2, Tar.Dm>}:
  match l:
    case Nil{}:
      {==}
    case Con{d, t}:
      Arr.C1.Bool.clash.ft({l == [] : List<&2, Tar.Dm>}, h)

# xq(x) gives nothing deferred (ls14 HX)
def HXQ(+x: Tar.Xs, +h: {L13.xq(x) == True{} : Bool}) -> {Tar.xs_take_defer(x) == [] : List<&2, Tar.Dm>}:
  LEM(Tar.xs_take_defer(x), Arr.BP.and.r(Bool.not(Tar.xs_root(x)), List.is_empty(&2, Tar.Dm, Tar.xs_take_defer(x)), h))

# the end at a look whose b, c are the reader's: LGINV taken apart, xg16 HE
def LGES.k(+e: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n), Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) : Nat},
    +gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool},
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +b: U64.U64, +eof: Bool, +c: Nat, +x: Tar.Xs, +k: U32, gs: Rr.Gs, +log: List<&2, Fs.Xe>,
    i: LGINV(Lz{f, o, T, t, n, b, eof, c, x, k}, gs, z, D, CE2.plain([], Nat.add(512n, e)), Bp),
    +hf: {Nat.is_lt(Nat.add(A, 8n), lpot(Lz{f, o, T, t, n, b, eof, c, x, k})) == True{} : Bool})
    -> LGRT([], Lz{f, o, T, t, n, b, eof, c, x, k}, gs, log, z, out, th, tr, mss):
  match i:
    case (g, i1):
      match i1:
        case (+hS, i2):
          match i2:
            case (ab, i3):
              match ab:
                case (+qb, +eb):
                  match i3:
                    case (at, i4):
                      match at:
                        case (+qt, +et):
                          match i4:
                            case (+hx, xv):
                              LGES.r(f, o, T, t, n, b, eof, c, gs, x, k, log, z, D, out, th, tr, mss, HXQ(x, hx),
                                XG16.HE(f, o, t, T, n, eof, gs, b, c, 0n, A, False{}, "/dev/stdin", x, False{}, Tar.OqY{k}, L12.ps0(), z, z, D, out, th, tr, mss, log,
                                  gzv, hz, {==}, {==}, hI, eA, e, g, qb, eb, qt, et, hS, F80(A, Nat.add(Nat.add(c, c), RL29.lw(f, o)), hf)))

# the look's fields taken apart
def LGES.q(+e: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n), Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) : Nat},
    +gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool},
    +q: Lz, gs: Rr.Gs, +log: List<&2, Fs.Xe>, i: LGINV(q, gs, z, D, CE2.plain([], Nat.add(512n, e)), Bp),
    +hf: {Nat.is_lt(Nat.add(A, 8n), lpot(q)) == True{} : Bool}) -> LGRT([], q, gs, log, z, out, th, tr, mss):
  match q:
    case Lz{+f, +o, +T, +t, +n, +b, +eof, +c, +x, +k}:
      LGES.k(e, A, Bp, z, D, out, th, tr, mss, eA, gzv, hz, hI, f, o, T, t, n, b, eof, c, x, k, gs, log, i, hf)

# Exported: the end, proved
def LGES_P(+e: Nat, +A: Nat, +Bp: Nat, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +eA: {A == Nat.add(Nat.add(Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n), Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)), 1n+Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)) : Nat},
    +gzv: Gz.Gzip<z, D>, +hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, +hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool})
    -> LGES(Nat.add(512n, e), A, Bp, z, D, out, th, tr, mss):
  q => gs => log => i => hf => LGES.q(e, A, Bp, z, D, out, th, tr, mss, eA, gzv, hz, hI, q, gs, log, i, hf)
