# tar_entries / tar_cli, PZSX part 1 (bridge-entries 13): PZST (cl31) from
# a walk of the stdout step's shadow (cl22). At kk = 1 + p, PRE names the
# plain run's state T = m_steps(p, T0S) (stdout, plain): ce25 OSDK gives O
# there and QSDK (here, ce17 QP's twin of ce25 OSK) gives J. The step's
# shadow C22.step(st, a) == TAt{fuel, ob, sc, bx} then gives, by the walk
# SW (a parameter here: SWT), WR = O's scan-point facts (ce9 OSCN) at the
# fill point and J's end of the walk (ce14 EJ: the scan is done). PZL
# turns WR into PZR: ob's array is packr(D, acc), pos = |acc|, TEND gives
# rdall(ms) == entries, ENDB the bound on |plain(ms, 1024)|. At kk = 0
# (PStart) the start's own fill point is the empty batch: roots = [],
# by computation (PZ0).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cl18.bend as C18
import ./cl21.bend as C21
import ./cl22.bend as C22
import ./cl23.bend as C23
import ./cl25.bend as C25
import ./cl31.bend as CL31
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce9.bend as CE9
import ./ce13.bend as CE13
import ./ce14.bend as CE14
import ./ce17.bend as CE17
import ./ce19.bend as CE19
import ./ce21.bend as CE21
import ./ce22.bend as CE22
import ./ce25.bend as CE25

# Shadow values
# -------------

def isat(p: C22.Tp) -> Bool:
  match p:
    case C22.TNo{}:
      False{}
    case C22.TAt{fu, ob, sc, bx}:
      True{}

# TNo is not a fill point
def NAT(-R: Type, +fu: Nat, -ob: Words.Sink, +sc: Tar.Sc, +bx: Tar.Bx, e: {C22.TNo{} == C22.TAt{fu, ob, sc, bx} : C22.Tp}) -> R:
  Arr.C1.Bool.clash.ft(R, Equal.cong(C22.Tp, Bool, p => isat(p), C22.TNo{}, C22.TAt{fu, ob, sc, bx}, e))

def tpa(p: C22.Tp) -> Array<U32>:
  match p:
    case C22.TNo{}:
      Array.new(U32, 0n, 0)
    case C22.TAt{fu, ob, sc, bx}:
      match ob:
        case Words.Sink{a, cap, pos}:
          a

def tpp(p: C22.Tp) -> U32:
  match p:
    case C22.TNo{}:
      0
    case C22.TAt{fu, ob, sc, bx}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          pos

def tpb(p: C22.Tp) -> Tar.Bx:
  match p:
    case C22.TNo{}:
      Tar.Bx{0, 0, 0, U64.zero(), False{}, Tar.m_cfg(False{}, 0, 0, False{})}
    case C22.TAt{fu, ob, sc, +bx}:
      bx

def mwo(mw: Tar.Mw) -> List<&2, U32>:
  match mw:
    case Tar.Mw{os, ps, inp, +out, th, tr, mu, log}:
      out

# A sink's two fields
def ska(ob: Words.Sink) -> Array<U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      a

def skp(ob: Words.Sink) -> U32:
  match ob:
    case Words.Sink{a, cap, +pos}:
      pos

# The walk's result
# -----------------

# at the fill point (sc, ob, bx) with the output out: O's scan-point facts
# and J's end (the scan is done: its entries are the whole walk)
def WR(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +sc: Tar.Sc, ob: Words.Sink, +bx: Tar.Bx, +out: List<&2, U32>) -> Type:
  Sigma<&1, &1, CE9.OSCN(w, roots0, C, D, L, sc, ob, bx, out), _ => CE14.EJ(w, roots0, Tar.sc_tot(sc))>

# the walk: a running state with O and J whose step's shadow is a fill point
def SWT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +U: Nat, +B40: Nat, +B64: Nat) -> Type:
  @st: Tar.St -> @a: Tar.Ans -> @mw: Tar.Mw -> @o: CE9.O(w, roots0, C, D, L, st, a, mw) -> @j: C8.J(w, roots0, U, B40, B64, st, a, mw) ->
  @j2: C8.J(w, roots0, U, B40, B64, st, a, mw) ->
  @+fu: Nat -> @-ob: Words.Sink -> @+sc: Tar.Sc -> @+bx: Tar.Bx -> @e: {C22.step(st, a) == C22.TAt{fu, ob, sc, bx} : C22.Tp} ->
  WR(w, roots0, C, D, L, sc, ob, bx, mwo(mw))

# SWT at the law's world and settings (C0, D0, L0 of cl31; U, B40, B64 of the law's sm)
def SWA() -> Type:
  @+ns: List<&2, Fs.Node> -> @+wr: Nat -> @+wc: Nat -> @+us: List<&2, Fs.Acct> -> @+gs: List<&2, Fs.Acct> -> @+eu: U32 -> @+eg: U32 -> @+um: U32 -> @+nw: U64.U64 ->
  @+roots: List<&2, String> -> @+k: Nat -> @+th: U32 ->
  @+ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool} ->
  @+sm: {Sm.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool} ->
  SWT(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n))

# WR to PZR
# ---------

# PZR from the facts PZL takes out of WR
def PZL2(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +t: Arr.D.BT, +pos: U32, +bx: Tar.Bx, +o: List<&2, U32>, +out: List<&2, U32>,
    +ms: List<&2, CE1.Mm>, +acc: List<&2, U32>, +pp: U32,
    ea: {Arr.AR.toArr(t) == Arr.AR.toArr(Pk.packr(CL31.D0(k, th), acc)) : Array<U32>}, +epp: {pos == pp : U32},
    +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(CL31.L0(k, th))) == True{} : Bool},
    +hacc: {BL.bytes_ok(acc) == True{} : Bool}, +h0: {Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>}, +eo: {out == o : List<&2, U32>},
    +hent: {CE2.rdall(ms) == M.entries(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) : List<&2, Fs.Xe>}, +hm: {CE21.msok(ms) == True{} : Bool},
    +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(U64.add(Tar.arch_cap(), CE13.ONE()))) == True{} : Bool},
    +ec: {Tar.bx_cfg(C21.pb(bx, False{})) == CL31.C0(k, th) : Tar.Cfg}, +eL: {Tar.bx_limit(C21.pb(bx, False{})) == CL31.L0(k, th) : U32})
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  -LU = List<&2, U32>
  +en = Equal.cong(U32, Nat, x => U32.to_nat(x), pos, pp, epp)
  (ms, (acc, (ea, (Equal.trans(Nat, U32.to_nat(pos), U32.to_nat(pp), Pk.lenn(acc), en, hP), (hacc,
    (Equal.trans(LU, Lk.rev_onto(o, Lk.rev_onto(acc, [])), Lk.rev_onto(out, Lk.rev_onto(acc, [])), CE2.plain(ms, 0n),
      Equal.cong(LU, LU, l => Lk.rev_onto(l, Lk.rev_onto(acc, [])), o, out, Equal.sym(LU, out, o, eo)), h0),
    (hent, (hm, (U64.add(Tar.arch_cap(), CE13.ONE()), (hT, (ec, (eL,
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(CL31.L0(k, th))), Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(CL31.L0(k, th))), True{},
        Equal.cong(Nat, Bool, n => Nat.is_lt(n, 1n+U32.to_nat(CL31.L0(k, th))), U32.to_nat(pos), U32.to_nat(pp), en), hl)))))))))))))

def PZL(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, +o: List<&2, U32>, +out: List<&2, U32>,
    r: WR(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), C21.ps(sc), Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.pb(bx, False{}), out),
    +eo: {out == o : List<&2, U32>})
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  match r:
    case (osc, ej):
      match osc:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+acc, o3):
                  match o3:
                    case (+pp, o4):
                      match o4:
                        case (tie, o5):
                          match tie:
                            case (+preO, t1):
                              match t1:
                                case (+eO, t2):
                                  match t2:
                                    case (+er, t3):
                                      match t3:
                                        case (+et, t4):
                                          match t4:
                                            case (+fO, t5):
                                              match t5:
                                                case (+hm, +hlt):
                                                  match o5:
                                                    case (bk, o6):
                                                      match bk:
                                                        case (+ec, +eL):
                                                          match o6:
                                                            case (+eob, o7):
                                                              match o7:
                                                                case (+hP, o8):
                                                                  match o8:
                                                                    case (+hl, o9):
                                                                      match o9:
                                                                        case (+hacc, +h0):
                                                                          +W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
                                                                          +D = CL31.D0(k, th)
                                                                          +tot = Tar.sc_tot(C21.ps(sc))
                                                                          +epp = Equal.cong(Words.Sink, U32, s => skp(s), Words.Sink{Arr.AR.toArr(t), cap, pos}, CE4.snk(D, acc, pp), eob)
                                                                          PZL2(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o, out, ms, acc, pp,
                                                                            Equal.cong(Words.Sink, Array<U32>, s => ska(s), Words.Sink{Arr.AR.toArr(t), cap, pos}, CE4.snk(D, acc, pp), eob),
                                                                            epp, hP, hl, hacc, h0, eo, CE14.TEND(W, roots, ms, xs, tot, preO, eO, er, et, fO, ej), hm,
                                                                            CE22.ENDB(ms, 1024n, xs, tot, 1024, Pk.eq.true(1024n, U32.to_nat(1024), {==}), hlt, et, fO, Tar.arch_cap(), {==}), ec, eL)

# The start (kk = 0)
# ------------------

# the start's fill point: roots = [] (else the scan is not done), the empty
# batch; nothing written (the Mw is mw_new's), no member
def PZ0(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    roots: List<&2, String>, +k: Nat, +th: U32,
    +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    +o: List<&2, U32>, +fds: List<&2, M.Fd>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    hp: C23.PRE(C23.PStart{roots, Tar.m_cfg(False{}, Wo.lvl(k), th, True{})}, ns, wr, wc, us, gs, eu, eg, um, nw, fds, [], o, th, tr, ms, log, False{}, fuel, t, cap, pos, sc, bx))
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  match roots:
    case Con{+r, +rs}:
      match hp:
        case (hsh, hmw):
          NAT(CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, Con{r, rs}, k, th, t, pos, bx, o), fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{}), hsh)
    case Nil{}:
      match hp:
        case (+hsh, hmw):
          -LU = List<&2, U32>
          -W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
          -TA = {C22.TAt{fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{})} : C22.Tp}
          +D = CL31.D0(k, th)
          -S0 = C22.cr_begin(True{}, [], CL31.C0(k, th))
          +eo = Equal.cong(Tar.Mw, LU, m => mwo(m), C18.MWS(W, fds, [], o, th, tr, ms, log), Tar.mw_new(Tar.OqM{}, W, [], th), hmw)
          +hz = Equal.sym(Nat, U32.to_nat(0), U32.to_nat(pos), Equal.cong(C22.Tp, Nat, p => U32.to_nat(tpp(p)), S0, TA, hsh))
          (Nil{}, (Nil{}, (Equal.trans(Array<U32>, Arr.AR.toArr(t), Array.new(U32, D, 0), Arr.AR.toArr(Pk.Zt(D)), Equal.sym(Array<U32>, Array.new(U32, D, 0), Arr.AR.toArr(t), Equal.cong(C22.Tp, Array<U32>, p => tpa(p), S0, TA, hsh)), Pk.Zt.new(D)),
            (hz, ({==},
            (Equal.cong(LU, LU, l => Lk.rev_onto(l, []), o, [], eo), ({==}, ({==},
            (U64.add(Tar.arch_cap(), CE13.ONE()), (CE22.ENDB([], 1024n, [], U64.zero(), 1024, Pk.eq.true(1024n, U32.to_nat(1024), {==}), {==}, {==}, {==}, Tar.arch_cap(), {==}),
            (Equal.sym(Tar.Cfg, CL31.C0(k, th), Tar.bx_cfg(C21.pb(bx, False{})), Equal.cong(C22.Tp, Tar.Cfg, p => Tar.bx_cfg(tpb(p)), S0, TA, hsh)),
            (Equal.sym(U32, CL31.L0(k, th), Tar.bx_limit(C21.pb(bx, False{})), Equal.cong(C22.Tp, U32, p => Tar.bx_limit(tpb(p)), S0, TA, hsh)),
            Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), 1n+U32.to_nat(CL31.L0(k, th))), Nat.is_lt(U32.to_nat(0), 1n+U32.to_nat(CL31.L0(k, th))), True{},
              Equal.cong(Nat, Bool, n => Nat.is_lt(n, 1n+U32.to_nat(CL31.L0(k, th))), U32.to_nat(pos), U32.to_nat(0), hz), {==})))))))))))))

# J along the run (ce17 QP at m_steps, ce25 OSK's induction)
# ----------------------------------------------------------

def QSK(+kk: Nat, +ds: List<&2, Nat>, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +eU: {U64.up(32n, 1n) == U : Nat}, +eB: {U64.up(64n, 1n) == B64 : Nat}, +e40: {U64.up(40n, 1n) == B40 : Nat},
    +hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool}, +hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool},
    +hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool}, +hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool},
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}, +hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool},
    +hk: {C7.kbr(roots0, w, B40) == True{} : Bool})
    -> C8.MQ(w, roots0, U, B40, B64, Tar.m_steps(kk, CE17.SD(ds, w, roots0, level, threads))):
  match kk:
    case 0n:
      CE17.QP(ds, w, roots0, level, threads, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hk)
    case 1n+(+p):
      %CE25.MS1(p, CE17.SD(ds, w, roots0, level, threads)) : C8.MQ(w, roots0, U, B40, B64, _)
      QSK(p, Con{0n, ds}, w, roots0, level, threads, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hk)

# from the law's ok / sm at any bounds named by equations (ce25 OSDKU's twin)
def QSDKU(+kk: Nat, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +eU: {U64.up(32n, 1n) == U : Nat}, +eB: {U64.up(64n, 1n) == B64 : Nat}, +e40: {U64.up(40n, 1n) == B40 : Nat},
    +ok: {Wo.rt_ok(w, roots0) == True{} : Bool}, +sm: {Sm.small_b(w, roots0, U, B40, B64) == True{} : Bool})
    -> C8.MQ(w, roots0, U, B40, B64, Tar.m_steps(kk, CE17.SD([], w, roots0, level, threads))):
  -R = C8.MQ(w, roots0, U, B40, B64, Tar.m_steps(kk, CE17.SD([], w, roots0, level, threads)))
  CE19.WORLD(w, roots0, U, B40, B64, ok, sm, R, hsm => hnl => hnlen => hsz => hno => hcd => hk =>
    QSK(kk, [], w, roots0, level, threads, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hk))

# EXPORT: J at m_steps(kk, SD([])) (= T0S(.., False, ..); stated at SD: MQ's equation does not convert the two), the law's ok / sm
def QSDK(+kk: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, +roots: List<&2, String>, +k: Nat, +f: String, +th: U32,
    +ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool},
    +sm: {Sm.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool})
    -> C8.MQ(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), Tar.m_steps(kk, CE17.SD([], Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th))):
  QSDKU(kk, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), {==}, {==}, {==},
    ok, CE25.SMLG(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm))

# kk = 1 + p
# ----------

# what is moved along MQ's equation: O and PRE's two equations
def BB(y: Tar.Mt, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    +o: List<&2, U32>, +fds: List<&2, M.Fd>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, CE9.OM(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), y), _ =>
  Sigma<&1, &1, {C22.shm(y) == C22.TAt{fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{})} : C22.Tp}, _ =>
  {C22.mwm(y) == C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log) : Tar.Mw}>>

# a running state: the walk, then PZL at the Mw's output (= o by PRE)
def PZW(st: Tar.St, a: Tar.Ans, mw: Tar.Mw, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    +o: List<&2, U32>, +fds: List<&2, M.Fd>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +U: Nat, +B40: Nat, +B64: Nat,
    om: CE9.O(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), st, a, mw),
    qy: C8.J(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, st, a, mw), qy2: C8.J(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, st, a, mw),
    hsh: {C22.step(st, a) == C22.TAt{fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{})} : C22.Tp},
    hmw: {mw == C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log) : Tar.Mw},
    sw: SWT(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), U, B40, B64))
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  match mw:
    case Tar.Mw{os, +ps, +inp, +out, +th2, +tr2, +mu, +log2}:
      PZL(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, cap, pos, sc, bx, o, out,
        sw(st, a, Tar.Mw{os, ps, inp, out, th2, tr2, mu, log2}, om, qy, qy2, fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{}), hsh),
        Equal.cong(Tar.Mw, List<&2, U32>, m => mwo(m), Tar.Mw{os, ps, inp, out, th2, tr2, mu, log2}, C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log), hmw))

def PZY(y: Tar.Mt, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    +o: List<&2, U32>, +fds: List<&2, M.Fd>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +U: Nat, +B40: Nat, +B64: Nat,
    b: BB(y, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log),
    qy: C8.Q(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, y), qy2: C8.Q(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, y),
    sw: SWT(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), U, B40, B64))
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  match y:
    case Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      match b:
        case (om, b1):
          match b1:
            case (hsh, hmw):
              NAT(CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o), fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{}), hsh)
    case Tar.Mt{st, Tar.Mr{a, mw, False{}}}:
      match b:
        case (om, b1):
          match b1:
            case (hsh, hmw):
              PZW(st, a, mw, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log, U, B40, B64, om, qy, qy2, hsh, hmw, sw)

# a second copy of J at the state (the member step's O and J each take one)
def Q2(-T: Tar.Mt, -y: Tar.Mt, e: {T == y : Tar.Mt}, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, q2: C8.MQ(w, roots0, U, B40, B64, T)) -> C8.Q(w, roots0, U, B40, B64, y):
  match q2:
    case (y2, r):
      match r:
        case (e2, qy2):
          CE17.TR(y2, y, Equal.trans(Tar.Mt, y2, T, y, Equal.sym(Tar.Mt, T, y2, e2), e), z => C8.Q(w, roots0, U, B40, B64, z), qy2)

def PZT(-T: Tar.Mt, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +th: U32, +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    +o: List<&2, U32>, +fds: List<&2, M.Fd>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +U: Nat, +B40: Nat, +B64: Nat,
    om: CE9.OM(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), T),
    q: C8.MQ(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, T), q2: C8.MQ(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, T),
    hsh: {C22.shm(T) == C22.TAt{fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, C21.ps(sc), C21.pb(bx, False{})} : C22.Tp},
    hmw: {C22.mwm(T) == C18.MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, [], o, th, tr, ms, log) : Tar.Mw},
    sw: SWT(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, CL31.C0(k, th), CL31.D0(k, th), CL31.L0(k, th), U, B40, B64))
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  match q:
    case (y, q1):
      match q1:
        case (+e, qy):
          PZY(y, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log, U, B40, B64,
            CE17.TR(T, y, e, z => BB(z, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log), (om, (hsh, hmw))), qy, Q2(T, y, e, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U, B40, B64, q2), sw)

# PZST by kk
def PZK(+kk: Nat, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +roots: List<&2, String>, +k: Nat, +f: String, +th: U32,
    +ok: {Wo.rt_ok(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots) == True{} : Bool},
    +sm: {Sm.xsmall_b(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n)) == True{} : Bool},
    +fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx,
    +o: List<&2, U32>, +fds: List<&2, M.Fd>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    hp: C23.PRE(C23.PVK(kk, False{}, ns, wr, wc, us, gs, eu, eg, um, nw, roots, Wo.lvl(k), th), ns, wr, wc, us, gs, eu, eg, um, nw, fds, [], o, th, tr, ms, log, False{}, fuel, t, cap, pos, sc, bx),
    sw: SWA())
    -> CL31.PZR(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, t, pos, bx, o):
  match kk:
    case 0n:
      PZ0(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log, hp)
    case 1n+(+p):
      match hp:
        case (hsh, hmw):
          PZT(Tar.m_steps(p, CE17.SD([], Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th)), ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n),
            CE25.OSDKU(p, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, Wo.lvl(k), th, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), {==}, {==}, {==}, 1n+Lk.Bd(14n), {==},
              ok, CE25.SMLG(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, roots, U64.up(32n, 1n), U64.up(40n, 1n), U64.up(64n, 1n), sm)),
            QSDK(p, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, f, th, ok, sm), QSDK(p, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, f, th, ok, sm), hsh, hmw,
            sw(ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, th, ok, sm))

# EXPORT: PZSX from the step walk SW (ce27+)
def PZSXW(sw: SWA()) -> CL31.PZST():
  kk => ns => wr => wc => us => gs => eu => eg => um => nw => roots => k => f => th => ok => sm => fuel => t => cap => pos => sc => bx => o => fds => tr => ms => log => hp =>
    PZK(kk, ns, wr, wc, us, gs, eu, eg, um, nw, roots, k, f, th, ok, sm, fuel, t, cap, pos, sc, bx, o, fds, tr, ms, log, hp, sw)
