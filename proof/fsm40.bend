# TAME: the round trip's entries are tame for the extraction (F39.tame:
# before each entry's x_ent, its parents exist as directories, its last name
# is absent, a link's target is not the entry itself and is a non-directory,
# or absent only when not root). Read off SIM's/SIMU's ta field.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm6.bend as F6
import ./fsm12.bend as F12
import ./fsm23.bend as F23
import ./fsm32.bend as S
import ./fsm33.bend as R
import ./fsm35.bend as V
import ./fsm37.bend as SU
import ./fsm39.bend as F39
import ./fsl4.bend as L4
import ./fsh1.bend as H1
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

# The root case
# -------------

def TAME.b(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +cks: List<&2, Fs.Kid>, +NS0: List<&2, Fs.Node>,
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool},
    so: S.SO(1n+M.nlen(ns), F23.rk(roots, M.kids_of(M.nget(ns, c))), Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, "", M.Va{[], []},
      M.Xs{M.Ps{M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), []}, []}, rt, c, us, gs, eu, eg, um, tn,
      S.TS{NS0, [], [], [], [], []}, c, F12.krms(roots, cks)))
    -> {F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool}:
  match so:
    case (+T2, (+dm2, (+kt, (a, (+b, (+cc, (+d, (+e, (+f, (+g, (+hs, (+mv, (+gi, (+hE, (+hF, +hT))))))))))))))):
      -LX = List<&2, Fs.Xe>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +V0 = {M.Va{[], []} : M.Va}
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      +VS = M.vw(1n+M.nlen(ns), ks0, False{}, WW, "", V0)
      +hac = R.ALLCN_RO(roots, M.kids_of(M.nget(ns, c)), hRO)
      +e1 = Equal.trans(LX, M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(M.vroots(roots, False{}, WW, V0)), M.va_xs(VS), L4.L1(roots, WW, h),
        Equal.cong(M.Va, LX, z => M.va_xs(z), M.vroots(roots, False{}, WW, V0), VS, F23.VROOTS_VW(roots, False{}, WW, V0, hac)))
      Equal.trans(Bool, F39.tame_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vroots(roots, True{}, WW, V0))), X0), F39.tame_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0), True{},
        Equal.cong(LX, Bool, z => F39.tame_all(List.reverse(&2, Fs.Xe, z), X0), M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(VS), e1), hT)

def TAME.n(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    nc: Fs.Node, +enc: {M.nget(ns, c) == nc : Fs.Node},
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hr: {U32.is_eq(eu, 0) == True{} : Bool}, +hus: {M.accts_ok(us) == True{} : Bool}, +hgs: {M.accts_ok(gs) == True{} : Bool},
    +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool},
    +hdc: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hvc: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool})
    -> {F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool}:
  match nc:
    case Fs.NDir{+cm, +cks}:
      -LK = List<&2, Fs.Kid>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +K0 = F12.krms(roots, cks)
      +dm0 = F12.mrms(roots, cm, tn)
      +NS0 = M.nset(ns, c, Fs.NDir{dm0, K0})
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +hclr = F12.CLEAR_W(WW, roots, cm, cks, enc)
      +ecks = Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(ns, c), Fs.NDir{cm, cks}, enc)
      +hkc = R.NOK_KIDS(M.nget(ns, c), ns, H1.NOK(ns, ns, 0n, rt, c, hno))
      +hkd = F12.KOK_KD(cks, ns, Equal.trans(Bool, M.kids_ok(cks, ns), M.kids_ok(M.kids_of(M.nget(ns, c)), ns), True{},
        Equal.cong(LK, Bool, z => M.kids_ok(z, ns), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hkc))
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      hs = {(Equal.trans(Fs.World, F6.xw(X0), M.clear(WW, roots), Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, {==}, hclr), {==}) : F6.XR(X0, Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, [])}
      so = S.SIM(1n+M.nlen(ns), ks0, WW, rt, "", [], M.Va{[], []}, X0, rt, c, us, gs, eu, eg, um, tn, S.TS{NS0, [], [], [], [], []}, c, dm0, K0,
        hno, {==}, {==}, hr, hus, hgs, R.KOK_RK(roots, M.kids_of(M.nget(ns, c)), ns, hRO, hkc), {==}, {==}, {==}, R.NGS(ns, c, Fs.NDir{dm0, K0}, hdc),
        R.KABS_RK(roots, M.kids_of(M.nget(ns, c)), K0, F12.CLEAR_ABS(roots, cks, hkd)), {==}, {==}, {==}, hs)
      TAME.b(roots, ns, rt, c, us, gs, eu, eg, um, tn, cks, NS0, h, hRO, so)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NReg{m, d}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NReg{m, d}, enc)), hdc))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NSym{m, t}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NSym{m, t}, enc)), hdc))
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFifo{m}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFifo{m}, enc)), hdc))
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NDev{m, b, x, y}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NDev{m, b, x, y}, enc)), hdc))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFree{}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFree{}, enc)), hdc))

# The entries are tame, as root.
def TAME_ROOT(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}, +hr: {M.is_root(w) == True{} : Bool})
    -> {F39.tame(M.entries(w, roots), M.clear(w, roots)) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +eu, +eg, +um, +tn}:
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +A = Bool.and(M.fs_ok(WW), M.ids_ok(WW))
      +RO = M.roots_ok(roots, M.kids_of(M.nget(ns, c)))
      +ha = F1.andl(A, RO, h)
      +hRO = F1.andr(A, RO, h)
      +hf = F1.andl(M.fs_ok(WW), M.ids_ok(WW), ha)
      +hi = F1.andr(M.fs_ok(WW), M.ids_ok(WW), ha)
      +D = Bool.and(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)))
      +V = Bool.and(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns))
      +hD = F1.andl(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), V), hf)
      +hNV = F1.andr(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), V), hf)
      +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), V, hNV)
      +hV = F1.andr(M.nodes_ok(ns, ns, 0n, rt), V, hNV)
      TAME.n(roots, ns, rt, c, us, gs, eu, eg, um, tn, M.nget(ns, c), {==}, h, hr,
        F1.andl(M.accts_ok(us), M.accts_ok(gs), hi), F1.andr(M.accts_ok(us), M.accts_ok(gs), hi), hno,
        F1.andr(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)), hD),
        F1.andr(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns), hV), hRO)

# The unprivileged case
# ----------------------

def TAMEU.b(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    +cks: List<&2, Fs.Kid>, +NS0: List<&2, Fs.Node>,
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool},
    so: V.SOU(1n+M.nlen(ns), F23.rk(roots, M.kids_of(M.nget(ns, c))), Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, "", M.Va{[], []},
      M.Xs{M.Ps{M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), []}, []}, rt, c, us, gs, eu, eg, um, tn,
      S.TS{NS0, [], [], [], [], []}, c, F12.krms(roots, cks), []))
    -> {F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool}:
  match so:
    case (+T2, (+dm2, (+kt, (a, (+b, (+cc, (+d, (+e, (+f, (+g, (+hs, (+mv, (+gi, (+hE, (+hF, +hT))))))))))))))):
      -LX = List<&2, Fs.Xe>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +V0 = {M.Va{[], []} : M.Va}
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      +VS = M.vw(1n+M.nlen(ns), ks0, False{}, WW, "", V0)
      +hac = R.ALLCN_RO(roots, M.kids_of(M.nget(ns, c)), hRO)
      +e1 = Equal.trans(LX, M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(M.vroots(roots, False{}, WW, V0)), M.va_xs(VS), L4.L1(roots, WW, h),
        Equal.cong(M.Va, LX, z => M.va_xs(z), M.vroots(roots, False{}, WW, V0), VS, F23.VROOTS_VW(roots, False{}, WW, V0, hac)))
      Equal.trans(Bool, F39.tame_all(List.reverse(&2, Fs.Xe, M.va_xs(M.vroots(roots, True{}, WW, V0))), X0), F39.tame_all(List.reverse(&2, Fs.Xe, M.va_xs(VS)), X0), True{},
        Equal.cong(LX, Bool, z => F39.tame_all(List.reverse(&2, Fs.Xe, z), X0), M.va_xs(M.vroots(roots, True{}, WW, V0)), M.va_xs(VS), e1), hT)

def TAMEU.n(+roots: List<&2, String>, +ns: List<&2, Fs.Node>, +rt: Nat, +c: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +tn: U64.U64,
    nc: Fs.Node, +enc: {M.nget(ns, c) == nc : Fs.Node},
    +h: {M.rt_ok(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots) == True{} : Bool},
    +hr: {U32.is_eq(eu, 0) == False{} : Bool},
    +hno: {M.nodes_ok(ns, ns, 0n, rt) == True{} : Bool},
    +hdc: {M.is_dir(M.nget(ns, c)) == True{} : Bool}, +hvc: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns) == True{} : Bool},
    +hRO: {M.roots_ok(roots, M.kids_of(M.nget(ns, c))) == True{} : Bool})
    -> {F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool}:
  match nc:
    case Fs.NDir{+cm, +cks}:
      -LK = List<&2, Fs.Kid>
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +K0 = F12.krms(roots, cks)
      +dm0 = F12.mrms(roots, cm, tn)
      +NS0 = M.nset(ns, c, Fs.NDir{dm0, K0})
      +ks0 = F23.rk(roots, M.kids_of(M.nget(ns, c)))
      +hclr = F12.CLEAR_W(WW, roots, cm, cks, enc)
      +ecks = Equal.cong(Fs.Node, LK, z => M.kids_of(z), M.nget(ns, c), Fs.NDir{cm, cks}, enc)
      +hkc = R.NOK_KIDS(M.nget(ns, c), ns, H1.NOK(ns, ns, 0n, rt, c, hno))
      +hkd = F12.KOK_KD(cks, ns, Equal.trans(Bool, M.kids_ok(cks, ns), M.kids_ok(M.kids_of(M.nget(ns, c)), ns), True{},
        Equal.cong(LK, Bool, z => M.kids_ok(z, ns), cks, M.kids_of(M.nget(ns, c)), Equal.sym(LK, M.kids_of(M.nget(ns, c)), cks, ecks)), hkc))
      +X0 = {M.Xs{M.Ps{M.clear(WW, roots), []}, []} : M.Xs}
      hs = {(Equal.trans(Fs.World, F6.xw(X0), M.clear(WW, roots), Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, {==}, hclr), {==}) : F6.XR(X0, Fs.World{NS0, rt, c, us, gs, eu, eg, um, tn}, [])}
      so = SU.SIMU(1n+M.nlen(ns), ks0, WW, rt, "", [], M.Va{[], []}, X0, rt, c, us, gs, eu, eg, um, tn, S.TS{NS0, [], [], [], [], []}, c, dm0, K0, [],
        hno, {==}, {==}, hr, R.KOK_RK(roots, M.kids_of(M.nget(ns, c)), ns, hRO, hkc), {==}, {==}, {==}, R.NGS(ns, c, Fs.NDir{dm0, K0}, hdc),
        R.KABS_RK(roots, M.kids_of(M.nget(ns, c)), K0, F12.CLEAR_ABS(roots, cks, hkd)), {==}, {==}, {==}, {==}, hs)
      TAMEU.b(roots, ns, rt, c, us, gs, eu, eg, um, tn, cks, NS0, h, hRO, so)
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NReg{m, d}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NReg{m, d}, enc)), hdc))
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NSym{m, t}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NSym{m, t}, enc)), hdc))
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFifo{m}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFifo{m}, enc)), hdc))
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NDev{m, b, x, y}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NDev{m, b, x, y}, enc)), hdc))
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({F39.tame(M.entries(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots), M.clear(Fs.World{ns, rt, c, us, gs, eu, eg, um, tn}, roots)) == True{} : Bool},
        Equal.trans(Bool, False{}, M.is_dir(M.nget(ns, c)), True{}, Equal.cong(Fs.Node, Bool, z => M.is_dir(z), Fs.NFree{}, M.nget(ns, c), Equal.sym(Fs.Node, M.nget(ns, c), Fs.NFree{}, enc)), hdc))

# The entries are tame, not as root.
def TAME_UNPRIV(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}, +hr: {M.is_root(w) == False{} : Bool})
    -> {F39.tame(M.entries(w, roots), M.clear(w, roots)) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +eu, +eg, +um, +tn}:
      +WW = {Fs.World{ns, rt, c, us, gs, eu, eg, um, tn} : Fs.World}
      +A = Bool.and(M.fs_ok(WW), M.ids_ok(WW))
      +RO = M.roots_ok(roots, M.kids_of(M.nget(ns, c)))
      +ha = F1.andl(A, RO, h)
      +hRO = F1.andr(A, RO, h)
      +hf = F1.andl(M.fs_ok(WW), M.ids_ok(WW), ha)
      +D = Bool.and(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)))
      +Vf = Bool.and(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns))
      +hD = F1.andl(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), Vf), hf)
      +hNV = F1.andr(D, Bool.and(M.nodes_ok(ns, ns, 0n, rt), Vf), hf)
      +hno = F1.andl(M.nodes_ok(ns, ns, 0n, rt), Vf, hNV)
      +hV = F1.andr(M.nodes_ok(ns, ns, 0n, rt), Vf, hNV)
      TAMEU.n(roots, ns, rt, c, us, gs, eu, eg, um, tn, M.nget(ns, c), {==}, h, hr, hno,
        F1.andr(M.is_dir(M.nget(ns, rt)), M.is_dir(M.nget(ns, c)), hD),
        F1.andr(M.vfull(M.nlen(ns), M.subkids(M.nget(ns, rt)), ns), M.vfull(M.nlen(ns), M.subkids(M.nget(ns, c)), ns), hV), hRO)

def TMA.c(c: Bool, +w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool}, +hc: {M.is_root(w) == c : Bool})
    -> {F39.tame(M.entries(w, roots), M.clear(w, roots)) == True{} : Bool}:
  match c:
    case True{}:
      TAME_ROOT(w, roots, h, hc)
    case False{}:
      TAME_UNPRIV(w, roots, h, hc)

# The entries are tame, for every runner.
def TAME_RT(+w: Fs.World, +roots: List<&2, String>, +h: {M.rt_ok(w, roots) == True{} : Bool})
    -> {F39.tame(M.entries(w, roots), M.clear(w, roots)) == True{} : Bool}:
  TMA.c(M.is_root(w), w, roots, h, {==})
