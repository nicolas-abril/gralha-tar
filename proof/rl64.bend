# bridge-ext, layer 64: law tar_real from its parts (TOP).
#   World facts at the extraction world C = clear(w, roots) from rt_ok(w,
#     roots): the cwd node stays a directory (CLD: rmkid's n_rmkid keeps
#     NDir, nset at the cwd), the account lists stay (CLU/CLG), and no
#     account is named "" (AE, from ids_ok's accts_ok).
#   The parts still proved elsewhere are typed parameters:
#     XBYTES(ms, z): tar c's plain output is bytes (rl40 m8) and does not
#       start with gzip's magic (ls2 mgz; ls5 NOM1/NOM0 give it from the
#       first header) -- bridge-list's LS_PLAIN needs the same facts.
#     XRUN(xt, w, roots): rl53's run from rl62's first look Q0 for tar c's
#       members (rl53 RUN with HYP = bridge-real's MS per member, the end
#       rl61 ESFP, tameness fsm40 TAME_RT, the descriptor budget from
#       xsmall_b's xfd and the fuel at Q0: rl62 QFL0/QLW0/DRES0).
#     EXTG(xt, w, roots, ..): EXT for gzip'd input (bridge-xgz).
#   PEXT_MK: EXT_PLAIN (rl63) at C for every member list CEN can name.
#   TOP_PLAIN / TOPR: rl1 TOP with ex from ce18's CEN + PEXT (plain) or
#     EXTG (gzip), en = tar_entries' conclusion, rt = RT_ALL's.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ./rl1.bend as RL1
import ./rl40.bend as RL40
import ./rl53.bend as RL53
import ./rl62.bend as RL62
import ./rl63.bend as RL63
import ./ls2.bend as L2
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce18.bend as CE18
import ./ce21.bend as CE21
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

# World facts
# -----------

def NSD(ns: List<&2, Fs.Node>, d: Nat, +x: Fs.Node, +h: {M.is_dir(M.nget(ns, d)) == True{} : Bool}) -> {M.nget(M.nset(ns, d, x), d) == x : Fs.Node}:
  match ns, d:
    case Nil{}, d:
      Arr.C1.Bool.clash.ft({M.nget(M.nset(Nil{}, d, x), d) == x : Fs.Node}, h)
    case Con{hn, t}, 0n:
      {==}
    case Con{hn, t}, 1n+p:
      NSD(t, p, x, h)

def DIRN(n: Fs.Node, +t: U64.U64, +name: String, +h: {M.is_dir(n) == True{} : Bool}) -> {M.is_dir(M.n_rmkid(n, t, name)) == True{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.n_rmkid(Fs.NReg{m, d}, t, name)) == True{} : Bool}, h)
    case Fs.NSym{m, tg}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.n_rmkid(Fs.NSym{m, tg}, t, name)) == True{} : Bool}, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.n_rmkid(Fs.NFifo{m}, t, name)) == True{} : Bool}, h)
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.n_rmkid(Fs.NDev{m, b, x, y}, t, name)) == True{} : Bool}, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.n_rmkid(Fs.NFree{}, t, name)) == True{} : Bool}, h)

def CWD(+w: Fs.World) -> Bool:
  M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w)))

# one root removed: the cwd is still a directory, the accounts kept
def RM1(w: Fs.World, +r: String, +h: {CWD(w) == True{} : Bool}) -> {CWD(M.rmkid(w, Fs.cwd(w), r)) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +u, +g, +k, +t}:
      %Equal.sym(Fs.Node, M.nget(M.nset(ns, c, M.n_rmkid(M.nget(ns, c), t, r)), c), M.n_rmkid(M.nget(ns, c), t, r), NSD(ns, c, M.n_rmkid(M.nget(ns, c), t, r), h)) : {M.is_dir(_) == True{} : Bool}
      DIRN(M.nget(ns, c), t, r, h)

def RMU(w: Fs.World, +r: String) -> {Fs.users(M.rmkid(w, Fs.cwd(w), r)) == Fs.users(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +u, +g, +k, +t}:
      {==}

def RMG(w: Fs.World, +r: String) -> {Fs.groups(M.rmkid(w, Fs.cwd(w), r)) == Fs.groups(w) : List<&2, Fs.Acct>}:
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +u, +g, +k, +t}:
      {==}

def CLD(roots: List<&2, String>, +w: Fs.World, +h: {CWD(w) == True{} : Bool}) -> {CWD(M.clear_go(roots, w)) == True{} : Bool}:
  match roots:
    case Nil{}:
      h
    case Con{+r, t}:
      CLD(t, M.rmkid(w, Fs.cwd(w), r), RM1(w, r, h))

def CLU(roots: List<&2, String>, +w: Fs.World) -> {Fs.users(M.clear_go(roots, w)) == Fs.users(w) : List<&2, Fs.Acct>}:
  match roots:
    case Nil{}:
      {==}
    case Con{+r, t}:
      Equal.trans(List<&2, Fs.Acct>, Fs.users(M.clear_go(t, M.rmkid(w, Fs.cwd(w), r))), Fs.users(M.rmkid(w, Fs.cwd(w), r)), Fs.users(w), CLU(t, M.rmkid(w, Fs.cwd(w), r)), RMU(w, r))

def CLG(roots: List<&2, String>, +w: Fs.World) -> {Fs.groups(M.clear_go(roots, w)) == Fs.groups(w) : List<&2, Fs.Acct>}:
  match roots:
    case Nil{}:
      {==}
    case Con{+r, t}:
      Equal.trans(List<&2, Fs.Acct>, Fs.groups(M.clear_go(t, M.rmkid(w, Fs.cwd(w), r))), Fs.groups(M.rmkid(w, Fs.cwd(w), r)), Fs.groups(w), CLG(t, M.rmkid(w, Fs.cwd(w), r)), RMG(w, r))

# a non-empty name is not ""
def NE(s: String, +h: {Bool.not(String.is_empty(s)) == True{} : Bool}) -> {String.eq(s, "") == False{} : Bool}:
  match s:
    case SNil{}:
      Arr.C1.Bool.clash.ft({String.eq(SNil{}, "") == False{} : Bool}, h)
    case SCon{c, t}:
      {==}

def AEP(+b: Bool, +hb: {b == False{} : Bool}, +i: U32, +m: Maybe<&2, U32>, +e: {m == None{} : Maybe<&2, U32>}) -> {Bool.pick(Maybe<&2, U32>, b, Some{i}, m) == None{} : Maybe<&2, U32>}:
  %Equal.sym(Bool, b, False{}, hb) : {Bool.pick(Maybe<&2, U32>, _, Some{i}, m) == None{} : Maybe<&2, U32>}
  e

# no account is named ""
def AE(us: List<&2, Fs.Acct>, +h: {M.accts_ok(us) == True{} : Bool}) -> {M.acct_id(us, "") == None{} : Maybe<&2, U32>}:
  match us:
    case Nil{}:
      {==}
    case Con{Fs.Acct{+n, +i}, +t}:
      +A = Bool.and(Bool.not(String.is_empty(n)), M.str_ok(n))
      +Bq = Bool.and(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t))
      +ha = Arr.BP.and.l(A, Bq, h)
      +hn = Arr.BP.and.l(Bool.not(String.is_empty(n)), M.str_ok(n), ha)
      +ht = Arr.BP.and.r(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t), Arr.BP.and.r(A, Bq, h))
      AEP(String.eq(n, ""), NE(n, hn), i, M.acct_id(t, ""), AE(t, ht))

# a directory node is NDir{m, ks}
def DIRS(n: Fs.Node, +h: {M.is_dir(n) == True{} : Bool}) -> Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {n == Fs.NDir{m, ks} : Fs.Node}>>:
  match n:
    case Fs.NDir{+m, +ks}:
      (m, (ks, {==}))
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Fs.Meta, m2 => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {Fs.NReg{m, d} == Fs.NDir{m2, ks} : Fs.Node}>>, h)
    case Fs.NSym{m, tg}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Fs.Meta, m2 => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {Fs.NSym{m, tg} == Fs.NDir{m2, ks} : Fs.Node}>>, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Fs.Meta, m2 => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {Fs.NFifo{m} == Fs.NDir{m2, ks} : Fs.Node}>>, h)
    case Fs.NDev{m, b, x, y}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Fs.Meta, m2 => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {Fs.NDev{m, b, x, y} == Fs.NDir{m2, ks} : Fs.Node}>>, h)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft(Sigma<&1, &1, Fs.Meta, m2 => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {Fs.NFree{} == Fs.NDir{m2, ks} : Fs.Node}>>, h)

# rt_ok's parts
def RT_FS(+w: Fs.World, roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}) -> Sigma<&1, &1, {CWD(w) == True{} : Bool}, a => {M.ids_ok(w) == True{} : Bool}>:
  +ns = Fs.nodes(w)
  +nr = M.nget(ns, Fs.root(w))
  +nc = M.nget(ns, Fs.cwd(w))
  +hfi = Arr.BP.and.l(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(nc)), ok)
  +hfs = Arr.BP.and.l(M.fs_ok(w), M.ids_ok(w), hfi)
  +hd = Arr.BP.and.l(Bool.and(M.is_dir(nr), M.is_dir(nc)), Bool.and(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns))), hfs)
  (Arr.BP.and.r(M.is_dir(nr), M.is_dir(nc), hd), Arr.BP.and.r(M.fs_ok(w), M.ids_ok(w), hfi))

# The parts proved elsewhere, as types
# -----------------------------------

def XBYTES(+ms: List<&2, CE1.Mm>, +z: Nat) -> Type:
  Sigma<&1, &1, {RL40.m8(CE2.plain(ms, z)) == CE2.plain(ms, z) : List<&2, U32>}, a => {L2.mgz(CE2.plain(ms, z)) == False{} : Bool}>

# CEN's facts about a member list
def CENF(+w: Fs.World, +roots: List<&2, String>, +ms: List<&2, CE1.Mm>, +z: Nat, R: Type) -> Type:
  @+ok: {CE21.msok(ms) == True{} : Bool} -> @+er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>} ->
  @+T: U64.U64 -> @+hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool} ->
  @+e: Nat -> @+hz: {z == Nat.add(U32.to_nat(1024), e) : Nat} -> R

def XBF(+w: Fs.World, +roots: List<&2, String>) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> CENF(w, roots, ms, z, XBYTES(ms, z))

def XRUN(+xt: U32, +w: Fs.World, +roots: List<&2, String>) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> CENF(w, roots, ms, z,
    @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} -> @+z0: U32 -> @+ez: {z0 == 0 : U32} ->
    @i: RL53.INV(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), CE2.plain(ms, z), CE2.plain(ms, z), RL62.X0(M.clear(w, roots))) ->
    RL53.RT(ms, RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), RL62.X0(M.clear(w, roots)), CE2.plain(ms, z), [], xt))

def PEXT(+xt: U32, +w: Fs.World, +roots: List<&2, String>) -> Type:
  @+ms: List<&2, CE1.Mm> -> @+z: Nat -> CENF(w, roots, ms, z,
    {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, M.clear(w, roots)) == M.fs_apply(CE2.rdall(ms), M.clear(w, roots)) : Fs.World})

# EXT for gzip'd input (bridge-xgz)
def EXTG(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32) -> Type:
  {Tar.run_extract(Tar.run_create(w, roots, True{}, level, threads), True{}, "-", xt, Wo.clear(w, roots)) == M.fs_apply(Tar.run_list(Tar.run_create(w, roots, True{}, level, threads), True{}, "-", xt), Wo.clear(w, roots)) : Fs.World}

# EXT_PLAIN at the extraction world, for every member list
# --------------------------------------------------------

def LLN(xs: List<&2, U32>) -> {List.length(&2, U32, xs) == Pk.lenn(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, tl}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, U32, tl), Pk.lenn(tl), LLN(tl))

def HI(+B: List<&2, U32>, +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(B), 1n+U64.to_nat(T)) == True{} : Bool}) -> {Nat.is_lt(List.length(&2, U32, B), U64.up(64n, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, B), Pk.lenn(B), LLN(B)) : {Nat.is_lt(_, U64.up(64n, 1n)) == True{} : Bool}
  Nt.lelt(Pk.lenn(B), U64.to_nat(T), U64.up(64n, 1n), hT, UP.VAL(T))

def PX.d(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +ms: List<&2, CE1.Mm>, +z: Nat, +T: U64.U64,
    +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +hu: {M.acct_id(Fs.users(M.clear(w, roots)), "") == None{} : Maybe<&2, U32>}, +hg: {M.acct_id(Fs.groups(M.clear(w, roots)), "") == None{} : Maybe<&2, U32>},
    xb: XBYTES(ms, z),
    run: @+o: U64.U64 -> @+ho: {o == Tar.u64_max() : U64.U64} -> @+z0: U32 -> @+ez: {z0 == 0 : U32} ->
      @i: RL53.INV(RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), CE2.plain(ms, z), CE2.plain(ms, z), RL62.X0(M.clear(w, roots))) ->
      RL53.RT(ms, RL62.Q0(CE2.plain(ms, z), M.clear(w, roots), o, z0), RL62.X0(M.clear(w, roots)), CE2.plain(ms, z), [], xt),
    d: Sigma<&1, &1, Fs.Meta, m => Sigma<&1, &1, List<&2, Fs.Kid>, ks => {M.nget(Fs.nodes(M.clear(w, roots)), Fs.cwd(M.clear(w, roots))) == Fs.NDir{m, ks} : Fs.Node}>>)
    -> {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, M.clear(w, roots)) == M.fs_apply(CE2.rdall(ms), M.clear(w, roots)) : Fs.World}:
  match xb:
    case (+h8, +hm):
      match d:
        case (+mm, d1):
          match d1:
            case (+ks, +hc):
              RL63.EXT_PLAIN(xt, ms, z, M.clear(w, roots), mm, ks, hc, hu, hg, HI(CE2.plain(ms, z), T, hT), h8, hm,
                Tar.wcap(), {==}, Tar.u64_max(), {==}, 0, {==}, run(Tar.u64_max(), {==}, 0, {==}))

def PEXT_MK.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, rf: Sigma<&1, &1, {CWD(w) == True{} : Bool}, a => {M.ids_ok(w) == True{} : Bool}>, xbf: XBF(w, roots), xr: XRUN(xt, w, roots),
    +ms: List<&2, CE1.Mm>, +z: Nat, +hok: {CE21.msok(ms) == True{} : Bool}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool}, +e: Nat, +hz: {z == Nat.add(U32.to_nat(1024), e) : Nat})
    -> {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, M.clear(w, roots)) == M.fs_apply(CE2.rdall(ms), M.clear(w, roots)) : Fs.World}:
  match rf:
    case (+hcw, +hid):
      +C = M.clear(w, roots)
      +hU = Arr.BP.and.l(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), hid)
      +hG = Arr.BP.and.r(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), hid)
      +hu = Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.users(C), ""), M.acct_id(Fs.users(w), ""), None{},
        Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, l => M.acct_id(l, ""), Fs.users(C), Fs.users(w), CLU(roots, w)), AE(Fs.users(w), hU))
      +hg = Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.groups(C), ""), M.acct_id(Fs.groups(w), ""), None{},
        Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, l => M.acct_id(l, ""), Fs.groups(C), Fs.groups(w), CLG(roots, w)), AE(Fs.groups(w), hG))
      PX.d(xt, w, roots, ms, z, T, hT, hu, hg, xbf(ms, z, hok, er, T, hT, e, hz), xr(ms, z, hok, er, T, hT, e, hz),
        DIRS(M.nget(Fs.nodes(C), Fs.cwd(C)), CLD(roots, w, hcw)))

def PEXT_MK(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}, xbf: XBF(w, roots), xr: XRUN(xt, w, roots)) -> PEXT(xt, w, roots):
  ms => z => hok => er => T => hT => e => hz => PEXT_MK.k(xt, w, roots, RT_FS(w, roots, ok), xbf, xr, ms, z, hok, er, T, hT, e, hz)

# TOP
# ---

def EXP.k(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>, +z: Nat,
    +eB: {B == CE2.plain(ms, z) : List<&2, U32>}, +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>},
    +en: {Tar.run_list(B, False{}, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>},
    +x: {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, M.clear(w, roots)) == M.fs_apply(CE2.rdall(ms), M.clear(w, roots)) : Fs.World})
    -> {Tar.run_extract(B, False{}, "-", xt, Wo.clear(w, roots)) == M.fs_apply(Tar.run_list(B, False{}, "-", xt), Wo.clear(w, roots)) : Fs.World}:
  +C = M.clear(w, roots)
  %Equal.sym(List<&2, U32>, B, CE2.plain(ms, z), eB) : {Tar.run_extract(_, False{}, "-", xt, C) == M.fs_apply(Tar.run_list(B, False{}, "-", xt), C) : Fs.World}
  %Equal.sym(List<&2, Fs.Xe>, Tar.run_list(B, False{}, "-", xt), Wo.entries(w, roots), en) : {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, C) == M.fs_apply(_, C) : Fs.World}
  %er : {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, C) == M.fs_apply(_, C) : Fs.World}
  x

def EXP(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +B: List<&2, U32>,
    cen: CE18.CEN(w, roots, B), +en: {Tar.run_list(B, False{}, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>}, px: PEXT(xt, w, roots))
    -> {Tar.run_extract(B, False{}, "-", xt, Wo.clear(w, roots)) == M.fs_apply(Tar.run_list(B, False{}, "-", xt), Wo.clear(w, roots)) : Fs.World}:
  match cen:
    case (+ms, c1):
      match c1:
        case (+z, c2):
          match c2:
            case (+eB, c3):
              match c3:
                case (+er, c4):
                  match c4:
                    case (+hok, c5):
                      match c5:
                        case (+T, c6):
                          match c6:
                            case (+hT, c7):
                              match c7:
                                case (+e, +hz):
                                  EXP.k(xt, w, roots, B, ms, z, eB, er, en, px(ms, z, hok, er, T, hT, e, hz))

# tar_real, plain
def TOP_PLAIN(+xt: U32, +w: Fs.World, +roots: List<&2, String>, +level: U32, +threads: U32,
    cen: CE18.CEN(w, roots, Tar.run_create(w, roots, False{}, level, threads)),
    +en: {Tar.run_list(Tar.run_create(w, roots, False{}, level, threads), False{}, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>},
    +rt: {Wo.view(M.fs_apply(Wo.entries(w, roots), Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>},
    px: PEXT(xt, w, roots))
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, False{}, level, threads), False{}, "-", xt, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  RL1.TOP(xt, w, roots, False{}, level, threads, EXP(xt, w, roots, Tar.run_create(w, roots, False{}, level, threads), cen, en, px), en, rt)

# tar_real, either mode
def TOPR(+xt: U32, +w: Fs.World, +roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32,
    +en: {Tar.run_list(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt) == Wo.entries(w, roots) : List<&2, Fs.Xe>},
    +rt: {Wo.view(M.fs_apply(Wo.entries(w, roots), Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>},
    cen: CE18.CEN(w, roots, Tar.run_create(w, roots, False{}, level, threads)), px: PEXT(xt, w, roots), xg: EXTG(xt, w, roots, level, threads))
    -> {Wo.view(Tar.run_extract(Tar.run_create(w, roots, gz, level, threads), gz, "-", xt, Wo.clear(w, roots)), roots) == Wo.expect(w, roots) : List<&2, Fs.Ent>}:
  match gz:
    case False{}:
      TOP_PLAIN(xt, w, roots, level, threads, cen, en, rt, px)
    case True{}:
      RL1.TOP(xt, w, roots, True{}, level, threads, xg, en, rt)
