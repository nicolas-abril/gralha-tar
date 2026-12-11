# all_inside, frame lemmas: what each model change does to the ghost
# paths' walks (W: a walk that ends stays the same) and to their
# descriptors (GW: every ghost handle still walks to its directory).
# Changes (Chg): a node appended, a kid added, a kid removed whose inode
# has no kids (an empty directory or a non-directory) and which no walk
# ends at, metadata set, data written.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk

def mok(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{j}:
      True{}

def mnot(m: Maybe<&2, Nat>, +i: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{j}:
      Bool.not(Nat.is_eq(j, i))

def knil(ks: List<&2, Fs.Kid>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, t}:
      False{}

type Chg is Data:
  CApp{x: Fs.Node}
  CAdd{d: Nat, t: U64.U64, k: Fs.Kid}
  CRm{d: Nat, t: U64.U64, c: String, i: Nat}
  CMeta{d: Nat, m: Fs.Meta}
  CWr{d: Nat, t: U64.U64, off: Nat, bs: List<&2, U32>}

def chn(+ns: List<&2, Fs.Node>, ch: Chg) -> List<&2, Fs.Node>:
  match ch:
    case CApp{+x}:
      M.napp(ns, [x])
    case CAdd{+d, +t, +k}:
      M.nset(ns, d, M.n_addkid(M.nget(ns, d), t, k))
    case CRm{+d, +t, +c, i}:
      M.nset(ns, d, M.n_rmkid(M.nget(ns, d), t, c))
    case CMeta{+d, +m}:
      M.nset(ns, d, M.with_meta(M.nget(ns, d), m))
    case CWr{+d, +t, +off, +bs}:
      M.nset(ns, d, M.wr_node(M.nget(ns, d), t, off, bs))

# what a walk's end (or a found kid) must be for the change to keep it
def chpre(ch: Chg, m: Maybe<&2, Nat>) -> Bool:
  match ch:
    case CRm{d, t, c, +i}:
      mnot(m, i)
    case CApp{x}:
      mok(m)
    case CAdd{d, t, k}:
      mok(m)
    case CMeta{d, x}:
      mok(m)
    case CWr{d, t, off, bs}:
      mok(m)

# the change's own condition: a removed kid is the first of its name
# and has no kids
def chok(ch: Chg, +ns: List<&2, Fs.Node>) -> Bool:
  match ch:
    case CRm{+d, t, +c, +i}:
      Bool.and(T.meq(M.kfind(M.kids_of(M.nget(ns, d)), c), i), knil(M.kids_of(M.nget(ns, i))))
    case _:
      True{}

def chrm(ch: Chg) -> Bool:
  match ch:
    case CRm{d, t, c, i}:
      True{}
    case _:
      False{}

# Small facts
# -----------

def MNONE(-A: Type, +h: {None{} == Some{0n} : Maybe<&2, Nat>}) -> A:
  Arr.C1.Bool.clash.ft(A, Equal.cong(Maybe<&2, Nat>, Bool, m => mok(m), None{}, Some{0n}, h))

def MEQ(m: Maybe<&2, Nat>, +e: Nat, +h: {T.meq(m, e) == True{} : Bool}) -> {m == Some{e} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({None{} == Some{e} : Maybe<&2, Nat>}, h)
    case Some{+j}:
      Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, j, e, Pk.eq.true(j, e, h))

def NEQ_SYM(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a, b:
    case 0n, 0n:
      Arr.C1.Bool.clash.tf({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n, 1n+y:
      {==}
    case 1n+x, 0n:
      {==}
    case 1n+x, 1n+y:
      NEQ_SYM(x, y, h)

def NOTT(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def DFD_DIR.p(b: Bool, +ns: List<&2, Fs.Node>, +i: Nat, +e: Nat, +hb: {M.is_dir(M.nget(ns, i)) == b : Bool}, +h: {Bool.pick(M.Dr, b, M.DOk{i}, M.DBad{M.ENotDir{}}) == M.DOk{e} : M.Dr}) -> {M.is_dir(M.nget(ns, e)) == True{} : Bool}:
  match b:
    case True{}:
      +ie = Equal.cong(M.Dr, Nat, r => F4.dr_ino(r), M.DOk{i}, M.DOk{e}, h)
      %ie : {M.is_dir(M.nget(ns, _)) == True{} : Bool}
      hb
    case False{}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.nget(ns, e)) == True{} : Bool}, Equal.cong(M.Dr, Bool, r => F3.dr_ok(r), M.DBad{M.ENotDir{}}, M.DOk{e}, h))

def DFD_DIR(f: M.Fd, +ns: List<&2, Fs.Node>, +e: Nat, +h: {M.dfd(f, ns) == M.DOk{e} : M.Dr}) -> {M.is_dir(M.nget(ns, e)) == True{} : Bool}:
  match f:
    case M.FdNone{}:
      Arr.C1.Bool.clash.ft({M.is_dir(M.nget(ns, e)) == True{} : Bool}, Equal.cong(M.Dr, Bool, r => F3.dr_ok(r), M.DBad{M.EOther{}}, M.DOk{e}, h))
    case M.FdOpen{+i, wr, off}:
      DFD_DIR.p(M.is_dir(M.nget(ns, i)), ns, i, e, {==}, h)


def KNIL(ks: List<&2, Fs.Kid>, +h: {knil(ks) == True{} : Bool}) -> {ks == [] : List<&2, Fs.Kid>}:
  match ks:
    case Nil{}:
      {==}
    case Con{k, t}:
      Arr.C1.Bool.clash.ft({Con{k, t} == [] : List<&2, Fs.Kid>}, h)

# Kid lists
# ---------

def KFA.c(b: Bool, +i: Nat, +A: Maybe<&2, Nat>, +B: Maybe<&2, Nat>, +h: {mok(Bool.pick(Maybe<&2, Nat>, b, Some{i}, B)) == True{} : Bool}, ih: @+hb: {mok(B) == True{} : Bool} -> {A == B : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, b, Some{i}, A) == Bool.pick(Maybe<&2, Nat>, b, Some{i}, B) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => Bool.pick(Maybe<&2, Nat>, False{}, Some{i}, m), A, B, ih(h))

# a found name is found the same after a kid is appended
def KFA(ks: List<&2, Fs.Kid>, +c: String, +k: Fs.Kid, +h: {mok(M.kfind(ks, c)) == True{} : Bool}) -> {M.kfind(M.kapp(ks, k), c) == M.kfind(ks, c) : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.kfind(M.kapp([], k), c) == M.kfind([], c) : Maybe<&2, Nat>}, h)
    case Con{Fs.Kid{+m, +i}, +t}:
      KFA.c(String.eq(m, c), i, M.kfind(M.kapp(t, k), c), M.kfind(t, c), h, e => KFA(t, c, k, e))

def KFR.e(b: Bool, +x: Nat, +i: Nat, +B: Maybe<&2, Nat>, +hx: {x == i : Nat}, +h: {mnot(Bool.pick(Maybe<&2, Nat>, b, Some{x}, B), i) == True{} : Bool}) -> {B == Bool.pick(Maybe<&2, Nat>, b, Some{x}, B) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      +r = Equal.cong(Nat, Bool, z => Bool.not(Nat.is_eq(z, i)), x, i, hx)
      +ii = Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_eq(i, i), True{}, Pk.eq.refl(i))
      Arr.C1.Bool.clash.ft({B == Some{x} : Maybe<&2, Nat>}, Equal.trans(Bool, False{}, Bool.not(Nat.is_eq(x, i)), True{}, Equal.sym(Bool, Bool.not(Nat.is_eq(x, i)), False{}, Equal.trans(Bool, Bool.not(Nat.is_eq(x, i)), Bool.not(Nat.is_eq(i, i)), False{}, r, ii)), h))
    case False{}:
      {==}

def KFR.d(b: Bool, +x: Nat, +i: Nat, +A: Maybe<&2, Nat>, +B: Maybe<&2, Nat>, +h: {mnot(Bool.pick(Maybe<&2, Nat>, b, Some{x}, B), i) == True{} : Bool}, ih: @+hb: {mnot(B, i) == True{} : Bool} -> {A == B : Maybe<&2, Nat>}) -> {Bool.pick(Maybe<&2, Nat>, b, Some{x}, A) == Bool.pick(Maybe<&2, Nat>, b, Some{x}, B) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, m => Bool.pick(Maybe<&2, Nat>, False{}, Some{x}, m), A, B, ih(h))

def KFR.c(b0: Bool, +m: String, +x: Nat, +t: List<&2, Fs.Kid>, +c0: String, +c: String, +i: Nat, +hi: {Bool.pick(Maybe<&2, Nat>, b0, Some{x}, M.kfind(t, c0)) == Some{i} : Maybe<&2, Nat>}, +h: {mnot(Bool.pick(Maybe<&2, Nat>, String.eq(m, c), Some{x}, M.kfind(t, c)), i) == True{} : Bool}, ih: @+hi2: {M.kfind(t, c0) == Some{i} : Maybe<&2, Nat>} -> @+hb: {mnot(M.kfind(t, c), i) == True{} : Bool} -> {M.kfind(M.krm(t, c0), c) == M.kfind(t, c) : Maybe<&2, Nat>}) -> {M.kfind(Bool.pick(List<&2, Fs.Kid>, b0, t, Fs.Kid{m, x} <> M.krm(t, c0)), c) == Bool.pick(Maybe<&2, Nat>, String.eq(m, c), Some{x}, M.kfind(t, c)) : Maybe<&2, Nat>}:
  match b0:
    case True{}:
      +hx = Equal.cong(Maybe<&2, Nat>, Nat, z => M.mdef(z, 0n), Some{x}, Some{i}, hi)
      KFR.e(String.eq(m, c), x, i, M.kfind(t, c), hx, h)
    case False{}:
      KFR.d(String.eq(m, c), x, i, M.kfind(M.krm(t, c0), c), M.kfind(t, c), h, hb => ih(hi, hb))

# a name found (not at i) is found the same after the first kid named c0
# (which is i) is removed
def KFR(ks: List<&2, Fs.Kid>, +c0: String, +c: String, +i: Nat, +hi: {M.kfind(ks, c0) == Some{i} : Maybe<&2, Nat>}, +h: {mnot(M.kfind(ks, c), i) == True{} : Bool}) -> {M.kfind(M.krm(ks, c0), c) == M.kfind(ks, c) : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.kfind(M.krm([], c0), c) == M.kfind([], c) : Maybe<&2, Nat>}, h)
    case Con{Fs.Kid{+m, +x}, +t}:
      KFR.c(String.eq(m, c0), m, x, t, c0, c, i, hi, h, a => b => KFR(t, c0, c, i, a, b))

# Nodes
# -----

def KA_N(x: Fs.Node, +c: String, +t: U64.U64, +k: Fs.Kid, +h: {mok(M.kfind(M.kids_of(x), c)) == True{} : Bool}) -> {M.kfind(M.kids_of(M.n_addkid(x, t, k)), c) == M.kfind(M.kids_of(x), c) : Maybe<&2, Nat>}:
  match x:
    case Fs.NDir{m, +ks}:
      KFA(ks, c, k, h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, g}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def KR_N(x: Fs.Node, +c0: String, +c: String, +i: Nat, +t: U64.U64, +hi: {M.kfind(M.kids_of(x), c0) == Some{i} : Maybe<&2, Nat>}, +h: {mnot(M.kfind(M.kids_of(x), c), i) == True{} : Bool}) -> {M.kfind(M.kids_of(M.n_rmkid(x, t, c0)), c) == M.kfind(M.kids_of(x), c) : Maybe<&2, Nat>}:
  match x:
    case Fs.NDir{m, +ks}:
      KFR(ks, c0, c, i, hi, h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, g}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def KM_N(x: Fs.Node, +m: Fs.Meta) -> {M.kids_of(M.with_meta(x, m)) == M.kids_of(x) : List<&2, Fs.Kid>}:
  match x:
    case Fs.NDir{o, ks}:
      {==}
    case Fs.NReg{o, d}:
      {==}
    case Fs.NSym{o, g}:
      {==}
    case Fs.NFifo{o}:
      {==}
    case Fs.NDev{o, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def KW_N(x: Fs.Node, +t: U64.U64, +off: Nat, +bs: List<&2, U32>) -> {M.kids_of(M.wr_node(x, t, off, bs)) == M.kids_of(x) : List<&2, Fs.Kid>}:
  match x:
    case Fs.NDir{o, ks}:
      {==}
    case Fs.NReg{Fs.Meta{a, b, c, d, e}, g}:
      {==}
    case Fs.NSym{o, g}:
      {==}
    case Fs.NFifo{o}:
      {==}
    case Fs.NDev{o, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def DA_N(x: Fs.Node, +t: U64.U64, +k: Fs.Kid) -> {M.is_dir(M.n_addkid(x, t, k)) == M.is_dir(x) : Bool}:
  match x:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, g}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def DR_N(x: Fs.Node, +t: U64.U64, +c: String) -> {M.is_dir(M.n_rmkid(x, t, c)) == M.is_dir(x) : Bool}:
  match x:
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, g}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def DM_N(x: Fs.Node, +m: Fs.Meta) -> {M.is_dir(M.with_meta(x, m)) == M.is_dir(x) : Bool}:
  match x:
    case Fs.NDir{o, ks}:
      {==}
    case Fs.NReg{o, d}:
      {==}
    case Fs.NSym{o, g}:
      {==}
    case Fs.NFifo{o}:
      {==}
    case Fs.NDev{o, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

def DW_N(x: Fs.Node, +t: U64.U64, +off: Nat, +bs: List<&2, U32>) -> {M.is_dir(M.wr_node(x, t, off, bs)) == M.is_dir(x) : Bool}:
  match x:
    case Fs.NDir{o, ks}:
      {==}
    case Fs.NReg{Fs.Meta{a, b, c, d, e}, g}:
      {==}
    case Fs.NSym{o, g}:
      {==}
    case Fs.NFifo{o}:
      {==}
    case Fs.NDev{o, b, y, z}:
      {==}
    case Fs.NFree{}:
      {==}

# Node lists
# ----------

def KS_ADD(ns: List<&2, Fs.Node>, d: Nat, j: Nat, +c: String, +t: U64.U64, +k: Fs.Kid, +h: {mok(M.kfind(M.kids_of(M.nget(ns, j)), c)) == True{} : Bool}) -> {M.kfind(M.kids_of(M.nget(M.nset(ns, d, M.n_addkid(M.nget(ns, d), t, k)), j)), c) == M.kfind(M.kids_of(M.nget(ns, j)), c) : Maybe<&2, Nat>}:
  match ns, d, j:
    case Nil{}, d, j:
      {==}
    case Con{+x, r}, 0n, 0n:
      KA_N(x, c, t, k, h)
    case Con{x, r}, 0n, 1n+q:
      {==}
    case Con{x, r}, 1n+p, 0n:
      {==}
    case Con{x, r}, 1n+p, 1n+q:
      KS_ADD(r, p, q, c, t, k, h)

def KS_RM(ns: List<&2, Fs.Node>, d: Nat, j: Nat, +c0: String, +c: String, +i: Nat, +t: U64.U64, +hi: {M.kfind(M.kids_of(M.nget(ns, d)), c0) == Some{i} : Maybe<&2, Nat>}, +h: {mnot(M.kfind(M.kids_of(M.nget(ns, j)), c), i) == True{} : Bool}) -> {M.kfind(M.kids_of(M.nget(M.nset(ns, d, M.n_rmkid(M.nget(ns, d), t, c0)), j)), c) == M.kfind(M.kids_of(M.nget(ns, j)), c) : Maybe<&2, Nat>}:
  match ns, d, j:
    case Nil{}, d, j:
      {==}
    case Con{+x, r}, 0n, 0n:
      KR_N(x, c0, c, i, t, hi, h)
    case Con{x, r}, 0n, 1n+q:
      {==}
    case Con{x, r}, 1n+p, 0n:
      {==}
    case Con{x, r}, 1n+p, 1n+q:
      KS_RM(r, p, q, c0, c, i, t, hi, h)

# a node replaced by one with the same kids
def KS_SET(ns: List<&2, Fs.Node>, d: Nat, j: Nat, +n: Fs.Node, +hk: {M.kids_of(n) == M.kids_of(M.nget(ns, d)) : List<&2, Fs.Kid>}) -> {M.kids_of(M.nget(M.nset(ns, d, n), j)) == M.kids_of(M.nget(ns, j)) : List<&2, Fs.Kid>}:
  match ns, d, j:
    case Nil{}, d, j:
      {==}
    case Con{x, r}, 0n, 0n:
      hk
    case Con{x, r}, 0n, 1n+q:
      {==}
    case Con{x, r}, 1n+p, 0n:
      {==}
    case Con{x, r}, 1n+p, 1n+q:
      KS_SET(r, p, q, n, hk)

def KS_APP(ns: List<&2, Fs.Node>, +x: Fs.Node, j: Nat, +c: String, +h: {mok(M.kfind(M.kids_of(M.nget(ns, j)), c)) == True{} : Bool}) -> {M.kfind(M.kids_of(M.nget(M.napp(ns, [x]), j)), c) == M.kfind(M.kids_of(M.nget(ns, j)), c) : Maybe<&2, Nat>}:
  match ns, j:
    case Nil{}, j:
      Arr.C1.Bool.clash.ft({M.kfind(M.kids_of(M.nget(M.napp([], [x]), j)), c) == M.kfind(M.kids_of(M.nget([], j)), c) : Maybe<&2, Nat>}, h)
    case Con{y, r}, 0n:
      {==}
    case Con{y, r}, 1n+q:
      KS_APP(r, x, q, c, h)

# a node replaced by one of the same kind: directories stay directories
def ID_SET(ns: List<&2, Fs.Node>, d: Nat, j: Nat, +n: Fs.Node, +hk: {M.is_dir(n) == M.is_dir(M.nget(ns, d)) : Bool}, +h: {M.is_dir(M.nget(ns, j)) == True{} : Bool}) -> {M.is_dir(M.nget(M.nset(ns, d, n), j)) == True{} : Bool}:
  match ns, d, j:
    case Nil{}, d, j:
      h
    case Con{x, r}, 0n, 0n:
      Equal.trans(Bool, M.is_dir(n), M.is_dir(x), True{}, hk, h)
    case Con{x, r}, 0n, 1n+q:
      h
    case Con{x, r}, 1n+p, 0n:
      h
    case Con{x, r}, 1n+p, 1n+q:
      ID_SET(r, p, q, n, hk, h)

def ID_APP(ns: List<&2, Fs.Node>, +x: Fs.Node, j: Nat, +h: {M.is_dir(M.nget(ns, j)) == True{} : Bool}) -> {M.is_dir(M.nget(M.napp(ns, [x]), j)) == True{} : Bool}:
  match ns, j:
    case Nil{}, j:
      Arr.C1.Bool.clash.ft({M.is_dir(M.nget(M.napp([], [x]), j)) == True{} : Bool}, h)
    case Con{y, r}, 0n:
      h
    case Con{y, r}, 1n+q:
      ID_APP(r, x, q, h)

# Changes
# -------

def KS(ch: Chg, +ns: List<&2, Fs.Node>, +j: Nat, +c: String, +hok: {chok(ch, ns) == True{} : Bool}, +h: {chpre(ch, M.kfind(M.kids_of(M.nget(ns, j)), c)) == True{} : Bool}) -> {M.kfind(M.kids_of(M.nget(chn(ns, ch), j)), c) == M.kfind(M.kids_of(M.nget(ns, j)), c) : Maybe<&2, Nat>}:
  match ch:
    case CApp{+x}:
      KS_APP(ns, x, j, c, h)
    case CAdd{+d, +t, +k}:
      KS_ADD(ns, d, j, c, t, k, h)
    case CRm{+d, +t, +c0, +i}:
      +a = T.meq(M.kfind(M.kids_of(M.nget(ns, d)), c0), i)
      +hi = MEQ(M.kfind(M.kids_of(M.nget(ns, d)), c0), i, F1.andl(a, knil(M.kids_of(M.nget(ns, i))), hok))
      KS_RM(ns, d, j, c0, c, i, t, hi, h)
    case CMeta{+d, +m}:
      Equal.cong(List<&2, Fs.Kid>, Maybe<&2, Nat>, ks => M.kfind(ks, c), M.kids_of(M.nget(chn(ns, CMeta{d, m}), j)), M.kids_of(M.nget(ns, j)), KS_SET(ns, d, j, M.with_meta(M.nget(ns, d), m), KM_N(M.nget(ns, d), m)))
    case CWr{+d, +t, +off, +bs}:
      Equal.cong(List<&2, Fs.Kid>, Maybe<&2, Nat>, ks => M.kfind(ks, c), M.kids_of(M.nget(chn(ns, CWr{d, t, off, bs}), j)), M.kids_of(M.nget(ns, j)), KS_SET(ns, d, j, M.wr_node(M.nget(ns, d), t, off, bs), KW_N(M.nget(ns, d), t, off, bs)))

# a directory stays a directory
def ID(ch: Chg, +ns: List<&2, Fs.Node>, +j: Nat, +h: {M.is_dir(M.nget(ns, j)) == True{} : Bool}) -> {M.is_dir(M.nget(chn(ns, ch), j)) == True{} : Bool}:
  match ch:
    case CApp{+x}:
      ID_APP(ns, x, j, h)
    case CAdd{+d, +t, +k}:
      ID_SET(ns, d, j, M.n_addkid(M.nget(ns, d), t, k), DA_N(M.nget(ns, d), t, k), h)
    case CRm{+d, +t, +c0, i}:
      ID_SET(ns, d, j, M.n_rmkid(M.nget(ns, d), t, c0), DR_N(M.nget(ns, d), t, c0), h)
    case CMeta{+d, +m}:
      ID_SET(ns, d, j, M.with_meta(M.nget(ns, d), m), DM_N(M.nget(ns, d), m), h)
    case CWr{+d, +t, +off, +bs}:
      ID_SET(ns, d, j, M.wr_node(M.nget(ns, d), t, off, bs), DW_N(M.nget(ns, d), t, off, bs), h)

# a directory with a kid is not the removed (kid-less) inode
def WNI.b(b: Bool, +ns: List<&2, Fs.Node>, +j: Nat, +i: Nat, +c: String, +hb: {Nat.is_eq(j, i) == b : Bool}, +hn: {knil(M.kids_of(M.nget(ns, i))) == True{} : Bool}, +h: {mnot(M.kfind(M.kids_of(M.nget(ns, j)), c), i) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case True{}:
      +ji = Pk.eq.true(j, i, hb)
      +kn = KNIL(M.kids_of(M.nget(ns, i)), hn)
      +E = {
        %Equal.sym(Nat, j, i, ji) : {mnot(M.kfind(M.kids_of(M.nget(ns, _)), c), i) == False{} : Bool}
        %Equal.sym(List<&2, Fs.Kid>, M.kids_of(M.nget(ns, i)), [], kn) : {mnot(M.kfind(_, c), i) == False{} : Bool}
        {==}
      : {mnot(M.kfind(M.kids_of(M.nget(ns, j)), c), i) == False{} : Bool}}
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, mnot(M.kfind(M.kids_of(M.nget(ns, j)), c), i), True{}, Equal.sym(Bool, mnot(M.kfind(M.kids_of(M.nget(ns, j)), c), i), False{}, E), h))
    case False{}:
      {==}

def WSOK(ch: Chg, m: Maybe<&2, Nat>, +ns: List<&2, Fs.Node>, +c: String, +hok: {chok(ch, ns) == True{} : Bool}, +h: {chpre(ch, T.wstep(m, ns, c)) == True{} : Bool}) -> {chpre(ch, m) == True{} : Bool}:
  match ch, m:
    case CRm{+d, t, +c0, +i}, Some{+j}:
      +a = T.meq(M.kfind(M.kids_of(M.nget(ns, d)), c0), i)
      WNI.b(Nat.is_eq(j, i), ns, j, i, c, {==}, F1.andr(a, knil(M.kids_of(M.nget(ns, i))), hok), h)
    case CRm{d, t, c0, i}, None{}:
      Arr.C1.Bool.clash.ft({chpre(CRm{d, t, c0, i}, None{}) == True{} : Bool}, h)
    case CApp{x}, Some{j}:
      {==}
    case CApp{x}, None{}:
      Arr.C1.Bool.clash.ft({chpre(CApp{x}, None{}) == True{} : Bool}, h)
    case CAdd{d, t, k}, Some{j}:
      {==}
    case CAdd{d, t, k}, None{}:
      Arr.C1.Bool.clash.ft({chpre(CAdd{d, t, k}, None{}) == True{} : Bool}, h)
    case CMeta{d, x}, Some{j}:
      {==}
    case CMeta{d, x}, None{}:
      Arr.C1.Bool.clash.ft({chpre(CMeta{d, x}, None{}) == True{} : Bool}, h)
    case CWr{d, t, off, bs}, Some{j}:
      {==}
    case CWr{d, t, off, bs}, None{}:
      Arr.C1.Bool.clash.ft({chpre(CWr{d, t, off, bs}, None{}) == True{} : Bool}, h)

def WS(+ch: Chg, m: Maybe<&2, Nat>, +ns: List<&2, Fs.Node>, +c: String, +hok: {chok(ch, ns) == True{} : Bool}, +h: {chpre(ch, T.wstep(m, ns, c)) == True{} : Bool}) -> {T.wstep(m, chn(ns, ch), c) == T.wstep(m, ns, c) : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      KS(ch, ns, j, c, hok, h)

# a walk that ends (where the change allows) is the same after the change
def W(+ch: Chg, p: List<&2, String>, +ns: List<&2, Fs.Node>, +cw: Nat, +hok: {chok(ch, ns) == True{} : Bool}, +h: {chpre(ch, T.walk(p, ns, cw)) == True{} : Bool}) -> {T.walk(p, chn(ns, ch), cw) == T.walk(p, ns, cw) : Maybe<&2, Nat>}:
  match p:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +N = chn(ns, ch)
      +ih = W(ch, t, ns, cw, hok, WSOK(ch, T.walk(t, ns, cw), ns, c, hok, h))
      Equal.trans(Maybe<&2, Nat>, T.wstep(T.walk(t, N, cw), N, c), T.wstep(T.walk(t, ns, cw), N, c), T.wstep(T.walk(t, ns, cw), ns, c),
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Nat>, z => T.wstep(z, N, c), T.walk(t, N, cw), T.walk(t, ns, cw), ih),
        WS(ch, T.walk(t, ns, cw), ns, c, hok, h))

# Ghost handles
# -------------

def dpre(ch: Chg, dr: M.Dr) -> Bool:
  match dr:
    case M.DOk{+e}:
      chpre(ch, Some{e})
    case M.DBad{x}:
      True{}

def gpre(+ch: Chg, gs: List<&2, T.Gh>, +ps: M.Ps) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{T.Gh{+f, p}, t}:
      Bool.and(dpre(ch, M.dres(ps, M.DFd{f})), gpre(ch, t, ps))

def GOK.r(+ch: Chg, +f: M.Fd, w: Fs.World, +p: List<&2, String>, dr: M.Dr, +hok: {chok(ch, Fs.nodes(w)) == True{} : Bool}, +hd: {M.dfd(f, Fs.nodes(w)) == dr : M.Dr}, +hpre: {dpre(ch, dr) == True{} : Bool}, +h: {T.gok(p, w, dr) == True{} : Bool}) -> {T.gok(p, M.w_nodes(w, chn(Fs.nodes(w), ch)), M.dfd(f, chn(Fs.nodes(w), ch))) == True{} : Bool}:
  match w, dr:
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}, M.DBad{x}:
      Arr.C1.Bool.clash.ft({T.gok(p, Fs.World{chn(ns, ch), r, cw, us, gs, u, g, k, t}, M.dfd(f, chn(ns, ch))) == True{} : Bool}, h)
    case Fs.World{+ns, +r, +cw, +us, +gs, +u, +g, +k, +t}, M.DOk{+e}:
      +N = chn(ns, ch)
      +hw = MEQ(T.walk(p, ns, cw), e, h)
      +hp = Equal.trans(Bool, chpre(ch, T.walk(p, ns, cw)), chpre(ch, Some{e}), True{}, Equal.cong(Maybe<&2, Nat>, Bool, m => chpre(ch, m), T.walk(p, ns, cw), Some{e}, hw), hpre)
      +hW = W(ch, p, ns, cw, hok, hp)
      +hd2 = F4.DFK(f, ns, N, e, hd, ID(ch, ns, e, DFD_DIR(f, ns, e, hd)))
      %Equal.sym(M.Dr, M.dfd(f, N), M.DOk{e}, hd2) : {T.gok(p, Fs.World{N, r, cw, us, gs, u, g, k, t}, _) == True{} : Bool}
      %Equal.sym(Maybe<&2, Nat>, T.walk(p, N, cw), T.walk(p, ns, cw), hW) : {T.meq(_, e) == True{} : Bool}
      h

def GOK(+ch: Chg, +f: M.Fd, +w: Fs.World, +p: List<&2, String>, +hok: {chok(ch, Fs.nodes(w)) == True{} : Bool}, +hpre: {dpre(ch, M.dfd(f, Fs.nodes(w))) == True{} : Bool}, +h: {T.gok(p, w, M.dfd(f, Fs.nodes(w))) == True{} : Bool}) -> {T.gok(p, M.w_nodes(w, chn(Fs.nodes(w), ch)), M.dfd(f, chn(Fs.nodes(w), ch))) == True{} : Bool}:
  GOK.r(ch, f, w, p, M.dfd(f, Fs.nodes(w)), hok, {==}, hpre, h)

def AND(a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(False{}, b) == True{} : Bool}, ha)

# every ghost handle still walks to its directory after a change
def GW(+ch: Chg, w: Fs.World, +fds: List<&2, M.Fd>, gs: List<&2, T.Gh>, +hok: {chok(ch, Fs.nodes(w)) == True{} : Bool}, +hpre: {gpre(ch, gs, M.Ps{w, fds}) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.Ps{M.w_nodes(w, chn(Fs.nodes(w), ch)), fds}) == True{} : Bool}:
  match w:
    case Fs.World{+ns, +r, +cw, +us, +gs2, +u, +g, +k, +t}:
      match gs:
        case Nil{}:
          {==}
        case Con{T.Gh{+f, +p}, +rest}:
          +W0 = {Fs.World{ns, r, cw, us, gs2, u, g, k, t} : Fs.World}
          +a = T.gok(p, W0, M.dfd(M.fget(fds, f), ns))
          +b = T.gnot(rest, f)
          +c = T.gw(rest, M.Ps{W0, fds})
          +hab = F1.andl(Bool.and(a, b), c, h)
          +hpa = F1.andl(dpre(ch, M.dfd(M.fget(fds, f), ns)), gpre(ch, rest, M.Ps{W0, fds}), hpre)
          +hpr = F1.andr(dpre(ch, M.dfd(M.fget(fds, f), ns)), gpre(ch, rest, M.Ps{W0, fds}), hpre)
          +g1 = GOK(ch, M.fget(fds, f), W0, p, hok, hpa, F1.andl(a, b, hab))
          AND(Bool.and(T.gok(p, M.w_nodes(W0, chn(ns, ch)), M.dfd(M.fget(fds, f), chn(ns, ch))), b), T.gw(rest, M.Ps{M.w_nodes(W0, chn(ns, ch)), fds}),
            AND(T.gok(p, M.w_nodes(W0, chn(ns, ch)), M.dfd(M.fget(fds, f), chn(ns, ch))), b, g1, F1.andr(a, b, hab)),
            GW(ch, W0, fds, rest, hok, hpr, F1.andr(Bool.and(a, b), c, h)))

def DPRE(ch: Chg, dr: M.Dr, +hn: {chrm(ch) == False{} : Bool}) -> {dpre(ch, dr) == True{} : Bool}:
  match ch, dr:
    case CRm{d, t, c, i}, dr:
      Arr.C1.Bool.clash.tf({dpre(CRm{d, t, c, i}, dr) == True{} : Bool}, hn)
    case CApp{x}, M.DOk{e}:
      {==}
    case CApp{x}, M.DBad{y}:
      {==}
    case CAdd{d, t, k}, M.DOk{e}:
      {==}
    case CAdd{d, t, k}, M.DBad{y}:
      {==}
    case CMeta{d, m}, M.DOk{e}:
      {==}
    case CMeta{d, m}, M.DBad{y}:
      {==}
    case CWr{d, t, o, bs}, M.DOk{e}:
      {==}
    case CWr{d, t, o, bs}, M.DBad{y}:
      {==}

# a change that removes nothing: no condition on the handles
def GPRE(+ch: Chg, gs: List<&2, T.Gh>, +ps: M.Ps, +hn: {chrm(ch) == False{} : Bool}) -> {gpre(ch, gs, ps) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, p}, +t}:
      AND(dpre(ch, M.dres(ps, M.DFd{f})), gpre(ch, t, ps), DPRE(ch, M.dres(ps, M.DFd{f}), hn), GPRE(ch, t, ps, hn))

# Descriptors
# -----------

def GF.r(+f: Nat, +p: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, +x: M.Fd, dr: M.Dr, +hd: {M.dfd(M.fget(fds, f), Fs.nodes(w)) == dr : M.Dr}, +h: {T.gok(p, w, dr) == True{} : Bool}) -> {T.gok(p, w, M.dfd(M.fget(M.fadd(fds, x), f), Fs.nodes(w))) == True{} : Bool}:
  match dr:
    case M.DBad{y}:
      Arr.C1.Bool.clash.ft({T.gok(p, w, M.dfd(M.fget(M.fadd(fds, x), f), Fs.nodes(w))) == True{} : Bool}, h)
    case M.DOk{+e}:
      +eq = F3.FGA_LT(fds, f, x, F3.FD_LT(fds, f, Fs.nodes(w), e, hd))
      %Equal.sym(M.Fd, M.fget(M.fadd(fds, x), f), M.fget(fds, f), eq) : {T.gok(p, w, M.dfd(_, Fs.nodes(w))) == True{} : Bool}
      %Equal.sym(M.Dr, M.dfd(M.fget(fds, f), Fs.nodes(w)), M.DOk{e}, hd) : {T.gok(p, w, _) == True{} : Bool}
      h

# a new descriptor leaves the ghost handles' directories
def GW_FADD(+w: Fs.World, +fds: List<&2, M.Fd>, +x: M.Fd, gs: List<&2, T.Gh>, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.Ps{w, M.fadd(fds, x)}) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, +p}, +rest}:
      +a = T.gok(p, w, M.dfd(M.fget(fds, f), Fs.nodes(w)))
      +b = T.gnot(rest, f)
      +c = T.gw(rest, M.Ps{w, fds})
      +hab = F1.andl(Bool.and(a, b), c, h)
      AND(Bool.and(T.gok(p, w, M.dfd(M.fget(M.fadd(fds, x), f), Fs.nodes(w))), b), T.gw(rest, M.Ps{w, M.fadd(fds, x)}),
        AND(T.gok(p, w, M.dfd(M.fget(M.fadd(fds, x), f), Fs.nodes(w))), b, GF.r(f, p, w, fds, x, M.dfd(M.fget(fds, f), Fs.nodes(w)), {==}, F1.andl(a, b, hab)), F1.andr(a, b, hab)),
        GW_FADD(w, fds, x, rest, F1.andr(Bool.and(a, b), c, h)))

# a descriptor with no ghost handle changed (closed, written)
def GW_FSET(+w: Fs.World, +fds: List<&2, M.Fd>, +x: Nat, +y: M.Fd, gs: List<&2, T.Gh>, +hn: {T.gnot(gs, x) == True{} : Bool}, +h: {T.gw(gs, M.Ps{w, fds}) == True{} : Bool}) -> {T.gw(gs, M.Ps{w, M.fset(fds, x, y)}) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Gh{+f, +p}, +rest}:
      +a = T.gok(p, w, M.dfd(M.fget(fds, f), Fs.nodes(w)))
      +b = T.gnot(rest, f)
      +c = T.gw(rest, M.Ps{w, fds})
      +hab = F1.andl(Bool.and(a, b), c, h)
      +nx = NEQ_SYM(f, x, NOTT(Nat.is_eq(f, x), F1.andl(Bool.not(Nat.is_eq(f, x)), T.gnot(rest, x), hn)))
      +eq = F3.FGS_NE(fds, x, f, y, nx)
      +g1 = {
        %Equal.sym(M.Fd, M.fget(M.fset(fds, x, y), f), M.fget(fds, f), eq) : {T.gok(p, w, M.dfd(_, Fs.nodes(w))) == True{} : Bool}
        F1.andl(a, b, hab)
      : {T.gok(p, w, M.dfd(M.fget(M.fset(fds, x, y), f), Fs.nodes(w))) == True{} : Bool}}
      AND(Bool.and(T.gok(p, w, M.dfd(M.fget(M.fset(fds, x, y), f), Fs.nodes(w))), b), T.gw(rest, M.Ps{w, M.fset(fds, x, y)}),
        AND(T.gok(p, w, M.dfd(M.fget(M.fset(fds, x, y), f), Fs.nodes(w))), b, g1, F1.andr(a, b, hab)),
        GW_FSET(w, fds, x, y, rest, F1.andr(Bool.not(Nat.is_eq(f, x)), T.gnot(rest, x), hn), F1.andr(Bool.and(a, b), c, h)))
