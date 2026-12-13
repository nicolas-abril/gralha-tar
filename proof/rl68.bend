# bridge-ext, layer 68 (hand): the archive file's frame at the extraction
# world, RL66.FX0T (tar x -f F of the file tar c wrote).
#   W1 = mknode(w, cwd, F, NReg{m0, B}) (cl11 W1): cwd's kids gain Kid{F, i}
#     with i = nlen(nodes w) (cl11 KID1), F was not there (arch_ok), so
#     kfind finds i (KFN); node i is NReg{m0, B} (fsm1 ngapp_len), kept by
#     the n_addkid at cwd (xf8 NSP + BAD): MKW.
#   clear_go(roots, W1): each rmkid at cwd removes a root /= F (arch_ok's
#     sfresh), which keeps both facts (xf8 RMK): CLR.
#   No descriptor is open: fdw_ok([FdNone]) by computation.
#   FX0(w, roots, f, B, ok, fo, hd0, hdk) : Sigma iF. XF8.FX(Ps{clear(W1), [FdNone]}, f, iF, B)
#   = RL66.FX0T()'s body (this file does not import rl66: it is costly to
#   check; PROOF.bend passes FX0 where FX0T() is expected).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../world.bend as Wo
import ./fsm1.bend as F1
import ./cl11.bend as C11
import ./xf8.bend as XF8
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

# Bool and Nat
# ------------

def NER(n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      NER(p)

def NOTT(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ORF(a: Bool, +b: Bool, +h: {Bool.or(a, b) == True{} : Bool}, +ha: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.tf({b == True{} : Bool}, ha)
    case False{}:
      h

def ULH(a: Bool, b: Bool, +ha: {a == True{} : Bool}, +hb: {b == False{} : Bool}) -> {XF8.ulh(a, b) == True{} : Bool}:
  match a:
    case True{}:
      match b:
        case True{}:
          Arr.C1.Bool.clash.tf({XF8.ulh(True{}, True{}) == True{} : Bool}, hb)
        case False{}:
          {==}
    case False{}:
      Arr.C1.Bool.clash.ft({XF8.ulh(False{}, b) == True{} : Bool}, ha)

# The law's premises
# ------------------

def CWD(+w: Fs.World) -> Bool:
  M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w)))

# the cwd is a directory (rt_ok's fs_ok; rl64 RT_FS's route)
def HCW(+w: Fs.World, roots: List<&2, String>, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}) -> {CWD(w) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +nr = M.nget(ns, Fs.root(w))
  +nc = M.nget(ns, Fs.cwd(w))
  +hfi = F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(nc)), ok)
  +hfs = F1.andl(M.fs_ok(w), M.ids_ok(w), hfi)
  +hd = F1.andl(Bool.and(M.is_dir(nr), M.is_dir(nc)), Bool.and(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns))), hfs)
  F1.andr(M.is_dir(nr), M.is_dir(nc), hd)

# arch_ok of a file name: its model part
def HMA(+w: Fs.World, +roots: List<&2, String>, +f: String, +hd0: {String.eq(f, "-") == False{} : Bool}, +h: {Wo.arch_ok(w, roots, f) == True{} : Bool})
    -> {Bool.and(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f)) == True{} : Bool}:
  ORF(String.eq(f, "-"), Bool.and(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f)),
    F1.andl(M.arch_ok(w, roots, f), Bool.and(Bool.and(Hd.utf8_ok(f), Tar.fits(65536n, f)), Wo.u8_all(roots)), h), hd0)

# Kid lists
# ---------

def KFN.c(b: Bool, +j: Nat, +t: List<&2, Fs.Kid>, +F: String, +i: Nat,
    +h: {Maybe.is_none(&2, Nat, Bool.pick(Maybe<&2, Nat>, b, Some{j}, M.kfind(t, F))) == True{} : Bool},
    ih: @+h2: {Maybe.is_none(&2, Nat, M.kfind(t, F)) == True{} : Bool} -> {M.kfind(M.kapp(t, Fs.Kid{F, i}), F) == Some{i} : Maybe<&2, Nat>})
    -> {Bool.pick(Maybe<&2, Nat>, b, Some{j}, M.kfind(M.kapp(t, Fs.Kid{F, i}), F)) == Some{i} : Maybe<&2, Nat>}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({Some{j} == Some{i} : Maybe<&2, Nat>}, h)
    case False{}:
      ih(h)

# appending Kid{F, i} to a list without F: kfind finds i
def KFN(ks: List<&2, Fs.Kid>, +F: String, +i: Nat, +h: {Maybe.is_none(&2, Nat, M.kfind(ks, F)) == True{} : Bool})
    -> {M.kfind(M.kapp(ks, Fs.Kid{F, i}), F) == Some{i} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Equal.cong(Bool, Maybe<&2, Nat>, b => Bool.pick(Maybe<&2, Nat>, b, Some{i}, None{}), String.eq(F, F), True{}, F1.seq(F))
    case Con{Fs.Kid{+m, +j}, +t}:
      KFN.c(String.eq(m, F), j, t, F, i, h, h2 => KFN(t, F, i, h2))

# The world W1 and its clear
# --------------------------

# W1 = mknode(w, cwd, F, NReg{m0, B}): F names the new node i = nlen(nodes w), which holds B
def MKW(w: Fs.World, +F: String, +m0: Fs.Meta, +B: List<&2, U32>, +hd: {CWD(w) == True{} : Bool},
    +hn: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool})
    -> XF8.KB(Fs.nodes(C11.W1(w, F, m0, B)), Fs.cwd(C11.W1(w, F, m0, B)), F, M.nlen(Fs.nodes(w)), B):
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +u, +g, +k, +t}:
      +N : Fs.Node = Fs.NReg{m0, B}
      +xs = M.napp(ns, [N])
      +kd : Fs.Kid = Fs.Kid{F, M.nlen(ns)}
      +ek = C11.KID1(ns, c, F, t, m0, B, hd)
      +hk = Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(M.nset(xs, c, M.n_addkid(M.nget(xs, c), t, kd)), c)), F), M.kfind(M.kapp(M.kids_of(M.nget(ns, c)), kd), F), Some{M.nlen(ns)},
        Equal.cong(List<&2, Fs.Kid>, Maybe<&2, Nat>, z => M.kfind(z, F), M.kids_of(M.nget(M.nset(xs, c, M.n_addkid(M.nget(xs, c), t, kd)), c)), M.kapp(M.kids_of(M.nget(ns, c)), kd), ek),
        KFN(M.kids_of(M.nget(ns, c)), F, M.nlen(ns), hn))
      +h0 = Equal.cong(Fs.Node, Maybe<&2, List<&2, U32>>, z => Tar.node_bytes(z), M.nget(xs, M.nlen(ns)), N, F1.ngapp_len(ns, N))
      +hb = XF8.NSP(xs, c, M.nlen(ns), X => M.n_addkid(X, t, kd), X => {Tar.node_bytes(X) == Some{B} : Maybe<&2, List<&2, U32>>}, h0, X => hX => XF8.BAD(X, t, kd, B, hX))
      (hk, hb)

# one rmkid at cwd of a name /= F keeps F's frame
def RMW(w: Fs.World, +r: String, +F: String, +iF: Nat, +B: List<&2, U32>, kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B), +hn: {String.eq(r, F) == False{} : Bool})
    -> XF8.KB(Fs.nodes(M.rmkid(w, Fs.cwd(w), r)), Fs.cwd(M.rmkid(w, Fs.cwd(w), r)), F, iF, B):
  match w:
    case Fs.World{+ns, +rt, +c, +us, +gs, +u, +g, +k, +t}:
      match kb:
        case (hk, hb):
          XF8.RMK(ns, c, c, r, t, F, iF, B, hk, hb, ULH(Nat.is_eq(c, c), String.eq(r, F), NER(c), hn))

# clear_go of roots fresh from F keeps F's frame
def CLR(roots: List<&2, String>, +w: Fs.World, +F: String, +iF: Nat, +B: List<&2, U32>, kb: XF8.KB(Fs.nodes(w), Fs.cwd(w), F, iF, B), +hs: {M.sfresh(roots, F) == True{} : Bool})
    -> XF8.KB(Fs.nodes(M.clear_go(roots, w)), Fs.cwd(M.clear_go(roots, w)), F, iF, B):
  match roots:
    case Nil{}:
      kb
    case Con{+r, +t}:
      +hr = F1.andl(Bool.not(String.eq(r, F)), M.sfresh(t, F), hs)
      +ht = F1.andr(Bool.not(String.eq(r, F)), M.sfresh(t, F), hs)
      CLR(t, M.rmkid(w, Fs.cwd(w), r), F, iF, B, RMW(w, r, F, iF, B, kb, NOTT(String.eq(r, F), hr)), ht)

# RL66.FX0T's body
def FX0(+w: Fs.World, +roots: List<&2, String>, +f: String, +B: List<&2, U32>, +ok: {Wo.rt_ok(w, roots) == True{} : Bool},
    +fo: {Wo.arch_ok(w, roots, f) == True{} : Bool}, +hd0: {String.eq(f, "-") == False{} : Bool}, +hdk: {M.data_ok(B) == True{} : Bool})
    -> Sigma<&1, &1, Nat, iF => XF8.FX(M.Ps{Wo.clear(C11.W1(w, f, M.new_meta(w, 438), B), roots), [M.FdNone{}]}, f, iF, B)>:
  +iF = M.nlen(Fs.nodes(w))
  +ha = HMA(w, roots, f, hd0, fo)
  +ha1 = F1.andl(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f), ha)
  +hn = F1.andr(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f)), ha1)
  +hs = F1.andr(Bool.and(M.cname_ok(f), Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), f))), M.sfresh(roots, f), ha)
  +W = C11.W1(w, f, M.new_meta(w, 438), B)
  (iF, XF8.KBX(M.clear(W, roots), [M.FdNone{}], f, iF, B, CLR(roots, W, f, iF, B, MKW(w, f, M.new_meta(w, 438), B, HCW(w, roots, ok), hn), hs), {==}))
