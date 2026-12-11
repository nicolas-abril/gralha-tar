# Create scan, model side: the walk M.entries does (vroots / vw, cd =
# True) as an explicit frame list, the shape tar c's scan has (Tar.Sc's
# frames: innermost first). A frame Mf{pre, ks, f} is a directory being
# walked: its members' prefix (its path and '/'), the kids still to walk
# (sorted), the fuel vw has there. vks(fs, w, acc) is the walk the frames
# still owe; the whole walk left is vroots(roots left, w, vks(fs, w, acc)).
# Each machine move is one of: a kid taken (VK_KID: its entry, then its
# own frame on top), a frame done (VK_END), a root taken (VR_HIT /
# VR_MISS). mfull: each frame's walk ends within its fuel (fs_ok's vfull),
# so a frame with kids left never has fuel 0 (MF_ZERO) and taking a kid
# keeps it (MF_KID).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ../../bend2-libs/proof-kit/array.bend as Arr

type Mf is Data:
  Mf{pre: String, ks: List<&2, Fs.Kid>, f: Nat}

def vks(fs: List<&2, Mf>, +w: Fs.World, acc: M.Va) -> M.Va:
  match fs:
    case Nil{}:
      acc
    case Con{Mf{+pre, ks, +f}, t}:
      vks(t, w, M.vw(f, ks, True{}, w, pre, acc))

def mfull(fs: List<&2, Mf>, +ns: List<&2, Fs.Node>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Mf{pre, ks, +f}, t}:
      Bool.and(M.vfull(f, ks, ns), mfull(t, ns))

# a frame with no kids left is done
def VK_END(+pre: String, f: Nat, +t: List<&2, Mf>, +w: Fs.World, +acc: M.Va)
    -> {vks(Mf{pre, [], f} <> t, w, acc) == vks(t, w, acc) : M.Va}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      {==}

# a kid taken: its entry, then its walk as a frame of its own on top
def VK_KID(+pre: String, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +g: Nat, +t: List<&2, Mf>, +w: Fs.World, +acc: M.Va)
    -> {vks(Mf{pre, Fs.Kid{n, i} <> r, 1n+g} <> t, w, acc)
        == vks(Mf{String.append(String.append(pre, n), "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> (Mf{pre, r, 1n+g} <> t), w,
               M.vemit(True{}, M.nget(Fs.nodes(w), i), i, String.append(pre, n), w, acc)) : M.Va}:
  {==}

# a complete frame with kids left has fuel
def MF_ZERO(+pre: String, +k: Fs.Kid, +r: List<&2, Fs.Kid>, +t: List<&2, Mf>, +ns: List<&2, Fs.Node>, +h: {mfull(Mf{pre, k <> r, 0n} <> t, ns) == True{} : Bool})
    -> Empty:
  Arr.C1.Bool.clash.ft(Empty, F1.andl(M.vfull(0n, k <> r, ns), mfull(t, ns), h))

def and3(+a: Bool, +b: Bool, +c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {Bool.and(a, Bool.and(b, c)) == True{} : Bool}:
  +hab = F1.andl(Bool.and(a, b), c, h)
  +hc = F1.andr(Bool.and(a, b), c, h)
  +ha = F1.andl(a, b, hab)
  +hb = F1.andr(a, b, hab)
  F11.ANDT(a, Bool.and(b, c), ha, F11.ANDT(b, c, hb, hc))

# taking a kid keeps the frames complete
def MF_KID(+pre: String, +n: String, +i: Nat, +r: List<&2, Fs.Kid>, +g: Nat, +t: List<&2, Mf>, +ns: List<&2, Fs.Node>,
    +h: {mfull(Mf{pre, Fs.Kid{n, i} <> r, 1n+g} <> t, ns) == True{} : Bool}, +p2: String)
    -> {mfull(Mf{p2, M.subkids(M.nget(ns, i)), g} <> (Mf{pre, r, 1n+g} <> t), ns) == True{} : Bool}:
  and3(M.vfull(g, M.subkids(M.nget(ns, i)), ns), M.vfull(1n+g, r, ns), mfull(t, ns), h)

# a frame done keeps the rest complete
def MF_TAIL(+m: Mf, +t: List<&2, Mf>, +ns: List<&2, Fs.Node>, +h: {mfull(m <> t, ns) == True{} : Bool}) -> {mfull(t, ns) == True{} : Bool}:
  match m:
    case Mf{pre, ks, f}:
      F1.andr(M.vfull(f, ks, ns), mfull(t, ns), h)

# a root found: its entry, then its walk as the only frame
def VR_HIT(+b: String, +rt: List<&2, String>, +w: Fs.World, +acc: M.Va, +d: Nat, +nm: String, +i: Nat,
    +e: {M.res(w, Fs.cwd(w), b, False{}) == M.VHit{d, nm, i} : M.Rv})
    -> {M.vroots(b <> rt, True{}, w, acc)
        == M.vroots(rt, True{}, w, vks([Mf{String.append(M.root_path(b), "/"), M.subkids(M.nget(Fs.nodes(w), i)), M.nlen(Fs.nodes(w))}], w,
                    M.vemit(True{}, M.nget(Fs.nodes(w), i), i, M.root_path(b), w, acc))) : M.Va}:
  %Equal.sym(M.Rv, M.res(w, Fs.cwd(w), b, False{}), M.VHit{d, nm, i}, e) : {M.vroots(rt, True{}, w, M.vroot(_, True{}, w, M.root_path(b), acc)) == M.vroots(rt, True{}, w, vks([Mf{String.append(M.root_path(b), "/"), M.subkids(M.nget(Fs.nodes(w), i)), M.nlen(Fs.nodes(w))}], w, M.vemit(True{}, M.nget(Fs.nodes(w), i), i, M.root_path(b), w, acc))) : M.Va}
  {==}

# Kids found by name
# ------------------
# kin(xs, ks): each kid of xs is what its name finds in ks (the frame's
# kids left vs its directory's kids: tar c stats a frame's names in the
# directory). Every sorted kid list of a directory with distinct names is
# in it (KIN_SORT + KIN_SELF), and stays so as kids are taken (KIN_TAIL).

def kis(m: Maybe<&2, Nat>, +i: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{j}:
      Nat.is_eq(j, i)

def kin1(k: Fs.Kid, +ks: List<&2, Fs.Kid>) -> Bool:
  match k:
    case Fs.Kid{+n, +i}:
      kis(M.kfind(ks, n), i)

def kin(xs: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+k, t}:
      Bool.and(kin1(k, ks), kin(t, ks))

def KIS(m: Maybe<&2, Nat>, +i: Nat, +h: {kis(m, i) == True{} : Bool}) -> {m == Some{i} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({None{} == Some{i} : Maybe<&2, Nat>}, h)
    case Some{j}:
      Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, j, i, F11.NEQ_S(j, i, h))

# the head of a found list: its name finds it
def KIN_HEAD(+n: String, +i: Nat, +t: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>, +h: {kin(Fs.Kid{n, i} <> t, ks) == True{} : Bool})
    -> {M.kfind(ks, n) == Some{i} : Maybe<&2, Nat>}:
  KIS(M.kfind(ks, n), i, F1.andl(kis(M.kfind(ks, n), i), kin(t, ks), h))

def KIN_TAIL(+k: Fs.Kid, +t: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>, +h: {kin(k <> t, ks) == True{} : Bool}) -> {kin(t, ks) == True{} : Bool}:
  F1.andr(kin1(k, ks), kin(t, ks), h)

def AND_SWAP(a: Bool, b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(b, Bool.and(a, c)) : Bool}:
  match a, b:
    case True{}, True{}:
      {==}
    case True{}, False{}:
      {==}
    case False{}, True{}:
      {==}
    case False{}, False{}:
      {==}

def KINS.c(s: Bool, +k: Fs.Kid, +h: Fs.Kid, +t: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>,
    ih: {kin(M.kins(k, t), ks) == Bool.and(kin1(k, ks), kin(t, ks)) : Bool})
    -> {kin(Bool.pick(List<&2, Fs.Kid>, s, k <> (h <> t), h <> M.kins(k, t)), ks) == Bool.and(kin1(k, ks), Bool.and(kin1(h, ks), kin(t, ks))) : Bool}:
  match s:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, kin(M.kins(k, t), ks), Bool.and(kin1(k, ks), kin(t, ks)), ih) : {Bool.and(kin1(h, ks), _) == Bool.and(kin1(k, ks), Bool.and(kin1(h, ks), kin(t, ks))) : Bool}
      AND_SWAP(kin1(h, ks), kin1(k, ks), kin(t, ks))

def KIN_INS(+k: Fs.Kid, xs: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>) -> {kin(M.kins(k, xs), ks) == Bool.and(kin1(k, ks), kin(xs, ks)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      KINS.c(M.sle(M.kname(k), M.kname(h)), k, h, t, ks, KIN_INS(k, t, ks))

# sorting keeps the kids found
def KIN_SORT(xs: List<&2, Fs.Kid>, +ks: List<&2, Fs.Kid>) -> {kin(M.ksort(xs), ks) == kin(xs, ks) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %Equal.sym(Bool, kin(M.kins(h, M.ksort(t)), ks), Bool.and(kin1(h, ks), kin(M.ksort(t), ks)), KIN_INS(h, M.ksort(t), ks)) : {_ == Bool.and(kin1(h, ks), kin(t, ks)) : Bool}
      %Equal.sym(Bool, kin(M.ksort(t), ks), kin(t, ks), KIN_SORT(t, ks)) : {Bool.and(kin1(h, ks), _) == Bool.and(kin1(h, ks), kin(t, ks)) : Bool}
      {==}

# a name other than n finds past a kid named n
def KF_SKIP.c(c: Bool, +n: String, +i: Nat, +ks: List<&2, Fs.Kid>, +m: String, +e: {String.eq(n, m) == c : Bool}, +hf: {String.eq(m, n) == False{} : Bool})
    -> {Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(ks, m)) == M.kfind(ks, m) : Maybe<&2, Nat>}:
  match c:
    case False{}:
      {==}
    case True{}:
      +nm = F1.seqs(n, m, e)
      +e1 = Equal.cong(String, Bool, z => String.eq(z, n), n, m, nm)
      +e2 = Equal.trans(Bool, String.eq(n, n), String.eq(m, n), False{}, e1, hf)
      Arr.C1.Bool.clash.tf({Some{i} == M.kfind(ks, m) : Maybe<&2, Nat>}, Equal.trans(Bool, True{}, String.eq(n, n), False{}, Equal.sym(Bool, String.eq(n, n), True{}, F1.seq(n)), e2))

def KIN_CONS(t: List<&2, Fs.Kid>, +n: String, +i: Nat, +ks: List<&2, Fs.Kid>, +hf: {M.kfresh(t, n) == True{} : Bool}, +h: {kin(t, ks) == True{} : Bool})
    -> {kin(t, Fs.Kid{n, i} <> ks) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+m, +j}, +r}:
      +hm = F1.nott(String.eq(m, n), F1.andl(Bool.not(String.eq(m, n)), M.kfresh(r, n), hf))
      +h1 = F1.andl(kis(M.kfind(ks, m), j), kin(r, ks), h)
      +h2 = F1.andr(kis(M.kfind(ks, m), j), kin(r, ks), h)
      %Equal.sym(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(n, m), Some{i}, M.kfind(ks, m)), M.kfind(ks, m), KF_SKIP.c(String.eq(n, m), n, i, ks, m, {==}, hm)) : {Bool.and(kis(_, j), kin(r, Fs.Kid{n, i} <> ks)) == True{} : Bool}
      F11.ANDT(kis(M.kfind(ks, m), j), kin(r, Fs.Kid{n, i} <> ks), h1, KIN_CONS(r, n, i, ks, F1.andr(Bool.not(String.eq(m, n)), M.kfresh(r, n), hf), h2))

# a directory's kids (distinct names) are all found in it
def KIN_SELF(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +h: {M.kids_ok(ks, ns) == True{} : Bool}) -> {kin(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{Fs.Kid{+n, +i}, +t}:
      +hr = F1.andr(Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i)))), Bool.and(M.kfresh(t, n), M.kids_ok(t, ns)), h)
      +hf = F1.andl(M.kfresh(t, n), M.kids_ok(t, ns), hr)
      +ht = F1.andr(M.kfresh(t, n), M.kids_ok(t, ns), hr)
      %Equal.sym(Bool, String.eq(n, n), True{}, F1.seq(n)) : {Bool.and(kis(Bool.pick(Maybe<&2, Nat>, _, Some{i}, M.kfind(t, n)), i), kin(t, Fs.Kid{n, i} <> t)) == True{} : Bool}
      F11.ANDT(Nat.is_eq(i, i), kin(t, Fs.Kid{n, i} <> t), F11.NEQ_R(i), KIN_CONS(t, n, i, t, hf, KIN_SELF(t, ns, ht)))
