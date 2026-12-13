# walks_end (LAWS tar_dies/tar_check, small.bend): every node's walk ends.
# NOT_END: it excludes proof/crd.bend's world (its directory P names
# itself, so the walk below P never ends). WE_AT: it gives fs_ok's vfull
# below any node, so a root found anywhere (".." included) starts a
# complete frame (cr4's mfull: ROOT_MFULL), and every root's walk is full
# (cr7's roots_full: RFW, for tar_dies/tar_check's start).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../small.bend as Sm
import ./crd.bend as D
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./fsm1.bend as F1
import ./fsm11.bend as F11

def NOT_END() -> {Sm.walks_end(D.w()) == False{} : Bool}:
  {==}

def VF_NIL(L: Nat, +ns: List<&2, Fs.Node>) -> {M.vfull(L, [], ns) == True{} : Bool}:
  match L:
    case 0n:
      {==}
    case 1n+g:
      {==}

# below the node at i (NFree past the end: no kids)
def WE_GO(xs: List<&2, Fs.Node>, i: Nat, +ns: List<&2, Fs.Node>, +L: Nat, +h: {Sm.we_go(xs, ns, L) == True{} : Bool})
    -> {M.vfull(L, M.subkids(M.nget(xs, i)), ns) == True{} : Bool}:
  match xs, i:
    case Nil{}, i:
      VF_NIL(L, ns)
    case Con{+x, +t}, 0n:
      F1.andl(M.vfull(L, M.subkids(x), ns), Sm.we_go(t, ns, L), h)
    case Con{+x, +t}, 1n+p:
      WE_GO(t, p, ns, L, F1.andr(M.vfull(L, M.subkids(x), ns), Sm.we_go(t, ns, L), h))

def WE_AT(+w: Fs.World, +i: Nat, +h: {Sm.walks_end(w) == True{} : Bool})
    -> {M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)) == True{} : Bool}:
  WE_GO(Fs.nodes(w), i, Fs.nodes(w), M.nlen(Fs.nodes(w)), h)

# the frame VR_HIT pushes for a root found at i is complete
def ROOT_MFULL(+w: Fs.World, +p: String, +i: Nat, +h: {Sm.walks_end(w) == True{} : Bool})
    -> {C4.mfull([C4.Mf{p, M.subkids(M.nget(Fs.nodes(w), i)), M.nlen(Fs.nodes(w))}], Fs.nodes(w)) == True{} : Bool}:
  F11.ANDT(M.vfull(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)), True{}, WE_AT(w, i, h), {==})

# a root found at i is full below
def RF1(rv: M.Rv, +w: Fs.World, +h: {Sm.walks_end(w) == True{} : Bool}) -> {C7.rfull(rv, Fs.nodes(w)) == True{} : Bool}:
  match rv:
    case M.VHit{d, nm, +i}:
      WE_AT(w, i, h)
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

# walks_end gives cr7's roots_full for any roots
def RFW(roots: List<&2, String>, +w: Fs.World, +h: {Sm.walks_end(w) == True{} : Bool}) -> {C7.roots_full(w, roots) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      F11.ANDT(C7.rfull(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), C7.roots_full(w, t), RF1(M.res(w, Fs.cwd(w), b, False{}), w, h), RFW(t, w, h))
