# tar_entries, roots: rt_ok gives cr7's roots_full (RFR), the start's root
# fullness (C7.KBR's hf) without walks_end. Each root is a cname kid of the
# current directory (roots_ok); fs_ok's vfull of cwd's sorted kids, lifted
# one fuel (fsl2 VFU1) and unsorted (fsm23 VF_KSORT), gives the kid's own
# vfull at nlen (fsm23 VF_K); res of a cname is the kid's lookup (fsm1 RES),
# a hit on i or, for a free node, a miss (rfull True either way).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm23.bend as F23
import ./fsl2.bend as L2
import ./cr7.bend as C7

# the lookup of node i (any kind) as a root: rfull is i's vfull or True
def RFN(n: Fs.Node, +i: Nat, +ns: List<&2, Fs.Node>, +d: Nat, +c: String, +h: {M.vfull(M.nlen(ns), M.subkids(M.nget(ns, i)), ns) == True{} : Bool})
    -> {C7.rfull(F1.rv_lk(M.lk_node(n, i), d, c), ns) == True{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      h
    case Fs.NSym{m, t}:
      h
    case Fs.NFree{}:
      {==}
    case Fs.NReg{m, dt}:
      h
    case Fs.NFifo{m}:
      h
    case Fs.NDev{m, b, x, y}:
      h

# a kid's lookup in ks, ks full at 1 + nlen
def RFS(m: Maybe<&2, Nat>, +ks: List<&2, Fs.Kid>, +c: String, +ns: List<&2, Fs.Node>, +d: Nat, +hf: {M.kfind(ks, c) == m : Maybe<&2, Nat>}, +hv: {M.vfull(1n+M.nlen(ns), ks, ns) == True{} : Bool})
    -> {C7.rfull(F1.rv_lk(M.lk_find(m, ns), d, c), ns) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+i}:
      RFN(M.nget(ns, i), i, ns, d, c, F23.VF_K(M.nlen(ns), ks, c, i, ns, hv, hf))

# one root: a cname
def RFB(+w: Fs.World, +b: String, +hc: {M.cname_ok(b) == True{} : Bool}, +hv: {M.vfull(1n+M.nlen(Fs.nodes(w)), M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)) == True{} : Bool})
    -> {C7.rfull(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)) == True{} : Bool}:
  %Equal.sym(M.Rv, M.res(w, Fs.cwd(w), b, False{}), F1.rv_lk(M.lk_find(M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b), Fs.nodes(w)), Fs.cwd(w), b), F1.RES(w, Fs.cwd(w), b, hc)) : {C7.rfull(_, Fs.nodes(w)) == True{} : Bool}
  RFS(M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b), M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), b, Fs.nodes(w), Fs.cwd(w), {==}, hv)

# the roots, by roots_ok
def RFG(roots: List<&2, String>, +w: Fs.World, +hv: {M.vfull(1n+M.nlen(Fs.nodes(w)), M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), Fs.nodes(w)) == True{} : Bool}, +hr: {M.roots_ok(roots, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool})
    -> {C7.roots_full(w, roots) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +ks = M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))
      +h1 = F1.andl(Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b))), Bool.and(M.sfresh(t, b), M.roots_ok(t, ks)), hr)
      +hc = F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), h1)
      +ht = F1.andr(M.sfresh(t, b), M.roots_ok(t, ks), F1.andr(Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b))), Bool.and(M.sfresh(t, b), M.roots_ok(t, ks)), hr))
      F11.ANDT(C7.rfull(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), C7.roots_full(w, t), RFB(w, b, hc, hv), RFG(t, w, hv, ht))

# rt_ok's roots are full
def RFR(+w: Fs.World, +roots: List<&2, String>, +ok: {Wo.rt_ok(w, roots) == True{} : Bool}) -> {C7.roots_full(w, roots) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +nr = M.nget(ns, Fs.root(w))
  +nc = M.nget(ns, Fs.cwd(w))
  +hfi = F1.andl(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(nc)), ok)
  +hr = F1.andr(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(nc)), ok)
  +hf = F1.andl(M.fs_ok(w), M.ids_ok(w), hfi)
  +h3 = F1.andr(Bool.and(M.is_dir(nr), M.is_dir(nc)), Bool.and(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns))), hf)
  +h4 = F1.andr(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns)), h3)
  +hvc = F1.andr(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns), h4)
  +hv1 = L2.VFU1(M.nlen(ns), M.subkids(nc), ns, hvc)
  +hv = Equal.trans(Bool, M.vfull(1n+M.nlen(ns), M.kids_of(nc), ns), M.vfull(1n+M.nlen(ns), M.ksort(M.kids_of(nc)), ns), True{}, Equal.sym(Bool, M.vfull(1n+M.nlen(ns), M.ksort(M.kids_of(nc)), ns), M.vfull(1n+M.nlen(ns), M.kids_of(nc), ns), F23.VF_KSORT(M.nlen(ns), M.kids_of(nc), ns)), hv1)
  RFG(roots, w, hv, hr)
