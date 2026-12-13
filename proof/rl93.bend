# bridge-real, layer 93 (bridge-real 26): a member's path facts from the
# model's entries. ke8 FOK: every entry of the roots' walk has pok(p)
# (str_ok, not empty, no trailing '/', ke0 cok: its components good).
#   HCC(p) : comps(srev(drop_sl(srev p))) == comps p for every p (trailing
#     '/' make only empty components): the entry's path names the member's.
#   HCN(p, pok p) : cname_ok(slast(comps p)): the last component is a
#     good name (cok gives safe_c of it, fsm sp keeps str_ok on every
#     component, so its bytes are below 256 too); HCNM: the same for the
#     member's path from pok of its entry's (trailing '/' dropped) path.
#   AXE(w, roots, rt_ok) : allx(entries(w, roots)) (FOK through the
#     reverse), AXM(ms, .., er) : allx(rdall ms).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./ke0.bend as KE0
import ./ke8.bend as KE8
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./rl16.bend as RL16

# all components' bytes good
def aso(cs: List<&2, String>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, t}:
      Bool.and(M.str_ok(c), aso(t))

def SRS(s: String, +acc: String, +hs: {M.str_ok(s) == True{} : Bool}, +ha: {M.str_ok(acc) == True{} : Bool}) -> {M.str_ok(M.srev(s, acc)) == True{} : Bool}:
  match s:
    case SNil{}:
      ha
    case SCon{Chr{+x}, +t}:
      +b = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      SRS(t, SCon{Chr{x}, acc}, Arr.BP.and.r(b, M.str_ok(t), hs), Arr.BP.and.mk(b, M.str_ok(acc), Arr.BP.and.l(b, M.str_ok(t), hs), ha))

def PUSHS(cur: String, +acc: List<&2, String>, +hc: {M.str_ok(cur) == True{} : Bool}, +ha: {aso(acc) == True{} : Bool}) -> {aso(M.push(cur, acc)) == True{} : Bool}:
  match cur:
    case SNil{}:
      ha
    case SCon{+h, +t}:
      Arr.BP.and.mk(M.str_ok(M.srev(SCon{h, t}, "")), aso(acc), SRS(SCon{h, t}, "", hc, {==}), ha)

def RVS(xs: List<&2, String>, +acc: List<&2, String>, +hx: {aso(xs) == True{} : Bool}, +ha: {aso(acc) == True{} : Bool}) -> {aso(List.reverse.go(&2, String, xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+c, +t}:
      RVS(t, c <> acc, Arr.BP.and.r(M.str_ok(c), aso(t), hx), Arr.BP.and.mk(M.str_ok(c), aso(acc), Arr.BP.and.l(M.str_ok(c), aso(t), hx), ha))

def SP.c(b: Bool, +x: U32, +t: String, +cur: String, +acc: List<&2, String>,
    +hx: {Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)) == True{} : Bool}, +hc: {M.str_ok(cur) == True{} : Bool}, +ha: {aso(acc) == True{} : Bool},
    ih: @+c2: String -> @+a2: List<&2, String> -> @+hc2: {M.str_ok(c2) == True{} : Bool} -> @+ha2: {aso(a2) == True{} : Bool} -> {aso(M.sp(t, c2, a2)) == True{} : Bool})
    -> {aso(M.sp(t, M.sp_cur(b, x, cur), M.sp_acc(b, cur, acc))) == True{} : Bool}:
  match b:
    case True{}:
      ih("", M.push(cur, acc), {==}, PUSHS(cur, acc, hc, ha))
    case False{}:
      ih(SCon{Chr{x}, cur}, acc, Arr.BP.and.mk(Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256)), M.str_ok(cur), hx, hc), ha)

def SP(s: String, +cur: String, +acc: List<&2, String>, +hs: {M.str_ok(s) == True{} : Bool}, +hc: {M.str_ok(cur) == True{} : Bool}, +ha: {aso(acc) == True{} : Bool}) -> {aso(M.sp(s, cur, acc)) == True{} : Bool}:
  match s:
    case SNil{}:
      RVS(M.push(cur, acc), [], PUSHS(cur, acc, hc, ha), {==})
    case SCon{Chr{+x}, +t}:
      +b = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      SP.c(U32.is_eq(x, 47), x, t, cur, acc, Arr.BP.and.l(b, M.str_ok(t), hs), hc, ha,
        +c2 => +a2 => +hc2 => +ha2 => SP(t, c2, a2, Arr.BP.and.r(b, M.str_ok(t), hs), hc2, ha2))

def ND.c(b: Bool, +c: String, +r: List<&2, String>, +hc: {M.str_ok(c) == True{} : Bool}, +hr: {aso(r) == True{} : Bool})
    -> {aso(M.sapp(Bool.pick(List<&2, String>, b, [], [c]), r)) == True{} : Bool}:
  match b:
    case True{}:
      hr
    case False{}:
      Arr.BP.and.mk(M.str_ok(c), aso(r), hc, hr)

def NDS(cs: List<&2, String>, +h: {aso(cs) == True{} : Bool}) -> {aso(M.no_dots(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      ND.c(M.is_dot(c), c, M.no_dots(t), Arr.BP.and.l(M.str_ok(c), aso(t), h), NDS(t, Arr.BP.and.r(M.str_ok(c), aso(t), h)))

def SLS.go(t: List<&2, String>, +c: String, +h: {aso(Con{c, t}) == True{} : Bool}) -> {M.str_ok(M.slast(Con{c, t})) == True{} : Bool}:
  match t:
    case Nil{}:
      Arr.BP.and.l(M.str_ok(c), True{}, h)
    case Con{+a, +b}:
      SLS.go(b, a, Arr.BP.and.r(M.str_ok(c), aso(Con{a, b}), h))

def SLS(cs: List<&2, String>, +h: {aso(cs) == True{} : Bool}) -> {M.str_ok(M.slast(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      SLS.go(t, c, h)

def SAL.go(t: List<&2, String>, +c: String, +h: {M.all_safe(Con{c, t}) == True{} : Bool}) -> {M.safe_c(M.slast(Con{c, t})) == True{} : Bool}:
  match t:
    case Nil{}:
      Arr.BP.and.l(M.safe_c(c), True{}, h)
    case Con{+a, +b}:
      SAL.go(b, a, Arr.BP.and.r(M.safe_c(c), M.all_safe(Con{a, b}), h))

def SAL(cs: List<&2, String>, +h: {M.cs_ok(cs) == True{} : Bool}) -> {M.safe_c(M.slast(cs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({M.safe_c(M.slast([])) == True{} : Bool}, h)
    case Con{+c, +t}:
      SAL.go(t, c, h)

def NOR(a: Bool, +b: Bool, +h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.ft({Bool.not(b) == True{} : Bool}, h)
    case False{}:
      h

def CBY(s: String, +hs: {M.str_ok(s) == True{} : Bool}, +hn: {M.nslnul(s) == True{} : Bool}) -> {M.cbytes(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +b = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      +n = Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47)))
      Arr.BP.and.mk(Bool.and(b, Bool.not(U32.is_eq(x, 47))), M.cbytes(t),
        Arr.BP.and.mk(b, Bool.not(U32.is_eq(x, 47)), Arr.BP.and.l(b, M.str_ok(t), hs), NOR(U32.is_eq(x, 0), U32.is_eq(x, 47), Arr.BP.and.l(n, M.nslnul(t), hn))),
        CBY(t, Arr.BP.and.r(b, M.str_ok(t), hs), Arr.BP.and.r(n, M.nslnul(t), hn)))

def CNO(+s: String, +hf: {M.safe_c(s) == True{} : Bool}, +hs: {M.str_ok(s) == True{} : Bool}) -> {M.cname_ok(s) == True{} : Bool}:
  +ne = Bool.not(String.is_empty(s))
  +nd = Bool.not(Bool.or(M.is_dot(s), M.is_dotdot(s)))
  +a = Arr.BP.and.l(Bool.and(ne, M.nslnul(s)), nd, hf)
  Arr.BP.and.mk(Bool.and(ne, M.cbytes(s)), nd,
    Arr.BP.and.mk(ne, M.cbytes(s), Arr.BP.and.l(ne, M.nslnul(s), a), CBY(s, hs, Arr.BP.and.r(ne, M.nslnul(s), a))),
    Arr.BP.and.r(Bool.and(ne, M.nslnul(s)), nd, hf))

# pok's parts
def PSO(+p: String, +h: {KE8.pok(p) == True{} : Bool}) -> {M.str_ok(p) == True{} : Bool}:
  +a = Bool.and(M.str_ok(p), Bool.not(String.is_empty(p)))
  Arr.BP.and.l(M.str_ok(p), Bool.not(String.is_empty(p)), Arr.BP.and.l(a, KE8.nsl0(Ustar.srev(p, "")), Arr.BP.and.l(KE8.pok0(p), KE0.cok(p), h)))

# Exported: the member's path facts
# --------------------------------
def HCN(+p: String, +h: {KE8.pok(p) == True{} : Bool}) -> {M.cname_ok(M.slast(Tar.comps(p))) == True{} : Bool}:
  +L = M.no_dots(M.comps(p))
  %Equal.sym(List<&2, String>, Tar.comps(p), L, RL16.COMPS_EQ(p)) : {M.cname_ok(M.slast(_)) == True{} : Bool}
  CNO(M.slast(L), SAL(L, Arr.BP.and.r(KE8.pok0(p), KE0.cok(p), h)), SLS(L, NDS(M.comps(p), SP(p, "", [], PSO(p, h), {==}, {==}))))

# trailing '/' do not change the components (comps drops empty ones)
def SRG(t: String, +a: String, +acc: String) -> {Ustar.srev(t, String.append(a, acc)) == String.append(Ustar.srev(t, a), acc) : String}:
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +r}:
      SRG(r, SCon{h, a}, acc)

def SRI(s: String, +a: String) -> {Ustar.srev(Ustar.srev(s, a), "") == Ustar.srev(a, s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+h, +t}:
      SRI(t, SCon{h, a})

def SPA(s: String, +x: U32, +cur: String, +acc: List<&2, String>, +hb: {U32.is_eq(x, 47) == True{} : Bool})
    -> {M.sp(String.append(s, SCon{Chr{x}, ""}), cur, acc) == M.sp(s, cur, acc) : List<&2, String>}:
  match s:
    case SNil{}:
      Equal.cong(Bool, List<&2, String>, b => M.sp("", M.sp_cur(b, x, cur), M.sp_acc(b, cur, acc)), U32.is_eq(x, 47), True{}, hb)
    case SCon{Chr{+y}, +t}:
      SPA(t, x, M.sp_cur(U32.is_eq(y, 47), y, cur), M.sp_acc(U32.is_eq(y, 47), cur, acc), hb)

def TSL.c(b: Bool, +x: U32, +t: String, +hb: {U32.is_eq(x, 47) == b : Bool},
    +ih: {M.sp(Ustar.srev(M.drop_sl(t), ""), "", []) == M.sp(Ustar.srev(t, ""), "", []) : List<&2, String>})
    -> {M.sp(Ustar.srev(Bool.pick(String, b, M.drop_sl(t), SCon{Chr{x}, t}), ""), "", []) == M.sp(Ustar.srev(SCon{Chr{x}, t}, ""), "", []) : List<&2, String>}:
  match b:
    case True{}:
      +B = M.sp(Ustar.srev(t, ""), "", [])
      +C = M.sp(String.append(Ustar.srev(t, ""), SCon{Chr{x}, ""}), "", [])
      Equal.trans(List<&2, String>, M.sp(Ustar.srev(M.drop_sl(t), ""), "", []), B, M.sp(Ustar.srev(t, SCon{Chr{x}, ""}), "", []), ih,
        Equal.trans(List<&2, String>, B, C, M.sp(Ustar.srev(t, SCon{Chr{x}, ""}), "", []), Equal.sym(List<&2, String>, C, B, SPA(Ustar.srev(t, ""), x, "", [], hb)),
          Equal.cong(String, List<&2, String>, s => M.sp(s, "", []), String.append(Ustar.srev(t, ""), SCon{Chr{x}, ""}), Ustar.srev(t, SCon{Chr{x}, ""}), Equal.sym(String, Ustar.srev(t, SCon{Chr{x}, ""}), String.append(Ustar.srev(t, ""), SCon{Chr{x}, ""}), SRG(t, "", SCon{Chr{x}, ""})))))
    case False{}:
      {==}

def TSL(r: String) -> {M.sp(Ustar.srev(M.drop_sl(r), ""), "", []) == M.sp(Ustar.srev(r, ""), "", []) : List<&2, String>}:
  match r:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      TSL.c(U32.is_eq(x, 47), x, t, {==}, TSL(t))

def HCC(+p: String) -> {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), "")) == Tar.comps(p) : List<&2, String>}:
  +Q = Ustar.srev(M.drop_sl(Ustar.srev(p, "")), "")
  +R = Ustar.srev(Ustar.srev(p, ""), "")
  +e = Equal.trans(List<&2, String>, M.sp(Q, "", []), M.sp(R, "", []), M.sp(p, "", []), TSL(Ustar.srev(p, "")), Equal.cong(String, List<&2, String>, s => M.sp(s, "", []), R, p, SRI(p, "")))
  Equal.trans(List<&2, String>, Tar.comps(Q), M.no_dots(M.comps(Q)), Tar.comps(p), RL16.COMPS_EQ(Q),
    Equal.trans(List<&2, String>, M.no_dots(M.comps(Q)), M.no_dots(M.comps(p)), Tar.comps(p), Equal.cong(List<&2, String>, List<&2, String>, c => M.no_dots(c), M.comps(Q), M.comps(p), e),
      Equal.sym(List<&2, String>, Tar.comps(p), M.no_dots(M.comps(p)), RL16.COMPS_EQ(p))))

# the member's last component from its entry's (stripped) path
def HCNM(+p: String, +h: {KE8.pok(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), "")) == True{} : Bool}) -> {M.cname_ok(M.slast(Tar.comps(p))) == True{} : Bool}:
  +Q = Ustar.srev(M.drop_sl(Ustar.srev(p, "")), "")
  %HCC(p) : {M.cname_ok(M.slast(_)) == True{} : Bool}
  HCN(Q, h)

# every entry good
def AXR(xs: List<&2, Fs.Xe>, +acc: List<&2, Fs.Xe>, +hx: {KE8.allx(xs) == True{} : Bool}, +ha: {KE8.allx(acc) == True{} : Bool}) -> {KE8.allx(List.reverse.go(&2, Fs.Xe, xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +t}:
      AXR(t, x <> acc, Arr.BP.and.r(KE8.xq(x), KE8.allx(t), hx), Arr.BP.and.mk(KE8.xq(x), KE8.allx(acc), Arr.BP.and.l(KE8.xq(x), KE8.allx(t), hx), ha))

def AXE(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}) -> {KE8.allx(M.entries(w, roots)) == True{} : Bool}:
  +ns = Fs.nodes(w)
  +nr = M.nget(ns, Fs.root(w))
  +nc = M.nget(ns, Fs.cwd(w))
  +hfi = Arr.BP.and.l(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(nc)), ok)
  +hr = Arr.BP.and.r(Bool.and(M.fs_ok(w), M.ids_ok(w)), M.roots_ok(roots, M.kids_of(nc)), ok)
  +hfs = Arr.BP.and.l(M.fs_ok(w), M.ids_ok(w), hfi)
  +hb = Arr.BP.and.r(Bool.and(M.is_dir(nr), M.is_dir(nc)), Bool.and(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns))), hfs)
  +hno = Arr.BP.and.l(M.nodes_ok(ns, ns, 0n, Fs.root(w)), Bool.and(M.vfull(M.nlen(ns), M.subkids(nr), ns), M.vfull(M.nlen(ns), M.subkids(nc), ns)), hb)
  AXR(M.va_xs(M.vroots(roots, True{}, w, M.Va{[], []})), [], KE8.FOK(w, roots, hno, hr), {==})

def AXM(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}, +ms: List<&2, CE1.Mm>,
    +er: {CE2.rdall(ms) == M.entries(w, roots) : List<&2, Fs.Xe>}) -> {KE8.allx(CE2.rdall(ms)) == True{} : Bool}:
  %Equal.sym(List<&2, Fs.Xe>, CE2.rdall(ms), M.entries(w, roots), er) : {KE8.allx(_) == True{} : Bool}
  AXE(w, roots, ok)
