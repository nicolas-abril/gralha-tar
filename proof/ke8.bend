# tar_entries, create half, KEmit part 8 (bridge-emit 3): the model's
# entries have good paths (for ke0's KB at every member). Under fs_ok's
# nodes_ok and rt_ok's roots_ok, every entry Xe{Ent{p, k}, ..} of the
# roots' walk F has pok(p) -- str_ok, not empty, not ending in '/' -- and
# a hard link ELink{q} has str_ok(q): FOK. Route: the walk is a fold over
# its events (fsl1 VROOTS_EV); every event's path is good (EVS: pre ++ a
# good kid name, kids_ok kept by ksort, fsm28; EVR: a root is a good
# single name, fsm7 RP); vemit keeps vq (entries and the link memory's
# paths good: VEM, VSEEN); efold keeps it (EFI). XKB: the member's entry
# x = xe(w, p, k, m) on F (F == pre ++ x :: xs) gives pok(p) and kq.
# pok also holds ke0's cok(p) (its components are good names): the walk
# carries, per prefix pre, fsm16's VPD(pre, cs) with fsm7 all_cn(cs)
# (a kid's path pre ++ n splits as cs ++ [n]: fsm7 COMPS_P / CLEAN_P;
# a directory's children get VPDS), COKC turning clean's Some into cok.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./fsm1.bend as F1
import ./fsm7.bend as F7
import ./fsm28.bend as F28
import ./fsl1.bend as L1
import ./fsm16.bend as F16
import ./rl16.bend as RL16
import ./rl22.bend as RL22
import ./ke0.bend as KE0

# Predicates
# ----------

# a reversed path's first byte is not '/'
def nsl0(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+x}, t}:
      Bool.not(U32.is_eq(x, 47))

# a good path: bytes 1..255, not empty, not ending in '/', its components
# good (ke0 cok)
def pok0(+p: String) -> Bool:
  Bool.and(Bool.and(M.str_ok(p), Bool.not(String.is_empty(p))), nsl0(Ustar.srev(p, "")))

def pok(+p: String) -> Bool:
  Bool.and(pok0(p), KE0.cok(p))

# a hard link's first path is good
def kq(k: Fs.EKind) -> Bool:
  match k:
    case Fs.ELink{+q}:
      M.str_ok(q)
    case _:
      True{}

def xq(x: Fs.Xe) -> Bool:
  match x:
    case Fs.Xe{e, u, g}:
      match e:
        case Fs.Ent{+p, k}:
          Bool.and(pok(p), kq(k))

def allx(xs: List<&2, Fs.Xe>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(xq(x), allx(t))

def hq(hl: List<&2, M.Hl>) -> Bool:
  match hl:
    case Nil{}:
      True{}
    case Con{M.Hl{j, +p, l}, t}:
      Bool.and(M.str_ok(p), hq(t))

def vq(v: M.Va) -> Bool:
  match v:
    case M.Va{xs, hl}:
      Bool.and(allx(xs), hq(hl))

def eq8(es: List<&2, L1.Ev>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{L1.Ev{i, +p}, t}:
      Bool.and(pok(p), eq8(t))

# Strings
# -------

def NSD(s: String, +h: {nsl0(s) == True{} : Bool}) -> {M.drop_sl(s) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +e = F1.nott(U32.is_eq(x, 47), h)
      %Equal.sym(Bool, U32.is_eq(x, 47), False{}, e) : {Bool.pick(String, _, M.drop_sl(t), SCon{Chr{x}, t}) == SCon{Chr{x}, t} : String}
      {==}

def NSR2(t: String, +x: U32, +A: String, +hx: {Bool.not(U32.is_eq(x, 47)) == True{} : Bool}, +ht: {M.cbytes(t) == True{} : Bool}) -> {nsl0(Ustar.srev(t, SCon{Chr{x}, A})) == True{} : Bool}:
  match t:
    case SNil{}:
      hx
    case SCon{Chr{+y}, +t2}:
      +a2 = Bool.and(U32.is_lt(0, y), U32.is_lt(y, 256))
      +a3 = Bool.and(a2, Bool.not(U32.is_eq(y, 47)))
      +h3 = F1.andl(a3, M.cbytes(t2), ht)
      NSR2(t2, y, SCon{Chr{x}, A}, F1.andr(a2, Bool.not(U32.is_eq(y, 47)), h3), F1.andr(a3, M.cbytes(t2), ht))

def NSR(name: String, +A: String, +hcb: {M.cbytes(name) == True{} : Bool}, +hne: {String.is_empty(name) == False{} : Bool}) -> {nsl0(Ustar.srev(name, A)) == True{} : Bool}:
  match name:
    case SNil{}:
      Nt.clash.ft({nsl0(Ustar.srev(SNil{}, A)) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hne))
    case SCon{Chr{+x}, +t}:
      +a2 = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      +a3 = Bool.and(a2, Bool.not(U32.is_eq(x, 47)))
      +h3 = F1.andl(a3, M.cbytes(t), hcb)
      NSR2(t, x, A, F1.andr(a2, Bool.not(U32.is_eq(x, 47)), h3), F1.andr(a3, M.cbytes(t), hcb))

def CBS(s: String, +h: {M.cbytes(s) == True{} : Bool}) -> {M.str_ok(s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +a2 = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      +a3 = Bool.and(a2, Bool.not(U32.is_eq(x, 47)))
      +h3 = F1.andl(a3, M.cbytes(t), h)
      L1.AND_TT(a2, M.str_ok(t), F1.andl(a2, Bool.not(U32.is_eq(x, 47)), h3), CBS(t, F1.andr(a3, M.cbytes(t), h)))

def STRA(a: String, +b: String, +h: {M.str_ok(a) == True{} : Bool}, +hb: {M.str_ok(b) == True{} : Bool}) -> {M.str_ok(String.append(a, b)) == True{} : Bool}:
  match a:
    case SNil{}:
      hb
    case SCon{Chr{+x}, +t}:
      +a2 = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      L1.AND_TT(a2, M.str_ok(String.append(t, b)), F1.andl(a2, M.str_ok(t), h), STRA(t, b, F1.andr(a2, M.str_ok(t), h), hb))

def SAPP(a: String, +s: String, +acc: String) -> {Ustar.srev(String.append(a, s), acc) == Ustar.srev(s, Ustar.srev(a, acc)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      SAPP(t, s, SCon{h, acc})

def NEA(a: String, +b: String, +hb: {String.is_empty(b) == False{} : Bool}) -> {String.is_empty(String.append(a, b)) == False{} : Bool}:
  match a:
    case SNil{}:
      hb
    case SCon{h, t}:
      {==}

def NOTF(+b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# pre ++ a good name is a good path
# cok from clean's Some
def COKC(+p: String, +cs: List<&2, String>, +h: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {KE0.cok(p) == True{} : Bool}:
  +L = M.no_dots(M.comps(p))
  +e = RL16.CLEAN_GO(M.cs_ok(L), L, cs, h)
  Equal.trans(Bool, M.cs_ok(L), M.cs_ok(cs), True{}, Equal.cong(List<&2, String>, Bool, z => M.cs_ok(z), L, cs, e), RL22.CLEAN_OK(p, cs, h))

def POKN(+pre: String, +name: String, +hpre: {M.str_ok(pre) == True{} : Bool}, +cs: List<&2, String>,
    +hv: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +hcn: {M.cname_ok(name) == True{} : Bool}) -> {pok(String.append(pre, name)) == True{} : Bool}:
  +p = String.append(pre, name)
  +hcb = F1.cn_cb(name, hcn)
  +hne = F1.cn_ne(name, hcn)
  +hs = STRA(pre, name, hpre, CBS(name, hcb))
  +hn = NOTF(String.is_empty(p), NEA(pre, name, hne))
  +hr = Equal.trans(Bool, nsl0(Ustar.srev(p, "")), nsl0(Ustar.srev(name, Ustar.srev(pre, ""))), True{},
    Equal.cong(String, Bool, z => nsl0(z), Ustar.srev(p, ""), Ustar.srev(name, Ustar.srev(pre, "")), SAPP(pre, name, "")), NSR(name, Ustar.srev(pre, ""), hcb, hne))
  +ec = F7.COMPS_P(pre, cs, name, hcn, F16.VPD_VP(pre, cs, hv))
  +hc = COKC(p, M.sapp(cs, [name]), F7.CLEAN_P(p, cs, name, ec, hac, hcn))
  L1.AND_TT(pok0(p), KE0.cok(p), L1.AND_TT(Bool.and(M.str_ok(p), Bool.not(String.is_empty(p))), nsl0(Ustar.srev(p, "")), L1.AND_TT(M.str_ok(p), Bool.not(String.is_empty(p)), hs, hn), hr), hc)

def POK0(+p: String, +h: {pok(p) == True{} : Bool}) -> {pok0(p) == True{} : Bool}:
  F1.andl(pok0(p), KE0.cok(p), h)

def POKC(+p: String, +h: {pok(p) == True{} : Bool}) -> {KE0.cok(p) == True{} : Bool}:
  F1.andr(pok0(p), KE0.cok(p), h)

def POKS(+p: String, +h: {pok(p) == True{} : Bool}) -> {M.str_ok(p) == True{} : Bool}:
  F1.andl(M.str_ok(p), Bool.not(String.is_empty(p)), F1.andl(Bool.and(M.str_ok(p), Bool.not(String.is_empty(p))), nsl0(Ustar.srev(p, "")), POK0(p, h)))

def POKE(+p: String, +h: {pok(p) == True{} : Bool}) -> {String.is_empty(p) == False{} : Bool}:
  F1.nott(String.is_empty(p), F1.andr(M.str_ok(p), Bool.not(String.is_empty(p)), F1.andl(Bool.and(M.str_ok(p), Bool.not(String.is_empty(p))), nsl0(Ustar.srev(p, "")), POK0(p, h))))

def POKD(+p: String, +h: {pok(p) == True{} : Bool}) -> {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String}:
  NSD(Ustar.srev(p, ""), F1.andr(Bool.and(M.str_ok(p), Bool.not(String.is_empty(p))), nsl0(Ustar.srev(p, "")), POK0(p, h)))

# Events
# ------

def EQA(xs: List<&2, L1.Ev>, +ys: List<&2, L1.Ev>, +hx: {eq8(xs) == True{} : Bool}, +hy: {eq8(ys) == True{} : Bool}) -> {eq8(List.append(&2, L1.Ev, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{L1.Ev{+i, +p}, +t}:
      L1.AND_TT(pok(p), eq8(List.append(&2, L1.Ev, t, ys)), F1.andl(pok(p), eq8(t), hx), EQA(t, ys, F1.andr(pok(p), eq8(t), hx), hy))

def NOK(xs: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +k: Nat, +rt: Nat, i: Nat, +h: {M.nodes_ok(xs, ns, k, rt) == True{} : Bool}) -> {M.node_ok(M.nget(xs, i), ns) == True{} : Bool}:
  match xs, i:
    case Nil{}, i:
      {==}
    case Con{+x, +t}, 0n:
      +o = Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      F1.andl(M.node_ok(x, ns), o, F1.andl(Bool.and(M.node_ok(x, ns), o), M.nodes_ok(t, ns, 1n+k, rt), h))
    case Con{+x, +t}, 1n+p:
      +o = Bool.or(Bool.not(M.is_dir(x)), Nat.is_lt(M.nlink(ns, k), Bool.pick(Nat, Nat.is_eq(k, rt), 1n, 2n)))
      NOK(t, ns, 1n+k, rt, p, F1.andr(Bool.and(M.node_ok(x, ns), o), M.nodes_ok(t, ns, 1n+k, rt), h))

def NOK_KIDS(n: Fs.Node, +ns: List<&2, Fs.Node>, +h: {M.node_ok(n, ns) == True{} : Bool}) -> {M.kids_ok(M.kids_of(n), ns) == True{} : Bool}:
  match n:
    case Fs.NDir{+m, +ks}:
      F1.andr(M.meta_ok(m), M.kids_ok(ks, ns), h)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      {==}

# any node's sorted kids are good kids
def SKOK(+w: Fs.World, +i: Nat, +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}) -> {M.kids_ok(M.subkids(M.nget(Fs.nodes(w), i)), Fs.nodes(w)) == True{} : Bool}:
  F28.KOK_KSORT(M.kids_of(M.nget(Fs.nodes(w), i)), Fs.nodes(w), NOK_KIDS(M.nget(Fs.nodes(w), i), Fs.nodes(w), NOK(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w), i, hno)))

def EVS(+fuel: Nat, kids: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +hpre: {M.str_ok(pre) == True{} : Bool},
    +cs: List<&2, String>, +hv: {F16.spst(pre, "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool}, +hk: {M.kids_ok(kids, Fs.nodes(w)) == True{} : Bool},
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}) -> {eq8(L1.evs(fuel, kids, w, pre)) == True{} : Bool}:
  match fuel, kids:
    case f, Nil{}:
      {==}
    case 0n, Con{k, r}:
      {==}
    case 1n+f, Con{Fs.Kid{+name, +i}, +rest}:
      +ns = Fs.nodes(w)
      +a1 = Bool.and(M.cname_ok(name), Bool.not(M.is_free(M.nget(ns, i))))
      +b1 = Bool.and(M.kfresh(rest, name), M.kids_ok(rest, ns))
      +hcn = F1.andl(M.cname_ok(name), Bool.not(M.is_free(M.nget(ns, i))), F1.andl(a1, b1, hk))
      +hr = F1.andr(M.kfresh(rest, name), M.kids_ok(rest, ns), F1.andr(a1, b1, hk))
      +p = String.append(pre, name)
      +hp = POKN(pre, name, hpre, cs, hv, hac, hcn)
      +cs2 = M.sapp(cs, [name])
      +hsl = STRA(p, "/", POKS(p, hp), {==})
      L1.AND_TT(pok(p), eq8(List.append(&2, L1.Ev, L1.evs(f, M.subkids(M.nget(ns, i)), w, String.append(p, "/")), L1.evs(1n+f, rest, w, pre))), hp,
        EQA(L1.evs(f, M.subkids(M.nget(ns, i)), w, String.append(p, "/")), L1.evs(1n+f, rest, w, pre),
          EVS(f, M.subkids(M.nget(ns, i)), w, String.append(p, "/"), hsl, cs2, F16.VPDS(pre, cs, name, hcn, hv), F7.ALLC_SNOC(cs, name, hac, hcn), SKOK(w, i, hno), hno),
          EVS(1n+f, rest, w, pre, hpre, cs, hv, hac, hr, hno)))

def EVRT(rv: M.Rv, +w: Fs.World, +p: String, +hp: {pok(p) == True{} : Bool},
    +cs: List<&2, String>, +hv: {F16.spst(String.append(p, "/"), "", []) == F16.Sps{"", List.reverse(&2, String, cs)} : F16.Sps}, +hac: {F7.all_cn(cs) == True{} : Bool},
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}) -> {eq8(L1.evroot(rv, w, p)) == True{} : Bool}:
  match rv:
    case M.VHit{d, nm, +i}:
      L1.AND_TT(pok(p), eq8(L1.evs(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(p, "/"))), hp,
        EVS(M.nlen(Fs.nodes(w)), M.subkids(M.nget(Fs.nodes(w), i)), w, String.append(p, "/"), STRA(p, "/", POKS(p, hp), {==}), cs, hv, hac, SKOK(w, i, hno), hno))
    case M.VMiss{d, nm}:
      {==}
    case M.VErr{e}:
      {==}

def EVR(roots: List<&2, String>, +w: Fs.World, +ks: List<&2, Fs.Kid>, +hr: {M.roots_ok(roots, ks) == True{} : Bool},
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}) -> {eq8(L1.evr(roots, w)) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +a1 = Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)))
      +b1 = Bool.and(M.sfresh(t, b), M.roots_ok(t, ks))
      +hcn = F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), F1.andl(a1, b1, hr))
      +ht = F1.andr(M.sfresh(t, b), M.roots_ok(t, ks), F1.andr(a1, b1, hr))
      +erp = F7.RP(b, hcn)
      +hpr = Equal.trans(Bool, pok(M.root_path(b)), pok(b), True{}, Equal.cong(String, Bool, z => pok(z), M.root_path(b), b, erp), POKN("", b, {==}, [], {==}, {==}, hcn))
      +hvr = Equal.trans(F16.Sps, F16.spst(String.append(M.root_path(b), "/"), "", []), F16.spst(String.append(b, "/"), "", []), F16.Sps{"", List.reverse(&2, String, [b])},
        Equal.cong(String, F16.Sps, z => F16.spst(String.append(z, "/"), "", []), M.root_path(b), b, erp), F16.VPDS("", [], b, hcn, {==}))
      EQA(L1.evroot(M.res(w, Fs.cwd(w), b, False{}), w, M.root_path(b)), L1.evr(t, w), EVRT(M.res(w, Fs.cwd(w), b, False{}), w, M.root_path(b), hpr, [b], hvr, L1.AND_TT(M.cname_ok(b), True{}, hcn, {==}), hno), EVR(t, w, ks, ht, hno))

# The walk's accumulator
# ----------------------

def HQP(c: Bool, +i: Nat, +p: String, +l: Nat, +hl: List<&2, M.Hl>, +hs: {M.str_ok(p) == True{} : Bool}, +hh: {hq(hl) == True{} : Bool})
    -> {hq(Bool.pick(List<&2, M.Hl>, c, M.Hl{i, p, l} <> hl, hl)) == True{} : Bool}:
  match c:
    case True{}:
      L1.AND_TT(M.str_ok(p), hq(hl), hs, hh)
    case False{}:
      hh

def HDQ.b(b: Bool, +b2: Bool, +j: Nat, +p: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat, +hs: {M.str_ok(p) == True{} : Bool}, +ht: {hq(t) == True{} : Bool}, +hd: {hq(M.hdec(t, i)) == True{} : Bool})
    -> {hq(Bool.pick(List<&2, M.Hl>, b, Bool.pick(List<&2, M.Hl>, b2, t, M.Hl{j, p, Nat.sub(l, 1n)} <> t), M.Hl{j, p, l} <> M.hdec(t, i))) == True{} : Bool}:
  match b, b2:
    case True{}, True{}:
      ht
    case True{}, False{}:
      L1.AND_TT(M.str_ok(p), hq(t), hs, ht)
    case False{}, c:
      L1.AND_TT(M.str_ok(p), hq(M.hdec(t, i)), hs, hd)

def HDQ(hl: List<&2, M.Hl>, +i: Nat, +h: {hq(hl) == True{} : Bool}) -> {hq(M.hdec(hl, i)) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +p, +l}, +t}:
      +hs = F1.andl(M.str_ok(p), hq(t), h)
      +ht = F1.andr(M.str_ok(p), hq(t), h)
      HDQ.b(Nat.is_eq(j, i), Nat.is_eq(l, 1n), j, p, l, t, i, hs, ht, HDQ(t, i, ht))

def HPQ(c: Bool, +cd: Bool, +hl: List<&2, M.Hl>, +i: Nat, +hh: {hq(hl) == True{} : Bool})
    -> {hq(Bool.pick(List<&2, M.Hl>, cd, M.hdec(hl, i), hl)) == True{} : Bool}:
  match cd:
    case True{}:
      HDQ(hl, i, hh)
    case False{}:
      hh

def mget(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      ""
    case Some{s}:
      s

def fq(m: Maybe<&2, String>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{q}:
      M.str_ok(q)

def HF.b(b: Bool, +p: String, +t: List<&2, M.Hl>, +i: Nat, +hs: {M.str_ok(p) == True{} : Bool}, +ih: {fq(M.hfind(t, i)) == True{} : Bool})
    -> {fq(Bool.pick(Maybe<&2, String>, b, Some{p}, M.hfind(t, i))) == True{} : Bool}:
  match b:
    case True{}:
      hs
    case False{}:
      ih

def HFA(hl: List<&2, M.Hl>, +i: Nat, +h: {hq(hl) == True{} : Bool}) -> {fq(M.hfind(hl, i)) == True{} : Bool}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +p, +l}, +t}:
      HF.b(Nat.is_eq(j, i), p, t, i, F1.andl(M.str_ok(p), hq(t), h), HFA(t, i, F1.andr(M.str_ok(p), hq(t), h)))

# a path in the link memory is good
def HFQ(+hl: List<&2, M.Hl>, +i: Nat, +q: String, +h: {hq(hl) == True{} : Bool}, +hm: {M.hfind(hl, i) == Some{q} : Maybe<&2, String>}) -> {M.str_ok(q) == True{} : Bool}:
  Equal.trans(Bool, M.str_ok(q), fq(M.hfind(hl, i)), True{}, Equal.cong(Maybe<&2, String>, Bool, z => fq(z), Some{q}, M.hfind(hl, i), Equal.sym(Maybe<&2, String>, M.hfind(hl, i), Some{q}, hm)), HFA(hl, i, h))

# the model's entry for a node seen (v_seen) keeps vq
def VSEEN(f: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +hp: {pok(p) == True{} : Bool}, +hx: {allx(xs) == True{} : Bool}, +hh: {hq(hl) == True{} : Bool},
    +hk: {kq(M.kx(k, p, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m)))) == True{} : Bool}, +hm: {M.hfind(hl, i) == f : Maybe<&2, String>})
    -> {vq(M.v_seen(f, cd, w, k, m, i, p, nl, xs, hl)) == True{} : Bool}:
  match f:
    case None{}:
      +x = M.xe(w, p, k, m)
      +c = Bool.or(Bool.not(cd), Nat.is_lt(1n, nl))
      L1.AND_TT(allx(x <> xs), hq(Bool.pick(List<&2, M.Hl>, c, M.Hl{i, p, Nat.sub(nl, 1n)} <> hl, hl)),
        L1.AND_TT(xq(x), allx(xs), L1.AND_TT(pok(p), kq(M.kx(k, p, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m)))), hp, hk), hx),
        HQP(c, i, p, Nat.sub(nl, 1n), hl, POKS(p, hp), hh))
    case Some{+q}:
      +x = M.xe(w, p, Fs.ELink{q}, m)
      L1.AND_TT(allx(x <> xs), hq(Bool.pick(List<&2, M.Hl>, cd, M.hdec(hl, i), hl)),
        L1.AND_TT(xq(x), allx(xs), L1.AND_TT(pok(p), M.str_ok(q), hp, HFQ(hl, i, q, hh, hm)), hx),
        HPQ(cd, cd, hl, i, hh))

def VEM(n: Fs.Node, +cd: Bool, +i: Nat, +p: String, +w: Fs.World, v: M.Va, +hp: {pok(p) == True{} : Bool}, +hv: {vq(v) == True{} : Bool})
    -> {vq(M.vemit(cd, n, i, p, w, v)) == True{} : Bool}:
  match n:
    case Fs.NDir{+m, +ks}:
      match v:
        case M.Va{+xs, +hl}:
          +x = M.xe(w, p, Fs.EDir{m}, m)
          L1.AND_TT(allx(x <> xs), hq(hl), L1.AND_TT(xq(x), allx(xs), L1.AND_TT(pok(p), True{}, hp, {==}), F1.andl(allx(xs), hq(hl), hv)), F1.andr(allx(xs), hq(hl), hv))
    case Fs.NFree{}:
      hv
    case Fs.NReg{+m, +d}:
      match v:
        case M.Va{+xs, +hl}:
          VSEEN(M.hfind(hl, i), cd, w, Fs.EReg{m, d}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl, hp, F1.andl(allx(xs), hq(hl), hv), F1.andr(allx(xs), hq(hl), hv), {==}, {==})
    case Fs.NSym{+m, +t}:
      match v:
        case M.Va{+xs, +hl}:
          VSEEN(M.hfind(hl, i), cd, w, Fs.ESym{M.m_sym(m), t}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl, hp, F1.andl(allx(xs), hq(hl), hv), F1.andr(allx(xs), hq(hl), hv), {==}, {==})
    case Fs.NFifo{+m}:
      match v:
        case M.Va{+xs, +hl}:
          VSEEN(M.hfind(hl, i), cd, w, Fs.EFifo{m}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl, hp, F1.andl(allx(xs), hq(hl), hv), F1.andr(allx(xs), hq(hl), hv), {==}, {==})
    case Fs.NDev{+m, +b, +x, +y}:
      match v:
        case M.Va{+xs, +hl}:
          VSEEN(M.hfind(hl, i), cd, w, Fs.EDev{m, b, x, y}, m, i, p, M.nlink(Fs.nodes(w), i), xs, hl, hp, F1.andl(allx(xs), hq(hl), hv), F1.andr(allx(xs), hq(hl), hv), {==}, {==})

def EFI(es: List<&2, L1.Ev>, +cd: Bool, +w: Fs.World, +acc: M.Va, +he: {eq8(es) == True{} : Bool}, +hv: {vq(acc) == True{} : Bool})
    -> {vq(L1.efold(cd, w, es, acc)) == True{} : Bool}:
  match es:
    case Nil{}:
      hv
    case Con{L1.Ev{+i, +p}, +t}:
      EFI(t, cd, w, M.vemit(cd, M.nget(Fs.nodes(w), i), i, p, w, acc), F1.andr(pok(p), eq8(t), he),
        VEM(M.nget(Fs.nodes(w), i), cd, i, p, w, acc, F1.andl(pok(p), eq8(t), he), hv))

def VQX(v: M.Va, +h: {vq(v) == True{} : Bool}) -> {allx(M.va_xs(v)) == True{} : Bool}:
  match v:
    case M.Va{+xs, +hl}:
      F1.andl(allx(xs), hq(hl), h)

# every entry of the roots' walk is good
def FOK(+w: Fs.World, +roots0: List<&2, String>, +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}, +hr: {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool}) -> {allx(M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []}))) == True{} : Bool}:
  +e = L1.VROOTS_EV(roots0, True{}, w, M.Va{[], []})
  %Equal.sym(M.Va, M.vroots(roots0, True{}, w, M.Va{[], []}), L1.efold(True{}, w, L1.evr(roots0, w), M.Va{[], []}), e) : {allx(M.va_xs(_)) == True{} : Bool}
  VQX(L1.efold(True{}, w, L1.evr(roots0, w), M.Va{[], []}), EFI(L1.evr(roots0, w), True{}, w, M.Va{[], []}, EVR(roots0, w, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), hr, hno), {==}))

def MEMX(pre: List<&2, Fs.Xe>, +x: Fs.Xe, +xs: List<&2, Fs.Xe>, +h: {allx(List.append(&2, Fs.Xe, pre, Con{x, xs})) == True{} : Bool}) -> {xq(x) == True{} : Bool}:
  match pre:
    case Nil{}:
      F1.andl(xq(x), allx(xs), h)
    case Con{+y, +t}:
      MEMX(t, x, xs, F1.andr(xq(y), allx(List.append(&2, Fs.Xe, t, Con{x, xs})), h))

# the member's entry on F is good: pok(p) and kq of its shown kind
def XKB(+w: Fs.World, +roots0: List<&2, String>, +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}, +hr: {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool},
    +pre: List<&2, Fs.Xe>, +p: String, +k: Fs.EKind, +m: Fs.Meta, +xs: List<&2, Fs.Xe>,
    +eF: {M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []})) == List.append(&2, Fs.Xe, pre, Con{M.xe(w, p, k, m), xs}) : List<&2, Fs.Xe>})
    -> {Bool.and(pok(p), kq(M.kx(k, p, M.acct_name(Fs.users(w), M.m_uid(m)), M.acct_name(Fs.groups(w), M.m_gid(m))))) == True{} : Bool}:
  +A = List.append(&2, Fs.Xe, pre, Con{M.xe(w, p, k, m), xs})
  MEMX(pre, M.xe(w, p, k, m), xs, Equal.trans(Bool, allx(A), allx(M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []}))), True{}, Equal.cong(List<&2, Fs.Xe>, Bool, z => allx(z), A, M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []})), Equal.sym(List<&2, Fs.Xe>, M.va_xs(M.vroots(roots0, True{}, w, M.Va{[], []})), A, eF)), FOK(w, roots0, hno, hr)))
