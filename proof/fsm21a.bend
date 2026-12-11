# The final comparison after the nanosecond change (79f660a): an entry's
# kind is kx(k, path, owner names), its mtime's ns zeroed unless the
# header needs pax anyway. kx ignores ns in its decision and is
# idempotent (KX_IDEM), and it keeps owners (EKU_KX), so a target node
# holding the zeroed kind of its source at the path where the source walk
# first shows it gives the same entry there (NDX_ENT, DIR_ENT).
# Where the paths come from: a non-directory's first path is its
# hard-link memory entry's, so its kind equation is stated over a walk's
# memory (hkt == hks; HK_VW: an equation at a walk's end holds at its
# start; FK: the kind at the first path); a directory is shown once, at
# the path kdp pairs it with (ppm over the pair list dp and its parallel
# path list dpp; PPM_EQ with dmk == dmx).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ./fsm13.bend as F13
import ./fsm16.bend as F16
import ./fsm17.bend as F17
import ./fsm20.bend as F20
import ../../bend2-libs/proof-kit/array.bend as Arr

# Definitions
# -----------

# a directory's entry metadata at path q (owner names from us, gs)
def dkx(+m: Fs.Meta, +q: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> Fs.Meta:
  M.zns(m, M.ns_keep(String.append(q, "/"), 53, m, M.acct_name(us, M.m_uid(m)), M.acct_name(gs, M.m_gid(m)), "", 0, 0))

# what xe(w, q, k, m) shows (us, gs = w's tables)
def xk(k: Fs.EKind, +m: Fs.Meta, +q: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> Fs.EKind:
  M.kx(k, q, M.acct_name(us, M.m_uid(m)), M.acct_name(gs, M.m_gid(m)))

def hk1(mj: Maybe<&2, Nat>, +NS: List<&2, Fs.Node>) -> Fs.EKind:
  match mj:
    case None{}:
      Fs.ELink{""}
    case Some{j}:
      M.ekind(F17.nd(M.nget(NS, j)))

# per memory entry: the image's kind (directories blanked) ...
def hkt(hl: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>) -> List<&2, Fs.EKind>:
  match hl:
    case Nil{}:
      []
    case Con{M.Hl{i, q, l}, t}:
      hk1(F17.ilook(im, i), NS) <> hkt(t, im, NS)

# ... and the source's kind as shown at the entry's (first) path
def hks(hl: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> List<&2, Fs.EKind>:
  match hl:
    case Nil{}:
      []
    case Con{M.Hl{+i, q, l}, t}:
      xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs) <> hks(t, ns, us, gs)

# the pair Ip{i, j} sits in dp with path p in dpp
def ppm(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +i: Nat, +j: Nat, +p: String) -> Bool:
  match dp, dpp:
    case Con{F13.Ip{s, t}, r}, Con{q, rq}:
      Bool.or(Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)), ppm(r, rq, i, j, p))
    case Nil{}, ys:
      False{}
    case Con{x, r}, Nil{}:
      False{}

# the directory pairs' entry metadata at their paths
def dmx(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>) -> List<&2, Fs.Meta>:
  match dp, dpp:
    case Con{F13.Ip{s, t}, r}, Con{q, rq}:
      dkx(M.meta_of(M.nget(ns, s)), q, us, gs) <> dmx(r, rq, ns, us, gs)
    case Nil{}, ys:
      []
    case Con{x, r}, Nil{}:
      []

# krel-shaped: each directory pair sits in (dp, dpp) at its walk path
def kdp(+f: Nat, ks: List<&2, Fs.Kid>, kt: List<&2, Fs.Kid>, +pre: String, +ns: List<&2, Fs.Node>, +NS: List<&2, Fs.Node>, +dp: List<&2, F13.Ip>, +dpp: List<&2, String>) -> Bool:
  match f, ks, kt:
    case 0n, ks, kt:
      True{}
    case 1n+g, Nil{}, Nil{}:
      True{}
    case 1n+g, Nil{}, Con{y, r2}:
      True{}
    case 1n+g, Con{x, r}, Nil{}:
      True{}
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}, Con{Fs.Kid{n2, +j}, +r2}:
      +p = String.append(pre, n)
      +P = Bool.pick(Bool, M.is_dir(M.nget(ns, i)), Bool.and(ppm(dp, dpp, i, j, p), kdp(g, M.subkids(M.nget(ns, i)), M.kids_of(M.nget(NS, j)), String.append(p, "/"), ns, NS, dp, dpp)), True{})
      Bool.and(P, kdp(1n+g, r, r2, pre, ns, NS, dp, dpp))

def va_hl(v: M.Va) -> List<&2, M.Hl>:
  match v:
    case M.Va{xs, hl}:
      hl

# a memory's first path, or d
def fp(mo: Maybe<&2, String>, +d: String) -> String:
  match mo:
    case None{}:
      d
    case Some{v}:
      v

def elnk(k: Fs.EKind) -> Bool:
  match k:
    case Fs.ELink{t}:
      True{}
    case _:
      False{}

def ek_uid(k: Fs.EKind) -> U32:
  match k:
    case Fs.EReg{m, d}:
      M.m_uid(m)
    case Fs.EDir{m}:
      M.m_uid(m)
    case Fs.ESym{m, t}:
      M.m_uid(m)
    case Fs.EFifo{m}:
      M.m_uid(m)
    case Fs.EDev{m, b, x, y}:
      M.m_uid(m)
    case Fs.ELink{t}:
      0

def ek_gid(k: Fs.EKind) -> U32:
  match k:
    case Fs.EReg{m, d}:
      M.m_gid(m)
    case Fs.EDir{m}:
      M.m_gid(m)
    case Fs.ESym{m, t}:
      M.m_gid(m)
    case Fs.EFifo{m}:
      M.m_gid(m)
    case Fs.EDev{m, b, x, y}:
      M.m_gid(m)
    case Fs.ELink{t}:
      0

# zns and kx
# ----------

def UZ(m: Fs.Meta, b: Bool) -> {M.m_uid(M.zns(m, b)) == M.m_uid(m) : U32}:
  match m, b:
    case Fs.Meta{md, t, x, u, g}, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}

def GZ(m: Fs.Meta, b: Bool) -> {M.m_gid(M.zns(m, b)) == M.m_gid(m) : U32}:
  match m, b:
    case Fs.Meta{md, t, x, u, g}, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}

def ZZ(m: Fs.Meta, b: Bool) -> {M.zns(M.zns(m, b), b) == M.zns(m, b) : Fs.Meta}:
  match m, b:
    case Fs.Meta{md, t, x, u, g}, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}

# the decision ignores ns
def NSK_Z(+path: String, +kind: U32, m: Fs.Meta, b: Bool, +un: String, +gn: String, +link: String, +maj: U32, +min: U32)
    -> {M.ns_keep(path, kind, M.zns(m, b), un, gn, link, maj, min) == M.ns_keep(path, kind, m, un, gn, link, maj, min) : Bool}:
  match m, b:
    case Fs.Meta{md, t, x, u, g}, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}

# zns(zns(m, K(zns m)), ..) == zns(m, K m) for a decision K at fixed arguments
def ZK(+path: String, +kind: U32, +m: Fs.Meta, +un: String, +gn: String, +link: String, +maj: U32, +min: U32)
    -> {M.zns(M.zns(m, M.ns_keep(path, kind, m, un, gn, link, maj, min)), M.ns_keep(path, kind, M.zns(m, M.ns_keep(path, kind, m, un, gn, link, maj, min)), un, gn, link, maj, min)) == M.zns(m, M.ns_keep(path, kind, m, un, gn, link, maj, min)) : Fs.Meta}:
  +K = M.ns_keep(path, kind, m, un, gn, link, maj, min)
  Equal.trans(Fs.Meta, M.zns(M.zns(m, K), M.ns_keep(path, kind, M.zns(m, K), un, gn, link, maj, min)), M.zns(M.zns(m, K), K), M.zns(m, K),
    Equal.cong(Bool, Fs.Meta, z => M.zns(M.zns(m, K), z), M.ns_keep(path, kind, M.zns(m, K), un, gn, link, maj, min), K, NSK_Z(path, kind, m, K, un, gn, link, maj, min)),
    ZZ(m, K))

def KX_IDEM(k: Fs.EKind, +p: String, +un: String, +gn: String) -> {M.kx(M.kx(k, p, un, gn), p, un, gn) == M.kx(k, p, un, gn) : Fs.EKind}:
  match k:
    case Fs.EReg{+m, +d}:
      +K = M.ns_keep(p, 48, m, un, gn, "", 0, 0)
      Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EReg{z, d}, M.zns(M.zns(m, K), M.ns_keep(p, 48, M.zns(m, K), un, gn, "", 0, 0)), M.zns(m, K), ZK(p, 48, m, un, gn, "", 0, 0))
    case Fs.EDir{+m}:
      +P = String.append(p, "/")
      +K = M.ns_keep(P, 53, m, un, gn, "", 0, 0)
      Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EDir{z}, M.zns(M.zns(m, K), M.ns_keep(P, 53, M.zns(m, K), un, gn, "", 0, 0)), M.zns(m, K), ZK(P, 53, m, un, gn, "", 0, 0))
    case Fs.ESym{+m, +t}:
      +K = M.ns_keep(p, 50, m, un, gn, t, 0, 0)
      Equal.cong(Fs.Meta, Fs.EKind, z => Fs.ESym{z, t}, M.zns(M.zns(m, K), M.ns_keep(p, 50, M.zns(m, K), un, gn, t, 0, 0)), M.zns(m, K), ZK(p, 50, m, un, gn, t, 0, 0))
    case Fs.EFifo{+m}:
      +K = M.ns_keep(p, 54, m, un, gn, "", 0, 0)
      Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EFifo{z}, M.zns(M.zns(m, K), M.ns_keep(p, 54, M.zns(m, K), un, gn, "", 0, 0)), M.zns(m, K), ZK(p, 54, m, un, gn, "", 0, 0))
    case Fs.EDev{+m, +b, +x, +y}:
      +c = Bool.pick(U32, b, 52, 51)
      +K = M.ns_keep(p, c, m, un, gn, "", x, y)
      Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EDev{z, b, x, y}, M.zns(M.zns(m, K), M.ns_keep(p, c, M.zns(m, K), un, gn, "", x, y)), M.zns(m, K), ZK(p, c, m, un, gn, "", x, y))
    case Fs.ELink{t}:
      {==}

def ELX(k: Fs.EKind, +p: String, +un: String, +gn: String) -> {elnk(M.kx(k, p, un, gn)) == elnk(k) : Bool}:
  match k:
    case Fs.EReg{m, d}:
      {==}
    case Fs.EDir{m}:
      {==}
    case Fs.ESym{m, t}:
      {==}
    case Fs.EFifo{m}:
      {==}
    case Fs.EDev{m, b, x, y}:
      {==}
    case Fs.ELink{t}:
      {==}

def USYM(m: Fs.Meta) -> {M.m_uid(M.m_sym(m)) == M.m_uid(m) : U32}:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      {==}

def GSYM(m: Fs.Meta) -> {M.m_gid(M.m_sym(m)) == M.m_gid(m) : U32}:
  match m:
    case Fs.Meta{md, t, x, u, g}:
      {==}

def EKU(n: Fs.Node, +hf: {M.is_free(n) == False{} : Bool}) -> {ek_uid(M.ekind(n)) == M.m_uid(M.meta_of(n)) : U32}:
  match n:
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NSym{+m, t}:
      USYM(m)
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({ek_uid(M.ekind(Fs.NFree{})) == M.m_uid(M.meta_of(Fs.NFree{})) : U32}, hf)

def EKG(n: Fs.Node, +hf: {M.is_free(n) == False{} : Bool}) -> {ek_gid(M.ekind(n)) == M.m_gid(M.meta_of(n)) : U32}:
  match n:
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NSym{+m, t}:
      GSYM(m)
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({ek_gid(M.ekind(Fs.NFree{})) == M.m_gid(M.meta_of(Fs.NFree{})) : U32}, hf)

def EKU_KX(k: Fs.EKind, +p: String, +un: String, +gn: String) -> {ek_uid(M.kx(k, p, un, gn)) == ek_uid(k) : U32}:
  match k:
    case Fs.EReg{+m, d}:
      UZ(m, M.ns_keep(p, 48, m, un, gn, "", 0, 0))
    case Fs.EDir{+m}:
      UZ(m, M.ns_keep(String.append(p, "/"), 53, m, un, gn, "", 0, 0))
    case Fs.ESym{+m, +t}:
      UZ(m, M.ns_keep(p, 50, m, un, gn, t, 0, 0))
    case Fs.EFifo{+m}:
      UZ(m, M.ns_keep(p, 54, m, un, gn, "", 0, 0))
    case Fs.EDev{+m, +b, +x, +y}:
      UZ(m, M.ns_keep(p, Bool.pick(U32, b, 52, 51), m, un, gn, "", x, y))
    case Fs.ELink{t}:
      {==}

def EKG_KX(k: Fs.EKind, +p: String, +un: String, +gn: String) -> {ek_gid(M.kx(k, p, un, gn)) == ek_gid(k) : U32}:
  match k:
    case Fs.EReg{+m, d}:
      GZ(m, M.ns_keep(p, 48, m, un, gn, "", 0, 0))
    case Fs.EDir{+m}:
      GZ(m, M.ns_keep(String.append(p, "/"), 53, m, un, gn, "", 0, 0))
    case Fs.ESym{+m, +t}:
      GZ(m, M.ns_keep(p, 50, m, un, gn, t, 0, 0))
    case Fs.EFifo{+m}:
      GZ(m, M.ns_keep(p, 54, m, un, gn, "", 0, 0))
    case Fs.EDev{+m, +b, +x, +y}:
      GZ(m, M.ns_keep(p, Bool.pick(U32, b, 52, 51), m, un, gn, "", x, y))
    case Fs.ELink{t}:
      {==}

# kx with equal names
def KXC(+k: Fs.EKind, +p: String, +u1: String, +u2: String, +g1: String, +g2: String, +eu: {u1 == u2 : String}, +eg: {g1 == g2 : String})
    -> {M.kx(k, p, u1, g1) == M.kx(k, p, u2, g2) : Fs.EKind}:
  Equal.trans(Fs.EKind, M.kx(k, p, u1, g1), M.kx(k, p, u2, g1), M.kx(k, p, u2, g2),
    Equal.cong(String, Fs.EKind, z => M.kx(k, p, z, g1), u1, u2, eu),
    Equal.cong(String, Fs.EKind, z => M.kx(k, p, u2, z), g1, g2, eg))

# an account name through equal tables and equal ids
def ANE(+xs: List<&2, Fs.Acct>, +ys: List<&2, Fs.Acct>, +a: U32, +b: U32, +ex: {xs == ys : List<&2, Fs.Acct>}, +ea: {a == b : U32})
    -> {M.acct_name(xs, a) == M.acct_name(ys, b) : String}:
  Equal.trans(String, M.acct_name(xs, a), M.acct_name(xs, b), M.acct_name(ys, b),
    Equal.cong(U32, String, z => M.acct_name(xs, z), a, b, ea),
    Equal.cong(List<&2, Fs.Acct>, String, z => M.acct_name(z, b), xs, ys, ex))

# a non-directory: a target holding the shown kind shows it again
def NDX_ENT(+a: Fs.Node, +b: Fs.Node, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +uT: List<&2, Fs.Acct>, +gT: List<&2, Fs.Acct>,
    +hfa: {M.is_free(a) == False{} : Bool}, +hfb: {M.is_free(b) == False{} : Bool},
    +ek: {M.ekind(b) == xk(M.ekind(a), M.meta_of(a), p, us, gs) : Fs.EKind},
    +hU: {uT == us : List<&2, Fs.Acct>}, +hG: {gT == gs : List<&2, Fs.Acct>})
    -> {xk(M.ekind(b), M.meta_of(b), p, uT, gT) == xk(M.ekind(a), M.meta_of(a), p, us, gs) : Fs.EKind}:
  +ua = M.m_uid(M.meta_of(a))
  +ga = M.m_gid(M.meta_of(a))
  +ub = M.m_uid(M.meta_of(b))
  +gb = M.m_gid(M.meta_of(b))
  +K = xk(M.ekind(a), M.meta_of(a), p, us, gs)
  +un = M.acct_name(us, ua)
  +gn = M.acct_name(gs, ga)
  +eub = Equal.trans(U32, ub, ek_uid(M.ekind(b)), ua, Equal.sym(U32, ek_uid(M.ekind(b)), ub, EKU(b, hfb)),
    Equal.trans(U32, ek_uid(M.ekind(b)), ek_uid(K), ua, Equal.cong(Fs.EKind, U32, z => ek_uid(z), M.ekind(b), K, ek),
      Equal.trans(U32, ek_uid(K), ek_uid(M.ekind(a)), ua, EKU_KX(M.ekind(a), p, un, gn), EKU(a, hfa))))
  +egb = Equal.trans(U32, gb, ek_gid(M.ekind(b)), ga, Equal.sym(U32, ek_gid(M.ekind(b)), gb, EKG(b, hfb)),
    Equal.trans(U32, ek_gid(M.ekind(b)), ek_gid(K), ga, Equal.cong(Fs.EKind, U32, z => ek_gid(z), M.ekind(b), K, ek),
      Equal.trans(U32, ek_gid(K), ek_gid(M.ekind(a)), ga, EKG_KX(M.ekind(a), p, un, gn), EKG(a, hfa))))
  Equal.trans(Fs.EKind, M.kx(M.ekind(b), p, M.acct_name(uT, ub), M.acct_name(gT, gb)), M.kx(M.ekind(b), p, un, gn), K,
    KXC(M.ekind(b), p, M.acct_name(uT, ub), un, M.acct_name(gT, gb), gn, ANE(uT, us, ub, ua, hU, eub), ANE(gT, gs, gb, ga, hG, egb)),
    Equal.trans(Fs.EKind, M.kx(M.ekind(b), p, un, gn), M.kx(K, p, un, gn), K,
      Equal.cong(Fs.EKind, Fs.EKind, z => M.kx(z, p, un, gn), M.ekind(b), K, ek),
      KX_IDEM(M.ekind(a), p, un, gn)))

# a directory: a target holding the shown metadata shows it again
def DIR_ENT(+m: Fs.Meta, +mb: Fs.Meta, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +uT: List<&2, Fs.Acct>, +gT: List<&2, Fs.Acct>,
    +hm: {mb == dkx(m, p, us, gs) : Fs.Meta}, +hU: {uT == us : List<&2, Fs.Acct>}, +hG: {gT == gs : List<&2, Fs.Acct>})
    -> {xk(Fs.EDir{mb}, mb, p, uT, gT) == xk(Fs.EDir{m}, m, p, us, gs) : Fs.EKind}:
  +un = M.acct_name(us, M.m_uid(m))
  +gn = M.acct_name(gs, M.m_gid(m))
  +D = dkx(m, p, us, gs)
  +K = M.ns_keep(String.append(p, "/"), 53, m, un, gn, "", 0, 0)
  +eub = Equal.trans(U32, M.m_uid(mb), M.m_uid(D), M.m_uid(m), Equal.cong(Fs.Meta, U32, z => M.m_uid(z), mb, D, hm), UZ(m, K))
  +egb = Equal.trans(U32, M.m_gid(mb), M.m_gid(D), M.m_gid(m), Equal.cong(Fs.Meta, U32, z => M.m_gid(z), mb, D, hm), GZ(m, K))
  Equal.trans(Fs.EKind, M.kx(Fs.EDir{mb}, p, M.acct_name(uT, M.m_uid(mb)), M.acct_name(gT, M.m_gid(mb))), M.kx(Fs.EDir{mb}, p, un, gn), M.kx(Fs.EDir{m}, p, un, gn),
    KXC(Fs.EDir{mb}, p, M.acct_name(uT, M.m_uid(mb)), un, M.acct_name(gT, M.m_gid(mb)), gn, ANE(uT, us, M.m_uid(mb), M.m_uid(m), hU, eub), ANE(gT, gs, M.m_gid(mb), M.m_gid(m), hG, egb)),
    Equal.trans(Fs.EKind, M.kx(Fs.EDir{mb}, p, un, gn), M.kx(Fs.EDir{D}, p, un, gn), M.kx(Fs.EDir{m}, p, un, gn),
      Equal.cong(Fs.Meta, Fs.EKind, z => M.kx(Fs.EDir{z}, p, un, gn), mb, D, hm),
      KX_IDEM(Fs.EDir{m}, p, un, gn)))

# Target kinds from a shown kind
# ------------------------------

def NDK_BAD(-T: Type, +K: Fs.EKind, +hK: {elnk(K) == False{} : Bool}, +e: {Fs.ELink{""} == K : Fs.EKind}) -> T:
  Arr.C1.Bool.clash.tf(T, Equal.trans(Bool, True{}, elnk(K), False{}, Equal.cong(Fs.EKind, Bool, z => elnk(z), Fs.ELink{""}, K, e), hK))

# a target whose blanked kind is a non-link kind: a non-directory, not free, of that kind
def NDK_D(b: Fs.Node, +K: Fs.EKind, +hK: {elnk(K) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == K : Fs.EKind}) -> {M.is_dir(b) == False{} : Bool}:
  match b:
    case Fs.NDir{m, ks}:
      NDK_BAD({M.is_dir(Fs.NDir{m, ks}) == False{} : Bool}, K, hK, ek)
    case Fs.NFree{}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, x, y, z}:
      {==}

def NDK_F(b: Fs.Node, +K: Fs.EKind, +hK: {elnk(K) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == K : Fs.EKind}) -> {M.is_free(b) == False{} : Bool}:
  match b:
    case Fs.NFree{}:
      NDK_BAD({M.is_free(Fs.NFree{}) == False{} : Bool}, K, hK, ek)
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, x, y, z}:
      {==}

def NDK_E(b: Fs.Node, +K: Fs.EKind, +hK: {elnk(K) == False{} : Bool}, +ek: {M.ekind(F17.nd(b)) == K : Fs.EKind}) -> {M.ekind(b) == K : Fs.EKind}:
  match b:
    case Fs.NFree{}:
      NDK_BAD({M.ekind(Fs.NFree{}) == K : Fs.EKind}, K, hK, ek)
    case Fs.NDir{m, ks}:
      NDK_BAD({M.ekind(Fs.NDir{m, ks}) == K : Fs.EKind}, K, hK, ek)
    case Fs.NReg{m, d}:
      ek
    case Fs.NSym{m, t}:
      ek
    case Fs.NFifo{m}:
      ek
    case Fs.NDev{m, x, y, z}:
      ek

def LNK_N(n: Fs.Node, +hd: {M.is_dir(n) == False{} : Bool}, +hf: {M.is_free(n) == False{} : Bool}) -> {elnk(M.ekind(n)) == False{} : Bool}:
  match n:
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.tf({elnk(M.ekind(Fs.NDir{m, ks})) == False{} : Bool}, hd)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.tf({elnk(M.ekind(Fs.NFree{})) == False{} : Bool}, hf)
    case Fs.NReg{m, d}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, b, x, y}:
      {==}

# a non-directory's shown kind is no link
def LNK_X(+a: Fs.Node, +p: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +hd: {M.is_dir(a) == False{} : Bool}, +hf: {M.is_free(a) == False{} : Bool})
    -> {elnk(xk(M.ekind(a), M.meta_of(a), p, us, gs)) == False{} : Bool}:
  Equal.trans(Bool, elnk(xk(M.ekind(a), M.meta_of(a), p, us, gs)), elnk(M.ekind(a)), False{},
    ELX(M.ekind(a), p, M.acct_name(us, M.m_uid(M.meta_of(a))), M.acct_name(gs, M.m_gid(M.meta_of(a)))), LNK_N(a, hd, hf))

# Directory pairs
# ---------------

def PX.c(c: Bool, +s: Nat, +t: Nat, +q: String, +r: List<&2, F13.Ip>, +rq: List<&2, String>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>,
    +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +i: Nat, +j: Nat, +p: String,
    +hc: {Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)) == c : Bool},
    +eh: {M.meta_of(M.nget(NS, t)) == dkx(M.meta_of(M.nget(ns, s)), q, us, gs) : Fs.Meta},
    +hp: {Bool.or(c, ppm(r, rq, i, j, p)) == True{} : Bool},
    ih: @+h2: {ppm(r, rq, i, j, p) == True{} : Bool} -> {M.meta_of(M.nget(NS, j)) == dkx(M.meta_of(M.nget(ns, i)), p, us, gs) : Fs.Meta})
    -> {M.meta_of(M.nget(NS, j)) == dkx(M.meta_of(M.nget(ns, i)), p, us, gs) : Fs.Meta}:
  match c:
    case True{}:
      +h1 = F1.andl(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc)
      +esi = F11.NEQ_S(s, i, F1.andl(Nat.is_eq(s, i), Nat.is_eq(t, j), h1))
      +etj = F11.NEQ_S(t, j, F1.andr(Nat.is_eq(s, i), Nat.is_eq(t, j), h1))
      +eqp = F1.seqs(q, p, F1.andr(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p), hc))
      Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, j)), M.meta_of(M.nget(NS, t)), dkx(M.meta_of(M.nget(ns, i)), p, us, gs),
        Equal.cong(Nat, Fs.Meta, z => M.meta_of(M.nget(NS, z)), j, t, Equal.sym(Nat, t, j, etj)),
        Equal.trans(Fs.Meta, M.meta_of(M.nget(NS, t)), dkx(M.meta_of(M.nget(ns, s)), q, us, gs), dkx(M.meta_of(M.nget(ns, i)), p, us, gs), eh,
          Equal.trans(Fs.Meta, dkx(M.meta_of(M.nget(ns, s)), q, us, gs), dkx(M.meta_of(M.nget(ns, i)), q, us, gs), dkx(M.meta_of(M.nget(ns, i)), p, us, gs),
            Equal.cong(Nat, Fs.Meta, z => dkx(M.meta_of(M.nget(ns, z)), q, us, gs), s, i, esi),
            Equal.cong(String, Fs.Meta, z => dkx(M.meta_of(M.nget(ns, i)), z, us, gs), q, p, eqp))))
    case False{}:
      ih(hp)

# PPM_EQ: a directory pair's target metadata is its source's as shown at the pair's path
def PPM_EQ(dp: List<&2, F13.Ip>, dpp: List<&2, String>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +i: Nat, +j: Nat, +p: String,
    +he: {F20.dmk(dp, NS) == dmx(dp, dpp, ns, us, gs) : List<&2, Fs.Meta>}, +hp: {ppm(dp, dpp, i, j, p) == True{} : Bool})
    -> {M.meta_of(M.nget(NS, j)) == dkx(M.meta_of(M.nget(ns, i)), p, us, gs) : Fs.Meta}:
  match dp, dpp:
    case Con{F13.Ip{+s, +t}, +r}, Con{+q, +rq}:
      -L = List<&2, Fs.Meta>
      +eh = Equal.cong(L, Fs.Meta, z => F20.mhd(z), F20.dmk(Con{F13.Ip{s, t}, r}, NS), dmx(Con{F13.Ip{s, t}, r}, Con{q, rq}, ns, us, gs), he)
      +et = Equal.cong(L, L, z => F20.mtl(z), F20.dmk(Con{F13.Ip{s, t}, r}, NS), dmx(Con{F13.Ip{s, t}, r}, Con{q, rq}, ns, us, gs), he)
      PX.c(Bool.and(Bool.and(Nat.is_eq(s, i), Nat.is_eq(t, j)), String.eq(q, p)), s, t, q, r, rq, NS, ns, us, gs, i, j, p, {==}, eh, hp,
        +h2 => PPM_EQ(r, rq, NS, ns, us, gs, i, j, p, et, h2))
    case Nil{}, ys:
      Arr.C1.Bool.clash.ft({M.meta_of(M.nget(NS, j)) == dkx(M.meta_of(M.nget(ns, i)), p, us, gs) : Fs.Meta}, hp)
    case Con{x, r}, Nil{}:
      Arr.C1.Bool.clash.ft({M.meta_of(M.nget(NS, j)) == dkx(M.meta_of(M.nget(ns, i)), p, us, gs) : Fs.Meta}, hp)

# The memory equation
# -------------------

def MCLS(-T: Type, +q: String, +h: {None{} == Some{q} : Maybe<&2, String>}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.cong(Maybe<&2, String>, Bool, x => Maybe.is_some(&2, String, x), None{}, Some{q}, h))

def SOME_INJS(+a: String, +b: String, +h: {Some{a} == Some{b} : Maybe<&2, String>}) -> {a == b : String}:
  Equal.cong(Maybe<&2, String>, String, z => fp(z, ""), Some{a}, Some{b}, h)

def HKF.c(c: Bool, +i0: Nat, +q0: String, +t: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>,
    +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +i: Nat, +q: String,
    +hc: {Nat.is_eq(i0, i) == c : Bool},
    +hf: {Bool.pick(Maybe<&2, String>, c, Some{q0}, M.hfind(t, i)) == Some{q} : Maybe<&2, String>},
    +eh: {hk1(F17.ilook(im, i0), NS) == xk(M.ekind(M.nget(ns, i0)), M.meta_of(M.nget(ns, i0)), q0, us, gs) : Fs.EKind},
    ih: @+h2: {M.hfind(t, i) == Some{q} : Maybe<&2, String>} -> {hk1(F17.ilook(im, i), NS) == xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs) : Fs.EKind})
    -> {hk1(F17.ilook(im, i), NS) == xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs) : Fs.EKind}:
  match c:
    case True{}:
      +esi = F11.NEQ_S(i0, i, hc)
      +eq = SOME_INJS(q0, q, hf)
      Equal.trans(Fs.EKind, hk1(F17.ilook(im, i), NS), hk1(F17.ilook(im, i0), NS), xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs),
        Equal.cong(Nat, Fs.EKind, z => hk1(F17.ilook(im, z), NS), i, i0, Equal.sym(Nat, i0, i, esi)),
        Equal.trans(Fs.EKind, hk1(F17.ilook(im, i0), NS), xk(M.ekind(M.nget(ns, i0)), M.meta_of(M.nget(ns, i0)), q0, us, gs), xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs), eh,
          Equal.trans(Fs.EKind, xk(M.ekind(M.nget(ns, i0)), M.meta_of(M.nget(ns, i0)), q0, us, gs), xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q0, us, gs), xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs),
            Equal.cong(Nat, Fs.EKind, z => xk(M.ekind(M.nget(ns, z)), M.meta_of(M.nget(ns, z)), q0, us, gs), i0, i, esi),
            Equal.cong(String, Fs.EKind, z => xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), z, us, gs), q0, q, eq))))
    case False{}:
      ih(hf)

# HKF: a memory entry's inode: its image's kind is the source's as shown at the entry's path
def HKF(hs: List<&2, M.Hl>, +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +i: Nat, +q: String, +hf: {M.hfind(hs, i) == Some{q} : Maybe<&2, String>},
    +h: {hkt(hs, im, NS) == hks(hs, ns, us, gs) : List<&2, Fs.EKind>})
    -> {hk1(F17.ilook(im, i), NS) == xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs) : Fs.EKind}:
  match hs:
    case Nil{}:
      MCLS({hk1(F17.ilook(im, i), NS) == xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), q, us, gs) : Fs.EKind}, q, hf)
    case Con{M.Hl{+i0, +q0, +l0}, +t}:
      -L = List<&2, Fs.EKind>
      +eh = Equal.cong(L, Fs.EKind, z => F20.ehd(z), hkt(Con{M.Hl{i0, q0, l0}, t}, im, NS), hks(Con{M.Hl{i0, q0, l0}, t}, ns, us, gs), h)
      +et = Equal.cong(L, L, z => F20.etl(z), hkt(Con{M.Hl{i0, q0, l0}, t}, im, NS), hks(Con{M.Hl{i0, q0, l0}, t}, ns, us, gs), h)
      HKF.c(Nat.is_eq(i0, i), i0, q0, t, im, NS, ns, us, gs, i, q, {==}, hf, eh, +h2 => HKF(t, im, NS, ns, us, gs, i, q, h2, et))

# FK: at a non-directory's visit: its image's kind is the source's as shown at its first path
def FK(mo: Maybe<&2, String>, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hs: List<&2, M.Hl>,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +hf: {M.hfind(hs, i) == mo : Maybe<&2, String>},
    +h: {hkt(va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hs)), im, NS) == hks(va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hs)), ns, us, gs) : List<&2, Fs.EKind>})
    -> {hk1(F17.ilook(im, i), NS) == xk(M.ekind(M.nget(ns, i)), M.meta_of(M.nget(ns, i)), fp(mo, p), us, gs) : Fs.EKind}:
  match mo:
    case None{}:
      -L = List<&2, Fs.EKind>
      +H = {Con{M.Hl{i, p, Nat.sub(nl, 1n)}, hs} : List<&2, M.Hl>}
      Equal.cong(L, Fs.EKind, z => F20.ehd(z), hkt(H, im, NS), hks(H, ns, us, gs), h)
    case Some{+q}:
      HKF(hs, im, NS, ns, us, gs, i, q, hf, h)

# the walks only push onto the memory: the equation at a walk's end holds at its start
def HKS(mo: Maybe<&2, String>, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +h: {hkt(va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hl)), im, NS) == hks(va_hl(M.v_seen(mo, False{}, w, k, m, i, p, nl, xs, hl)), ns, us, gs) : List<&2, Fs.EKind>})
    -> {hkt(hl, im, NS) == hks(hl, ns, us, gs) : List<&2, Fs.EKind>}:
  match mo:
    case None{}:
      -L = List<&2, Fs.EKind>
      +H = {Con{M.Hl{i, p, Nat.sub(nl, 1n)}, hl} : List<&2, M.Hl>}
      Equal.cong(L, L, z => F20.etl(z), hkt(H, im, NS), hks(H, ns, us, gs), h)
    case Some{q}:
      h

def HK_EMIT(n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +h: {hkt(va_hl(M.vemit(False{}, n, i, p, w, acc)), im, NS) == hks(va_hl(M.vemit(False{}, n, i, p, w, acc)), ns, us, gs) : List<&2, Fs.EKind>})
    -> {hkt(va_hl(acc), im, NS) == hks(va_hl(acc), ns, us, gs) : List<&2, Fs.EKind>}:
  match n, acc:
    case Fs.NDir{m, ks}, M.Va{xs, hl}:
      h
    case Fs.NFree{}, a:
      h
    case Fs.NReg{+m, +d}, M.Va{+xs, +hl}:
      HKS(M.hfind(hl, i), M.ekind(Fs.NReg{m, d}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, h)
    case Fs.NSym{+m, +t}, M.Va{+xs, +hl}:
      HKS(M.hfind(hl, i), M.ekind(Fs.NSym{m, t}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, h)
    case Fs.NFifo{+m}, M.Va{+xs, +hl}:
      HKS(M.hfind(hl, i), M.ekind(Fs.NFifo{m}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, h)
    case Fs.NDev{+m, +b, +x, +y}, M.Va{+xs, +hl}:
      HKS(M.hfind(hl, i), M.ekind(Fs.NDev{m, b, x, y}), m, i, p, M.nlink(Fs.nodes(w), i), w, xs, hl, im, NS, ns, us, gs, h)

def HK_VW(+f: Nat, ks: List<&2, Fs.Kid>, +w: Fs.World, +pre: String, +acc: M.Va,
    +im: List<&2, F13.Ip>, +NS: List<&2, Fs.Node>, +ns: List<&2, Fs.Node>, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +h: {hkt(va_hl(M.vw(f, ks, False{}, w, pre, acc)), im, NS) == hks(va_hl(M.vw(f, ks, False{}, w, pre, acc)), ns, us, gs) : List<&2, Fs.EKind>})
    -> {hkt(va_hl(acc), im, NS) == hks(va_hl(acc), ns, us, gs) : List<&2, Fs.EKind>}:
  match f, ks:
    case 0n, Nil{}:
      h
    case 0n, Con{k, r}:
      h
    case 1n+g, Nil{}:
      h
    case 1n+g, Con{Fs.Kid{+n, +i}, +r}:
      +p = String.append(pre, n)
      +nn = M.nget(Fs.nodes(w), i)
      +E = M.vemit(False{}, nn, i, p, w, acc)
      +X = M.vw(g, M.subkids(nn), False{}, w, String.append(p, "/"), E)
      HK_EMIT(nn, i, p, w, acc, im, NS, ns, us, gs, HK_VW(g, M.subkids(nn), w, String.append(p, "/"), E, im, NS, ns, us, gs, HK_VW(1n+g, r, w, pre, X, im, NS, ns, us, gs, h)))
