# tar_entries, the map: a member as tar c writes it (Mm: its header's
# values and its data) lists, under tar t, as the entry the model's walk
# makes of it (M.xe's form: the path, kx'd kind, owner names).
#
# wm(p, k, m, un, gn, a, b) is the member tar c's pm_emit writes for the
# model's entry (p, k) with the node's own meta m (a symlink's real mode;
# the model's k holds m_sym m) and owner names un, gn: kind byte, path (a
# directory's with '/'), size (a regular file's |d|), link, device numbers
# (a hard link carries its node's: a, b, any). rd(mm) is what tar t logs
# for it: xe_of of XMETA's rdm (rx0) at the header's own path, size and
# kind, then its data. MREG/MDIR/MSYM/MFIFO/MDEV/MLINK: rd(wm(..)) is the
# model's Xe, for a path p not ending in '/' (hp) and (all but a symlink)
# 12 mode bits (meta_ok's first conjunct).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./rx0.bend as RX0
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ../../bend2-libs/u64/u64.bend as U64

type Mm is Data:
  Mm{h: Hd.Mh, d: List<&2, U32>}

# tar t's entry for a member as written
def rd(mm: Mm) -> Fs.Xe:
  match mm:
    case Mm{h, d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          Tar.xe_data(Tar.xe_of(RX0.rdm(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, path, sz, k)), d)

# the member tar c writes for the model's entry (p, k), node meta m
def wm(+p: String, k: Fs.EKind, m: Fs.Meta, +un: String, +gn: String, +a: U32, +b: U32) -> Mm:
  match k, m:
    case Fs.EReg{m2, +d}, Fs.Meta{+md, +t, +x, +u, +g}:
      Mm{Hd.Mh{p, 48, md, u, g, U64.from_nat(List.length(&2, U32, d)), t, x, un, gn, "", 0, 0}, d}
    case Fs.EDir{m2}, Fs.Meta{+md, +t, +x, +u, +g}:
      Mm{Hd.Mh{String.append(p, "/"), 53, md, u, g, U64.zero(), t, x, un, gn, "", 0, 0}, []}
    case Fs.ESym{m2, +tg}, Fs.Meta{+md, +t, +x, +u, +g}:
      Mm{Hd.Mh{p, 50, md, u, g, U64.zero(), t, x, un, gn, tg, 0, 0}, []}
    case Fs.EFifo{m2}, Fs.Meta{+md, +t, +x, +u, +g}:
      Mm{Hd.Mh{p, 54, md, u, g, U64.zero(), t, x, un, gn, "", 0, 0}, []}
    case Fs.EDev{m2, bk, +xx, +yy}, Fs.Meta{+md, +t, +x, +u, +g}:
      Mm{Hd.Mh{p, Hd.pick(bk, 52, 51), md, u, g, U64.zero(), t, x, un, gn, "", xx, yy}, []}
    case Fs.ELink{+q}, Fs.Meta{+md, +t, +x, +u, +g}:
      Mm{Hd.Mh{p, 49, md, u, g, U64.zero(), t, x, un, gn, q, a, b}, []}

# the model's entry with its owner names (M.xe with un, gn given)
def mx(+p: String, k: Fs.EKind, +un: String, +gn: String) -> Fs.Xe:
  Fs.Xe{Fs.Ent{p, M.kx(k, p, un, gn)}, un, gn}

# Paths
# -----

def SAPP(a: String, +s: String, +acc: String) -> {Ustar.srev(String.append(a, s), acc) == Ustar.srev(s, Ustar.srev(a, acc)) : String}:
  match a:
    case SNil{}:
      {==}
    case SCon{h, t}:
      SAPP(t, s, SCon{h, acc})

def SRR0(+p: String) -> {Ustar.srev(Ustar.srev(p, ""), "") == p : String}:
  Equal.trans(String, Ustar.srev(Ustar.srev(p, ""), ""), String.append(p, ""), p, T1.srr(p, "", ""), T1.sapp.nil(p))

# a path not ending in '/' comes back as it is
def PATH_N(+p: String, +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String}) -> {Ustar.srev(M.drop_sl(Ustar.srev(p, "")), "") == p : String}:
  %Equal.sym(String, M.drop_sl(Ustar.srev(p, "")), Ustar.srev(p, ""), hp) : {Ustar.srev(_, "") == p : String}
  SRR0(p)

# ... and so does a directory's, without its '/'
def PATH_D(+p: String, +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String}) -> {Ustar.srev(M.drop_sl(Ustar.srev(String.append(p, "/"), "")), "") == p : String}:
  %Equal.sym(String, Ustar.srev(String.append(p, "/"), ""), Ustar.srev("/", Ustar.srev(p, "")), SAPP(p, "/", "")) : {Ustar.srev(M.drop_sl(_), "") == p : String}
  PATH_N(p, hp)

# Entries
# -------

def XEQ(+P1: String, +P2: String, +K1: Fs.EKind, +K2: Fs.EKind, +un: String, +gn: String, +e1: {P1 == P2 : String}, +e2: {K1 == K2 : Fs.EKind}) -> {Fs.Xe{Fs.Ent{P1, K1}, un, gn} == Fs.Xe{Fs.Ent{P2, K2}, un, gn} : Fs.Xe}:
  %e1 : {Fs.Xe{Fs.Ent{P1, K1}, un, gn} == Fs.Xe{Fs.Ent{_, K2}, un, gn} : Fs.Xe}
  %e2 : {Fs.Xe{Fs.Ent{P1, K1}, un, gn} == Fs.Xe{Fs.Ent{P1, _}, un, gn} : Fs.Xe}
  {==}

# the read meta: 12 mode bits, nanoseconds when the header keeps them
def KM(N: Bool, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +hm: {U32.and(md, 4095) == md : U32}) -> {Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g} == M.zns(Fs.Meta{md, t, x, u, g}, N) : Fs.Meta}:
  match N:
    case True{}:
      %hm : {Fs.Meta{U32.and(md, 4095), t, x, u, g} == Fs.Meta{_, t, x, u, g} : Fs.Meta}
      {==}
    case False{}:
      %hm : {Fs.Meta{U32.and(md, 4095), t, 0, u, g} == Fs.Meta{_, t, 0, u, g} : Fs.Meta}
      {==}

# a symlink's: mode 0777 either way
def KS(N: Bool, +t: U64.U64, +x: U32, +u: U32, +g: U32) -> {Fs.Meta{511, t, Hd.pick(N, x, 0), u, g} == M.zns(Fs.Meta{511, t, x, u, g}, N) : Fs.Meta}:
  match N:
    case True{}:
      {==}
    case False{}:
      {==}

def MREG(+p: String, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +d: List<&2, U32>, +un: String, +gn: String, +a: U32, +b: U32,
    +hm: {U32.and(md, 4095) == md : U32}, +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String})
    -> {rd(wm(p, Fs.EReg{Fs.Meta{md, t, x, u, g}, d}, Fs.Meta{md, t, x, u, g}, un, gn, a, b)) == mx(p, Fs.EReg{Fs.Meta{md, t, x, u, g}, d}, un, gn) : Fs.Xe}:
  +N = M.needm(Hd.Mh{p, 48, md, u, g, U64.zero(), t, x, un, gn, "", 0, 0})
  XEQ(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), ""), p, Fs.EReg{Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, d}, Fs.EReg{M.zns(Fs.Meta{md, t, x, u, g}, N), d}, un, gn,
    PATH_N(p, hp), Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EReg{z, d}, Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, M.zns(Fs.Meta{md, t, x, u, g}, N), KM(N, md, t, x, u, g, hm)))

def MDIR(+p: String, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +un: String, +gn: String, +a: U32, +b: U32,
    +hm: {U32.and(md, 4095) == md : U32}, +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String})
    -> {rd(wm(p, Fs.EDir{Fs.Meta{md, t, x, u, g}}, Fs.Meta{md, t, x, u, g}, un, gn, a, b)) == mx(p, Fs.EDir{Fs.Meta{md, t, x, u, g}}, un, gn) : Fs.Xe}:
  +N = M.needm(Hd.Mh{String.append(p, "/"), 53, md, u, g, U64.zero(), t, x, un, gn, "", 0, 0})
  XEQ(Ustar.srev(M.drop_sl(Ustar.srev(String.append(p, "/"), "")), ""), p, Fs.EDir{Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}}, Fs.EDir{M.zns(Fs.Meta{md, t, x, u, g}, N)}, un, gn,
    PATH_D(p, hp), Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EDir{z}, Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, M.zns(Fs.Meta{md, t, x, u, g}, N), KM(N, md, t, x, u, g, hm)))

def MSYM(+p: String, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +tg: String, +un: String, +gn: String, +a: U32, +b: U32,
    +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String})
    -> {rd(wm(p, Fs.ESym{M.m_sym(Fs.Meta{md, t, x, u, g}), tg}, Fs.Meta{md, t, x, u, g}, un, gn, a, b)) == mx(p, Fs.ESym{M.m_sym(Fs.Meta{md, t, x, u, g}), tg}, un, gn) : Fs.Xe}:
  +N = M.needm(Hd.Mh{p, 50, 511, u, g, U64.zero(), t, x, un, gn, tg, 0, 0})
  XEQ(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), ""), p, Fs.ESym{Fs.Meta{511, t, Hd.pick(N, x, 0), u, g}, tg}, Fs.ESym{M.zns(Fs.Meta{511, t, x, u, g}, N), tg}, un, gn,
    PATH_N(p, hp), Equal.cong(Fs.Meta, Fs.EKind, z => Fs.ESym{z, tg}, Fs.Meta{511, t, Hd.pick(N, x, 0), u, g}, M.zns(Fs.Meta{511, t, x, u, g}, N), KS(N, t, x, u, g)))

def MFIFO(+p: String, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +un: String, +gn: String, +a: U32, +b: U32,
    +hm: {U32.and(md, 4095) == md : U32}, +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String})
    -> {rd(wm(p, Fs.EFifo{Fs.Meta{md, t, x, u, g}}, Fs.Meta{md, t, x, u, g}, un, gn, a, b)) == mx(p, Fs.EFifo{Fs.Meta{md, t, x, u, g}}, un, gn) : Fs.Xe}:
  +N = M.needm(Hd.Mh{p, 54, md, u, g, U64.zero(), t, x, un, gn, "", 0, 0})
  XEQ(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), ""), p, Fs.EFifo{Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}}, Fs.EFifo{M.zns(Fs.Meta{md, t, x, u, g}, N)}, un, gn,
    PATH_N(p, hp), Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EFifo{z}, Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, M.zns(Fs.Meta{md, t, x, u, g}, N), KM(N, md, t, x, u, g, hm)))

def MDEV(+p: String, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, bk: Bool, +xx: U32, +yy: U32, +un: String, +gn: String, +a: U32, +b: U32,
    +hm: {U32.and(md, 4095) == md : U32}, +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String})
    -> {rd(wm(p, Fs.EDev{Fs.Meta{md, t, x, u, g}, bk, xx, yy}, Fs.Meta{md, t, x, u, g}, un, gn, a, b)) == mx(p, Fs.EDev{Fs.Meta{md, t, x, u, g}, bk, xx, yy}, un, gn) : Fs.Xe}:
  match bk:
    case True{}:
      +N = M.needm(Hd.Mh{p, 52, md, u, g, U64.zero(), t, x, un, gn, "", xx, yy})
      XEQ(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), ""), p, Fs.EDev{Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, True{}, xx, yy}, Fs.EDev{M.zns(Fs.Meta{md, t, x, u, g}, N), True{}, xx, yy}, un, gn,
        PATH_N(p, hp), Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EDev{z, True{}, xx, yy}, Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, M.zns(Fs.Meta{md, t, x, u, g}, N), KM(N, md, t, x, u, g, hm)))
    case False{}:
      +N = M.needm(Hd.Mh{p, 51, md, u, g, U64.zero(), t, x, un, gn, "", xx, yy})
      XEQ(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), ""), p, Fs.EDev{Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, False{}, xx, yy}, Fs.EDev{M.zns(Fs.Meta{md, t, x, u, g}, N), False{}, xx, yy}, un, gn,
        PATH_N(p, hp), Equal.cong(Fs.Meta, Fs.EKind, z => Fs.EDev{z, False{}, xx, yy}, Fs.Meta{U32.and(md, 4095), t, Hd.pick(N, x, 0), u, g}, M.zns(Fs.Meta{md, t, x, u, g}, N), KM(N, md, t, x, u, g, hm)))

def MLINK(+p: String, +md: U32, +t: U64.U64, +x: U32, +u: U32, +g: U32, +q: String, +un: String, +gn: String, +a: U32, +b: U32,
    +hp: {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String})
    -> {rd(wm(p, Fs.ELink{q}, Fs.Meta{md, t, x, u, g}, un, gn, a, b)) == mx(p, Fs.ELink{q}, un, gn) : Fs.Xe}:
  XEQ(Ustar.srev(M.drop_sl(Ustar.srev(p, "")), ""), p, Fs.ELink{q}, Fs.ELink{q}, un, gn, PATH_N(p, hp), {==})
