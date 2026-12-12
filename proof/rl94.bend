# bridge-real, layer 94 (bridge-real 26): the facts every member step's
# premises share, from tar_real's own hypotheses (rt_ok, msok, er).
#   XDQ: a written member's entry (xe_data) is good iff its header's is.
#   MPOK(path.., d, xq(rd m)) : pok of the entry's path (trailing '/'
#     dropped); MHCC / MHCN: the step's hcc and hcn (rl93 HCC / HCNM).
#   HD(ms, allx(rdall ms)): the head member's entry good, and the rest.
#   HU0 / HG0(w, roots, rt_ok): no account of the cleared world is named ""
#     (rl64 AE on ids_ok, CLU / CLG: clear keeps users and groups).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./ke8.bend as KE8
import ./ce1.bend as CE1
import ./rx0.bend as RX0
import ./ce2.bend as CE2
import ./rl64.bend as RL64
import ./rl79.bend as RL79
import ./rl83.bend as RL83
import ./rl93.bend as RL93

def XDQ(x: Fs.Xe, +bs: List<&2, U32>, +h: {KE8.xq(Tar.xe_data(x, bs)) == True{} : Bool}) -> {KE8.xq(x) == True{} : Bool}:
  match x:
    case Fs.Xe{e, +u, +g}:
      match e:
        case Fs.Ent{+p, k}:
          match k:
            case Fs.EReg{+m, +d}:
              h
            case Fs.EDir{+m}:
              h
            case Fs.ESym{+m, +t}:
              h
            case Fs.EFifo{+m}:
              h
            case Fs.EDev{+m, +b, +x1, +y1}:
              h
            case Fs.ELink{+q}:
              h

def xpath(x: Fs.Xe) -> String:
  match x:
    case Fs.Xe{e, u, g}:
      match e:
        case Fs.Ent{p, k}:
          p

def XPK(x: Fs.Xe, +h: {KE8.xq(x) == True{} : Bool}) -> {KE8.pok(xpath(x)) == True{} : Bool}:
  match x:
    case Fs.Xe{e, +u, +g}:
      match e:
        case Fs.Ent{+p, +k}:
          Arr.BP.and.l(KE8.pok(p), KE8.kq(k), h)

def MPOK(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {KE8.xq(CE1.rd(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d})) == True{} : Bool})
    -> {KE8.pok(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == True{} : Bool}:
  XPK(Tar.xe_of(RX0.rdm(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, path, sz, k)), XDQ(Tar.xe_of(RX0.rdm(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, path, sz, k)), d, h))

def MHCC(+path: String) -> {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}:
  RL93.HCC(path)

def MHCN(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +d: List<&2, U32>,
    +h: {KE8.xq(CE1.rd(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d})) == True{} : Bool})
    -> {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool}:
  RL93.HCNM(path, MPOK(path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, h))

def HD(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +h: {KE8.allx(CE2.rdall(Con{m, t})) == True{} : Bool})
    -> Sigma<&1, &1, {KE8.xq(CE1.rd(m)) == True{} : Bool}, a => {KE8.allx(CE2.rdall(t)) == True{} : Bool}>:
  (Arr.BP.and.l(KE8.xq(CE1.rd(m)), KE8.allx(CE2.rdall(t)), h), Arr.BP.and.r(KE8.xq(CE1.rd(m)), KE8.allx(CE2.rdall(t)), h))

def IDS.p(+w: Fs.World, s: Sigma<&1, &1, {RL64.CWD(w) == True{} : Bool}, a => {M.ids_ok(w) == True{} : Bool}>) -> {M.ids_ok(w) == True{} : Bool}:
  match s:
    case (+a, +b):
      b

def IDS(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}) -> {M.ids_ok(w) == True{} : Bool}:
  IDS.p(w, RL64.RT_FS(w, roots, ok))

def HU0(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}) -> {M.acct_id(RL79.fr_us(RL83.F0W(w, roots)), "") == None{} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.users(M.clear_go(roots, w)), ""), M.acct_id(Fs.users(w), ""), None{},
    Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, us => M.acct_id(us, ""), Fs.users(M.clear_go(roots, w)), Fs.users(w), RL64.CLU(roots, w)),
    RL64.AE(Fs.users(w), Arr.BP.and.l(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), IDS(w, roots, ok))))

def HG0(+w: Fs.World, +roots: List<&2, String>, +ok: {M.rt_ok(w, roots) == True{} : Bool}) -> {M.acct_id(RL79.fr_gs(RL83.F0W(w, roots)), "") == None{} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, M.acct_id(Fs.groups(M.clear_go(roots, w)), ""), M.acct_id(Fs.groups(w), ""), None{},
    Equal.cong(List<&2, Fs.Acct>, Maybe<&2, U32>, us => M.acct_id(us, ""), Fs.groups(M.clear_go(roots, w)), Fs.groups(w), RL64.CLG(roots, w)),
    RL64.AE(Fs.groups(w), Arr.BP.and.r(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), IDS(w, roots, ok))))
