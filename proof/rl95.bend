# bridge-real, layer 95 (bridge-real 30): the per-member facts and costs
# the HYPSF dispatch (rl96) needs that are not member-list facts.
#   HTCM(h49's fields, mok, W, tm: tame_e(rd(Mm{h49, []}), W)) :
#     cname_ok(slast(comps link)) -- rl105's htc. tame gives clean(link) ==
#     Some (tm_lk is False on None), so ke0 cok(link) (ke8 COKC); mok gives
#     str_ok(link); then rl93's route (SAL / SP / NDS / SLS / CNO). So the
#     target's last name is always a good name when the member step runs.
#   MSF49D / PRS49D: rl105 MSF49 / PRS49 without htc (derived per state).
#   HNUL(s, str_ok s) : has_nul(s) == False (the symlink's hnul from mok).
#   MSFW: an RL79.MSF at cost c is one at any c2 >= c.
#   cx(P, U, path, link, sz) = cr(P, Fk49(U, path, link), G53(U, comps path),
#     sz): one cost for every kind; LE6 (FIFO, devices, symlink), LE4
#     (directory), LE49 (hard link), LE48 (regular): each kind's cost <= cx.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm6.bend as F6
import ./fsm39.bend as F39
import ./rx0.bend as RX0
import ./rl13.bend as RL13
import ./rl14.bend as RL14
import ./rl16.bend as RL16
import ./rl22.bend as RL22
import ./rl31.bend as RL31
import ./rl40.bend as RL40
import ./rl46.bend as RL46
import ./rl53.bend as RL53
import ./rl58.bend as RL58
import ./rl70.bend as RL70
import ./rl77.bend as RL77
import ./rl79.bend as RL79
import ./rl90.bend as RL90
import ./rl93.bend as RL93
import ./rl100.bend as RL100
import ./rl105.bend as RL105
import ./rp7.bend as RP7
import ./ke8.bend as KE8
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ../small.bend as SM
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# The link target's last name (rl105's htc)
# -----------------------------------------

# str_ok(link) out of RX0.mok
def MSL(+path: String, +k: U32, +mode: U32, +uid: U32, +gid: U32, +sz: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +h: {RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}) -> {M.str_ok(link) == True{} : Bool}:
  +a = Bool.and(M.str_ok(link), M.str_ok(uname))
  +b = Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))
  +c = Bool.and(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)))
  +A = Bool.and(Bool.and(a, b), c)
  Arr.BP.and.l(M.str_ok(link), M.str_ok(uname), Arr.BP.and.l(a, b, Arr.BP.and.l(Bool.and(a, b), c, Arr.BP.and.l(A, U32.is_eq(U32.and(mode, 4095), mode), h))))

# a cleaned link with good bytes: its last component is a good name
def HTC.c(m: Maybe<&2, List<&2, String>>, +link: String, +cs: List<&2, String>, +W: Fs.World,
    +em: {M.clean(link) == m : Maybe<&2, List<&2, String>>}, +hs: {M.str_ok(link) == True{} : Bool}, +h: {F39.tm_lk(m, cs, W) == True{} : Bool})
    -> {M.cname_ok(M.slast(Tar.comps(link))) == True{} : Bool}:
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft({M.cname_ok(M.slast(Tar.comps(link))) == True{} : Bool}, h)
    case Some{+tcs}:
      +L = M.no_dots(M.comps(link))
      %Equal.sym(List<&2, String>, Tar.comps(link), L, RL16.COMPS_EQ(link)) : {M.cname_ok(M.slast(_)) == True{} : Bool}
      RL93.CNO(M.slast(L), RL93.SAL(L, KE8.COKC(link, tcs, em)), RL93.SLS(L, RL93.NDS(M.comps(link), RL93.SP(link, "", [], hs, {==}, {==}))))

def HTCM.t(+link: String, +p: String, +W: Fs.World, +hs: {M.str_ok(link) == True{} : Bool}, t: RL22.TUS(p, Fs.ELink{link}, W))
    -> {M.cname_ok(M.slast(Tar.comps(link))) == True{} : Bool}:
  match t:
    case (+cs, t1):
      match t1:
        case (e, t2):
          match t2:
            case (+e2, tds):
              HTC.c(M.clean(link), link, cs, W, {==}, hs, e2)

def HTCM(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +mok: {RX0.mok(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}, +W: Fs.World,
    +tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), W) == True{} : Bool})
    -> {M.cname_ok(M.slast(Tar.comps(link))) == True{} : Bool}:
  HTCM.t(link, Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""), W, MSL(path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min, mok),
    RL22.TU(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), ""), Fs.ELink{link}, uname, gname, W, tm))

# applying a step / a frame fact (a Pi value is not Data: no let)
def MSFA(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +U: Nat, +F0: RL79.Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    s: RL79.MSF(m, t, z, c, U, F0, inp, out, th),
    +q: RL53.Lx, +X: M.Xs, i: RL53.INV(q, inp, CE2.plain(Con{m, t}, z), X), +tm: {F39.tame_e(CE1.rd(m), F6.xw(X)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), Nat.add(SM.x_one(CE1.rd(m)), RL53.dresX(X))), U) == True{} : Bool},
    +hf: {Nat.is_lt(c, RL53.qlw(q)) == True{} : Bool}, +hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr}) -> RL53.MST(m, t, z, c, q, X, inp, out, th):
  s(q, X, i, tm, fb, hf, hw)

def PRSA(+m: CE1.Mm, p: RL79.PRS(m), +X: M.Xs, +tm: {F39.tame_e(CE1.rd(m), F6.xw(X)) == True{} : Bool})
    -> {RL79.fr(F6.xw(M.x_ent(CE1.rd(m), X))) == RL79.fr(F6.xw(X)) : RL79.Fr}:
  p(X, tm)

# rl105's hard link step and frame fact, htc derived
def MSF49D.k(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +tl: List<&2, CE1.Mm>, +z: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +eU2: {U64.up(32n, 1n) == U : Nat}, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +N0: Nat, +eN: {1n+Lk.Bd(14n) == N0 : Nat}, +ok: {UT.h_okn(N0, Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}, +mok: {RX0.mok(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hm: {Tar.meta_kind(49) == False{} : Bool}, +hl0: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, +kb: {U32.is_eq(49, Ustar.bad_kind()) == False{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}, +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool},
    +F0: RL79.Fr, +hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>}, +hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>},
    +q: RL53.Lx, +X: M.Xs, i: RL53.INV(q, inp, CE2.plain(Con{CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}, tl}, z), X),
    +tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), Nat.add(SM.x_one(CE1.rd(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []})), RL53.dresX(X))), U) == True{} : Bool},
    +hf: {Nat.is_lt(RL77.cz(RP7.pc(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}), RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path)))), RL53.qlw(q)) == True{} : Bool},
    +hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr})
    -> RL53.MST(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}, tl, z, RL77.cz(RP7.pc(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}), RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path)))), q, X, inp, out, th):
  MSFA(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}, tl, z, RL77.cz(RP7.pc(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}), RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path)))), U, F0, inp, out, th,
    RL105.MSF49(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, tl, z, U, eU, eU2, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hI, h8,
      hcc, hcn, HTCM(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, mok, F6.xw(X), tm), F0, hu0, hg0), q, X, i, tm, fb, hf, hw)

def MSF49D(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +tl: List<&2, CE1.Mm>, +z: Nat, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +eU2: {U64.up(32n, 1n) == U : Nat}, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +N0: Nat, +eN: {1n+Lk.Bd(14n) == N0 : Nat}, +ok: {UT.h_okn(N0, Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool}, +mok: {RX0.mok(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hm: {Tar.meta_kind(49) == False{} : Bool}, +hl0: {U32.is_lt(65536, Ustar.slen(path, 0)) == False{} : Bool}, +kb: {U32.is_eq(49, Ustar.bad_kind()) == False{} : Bool},
    +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>},
    +hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}, +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool},
    +F0: RL79.Fr, +hu0: {M.acct_id(RL79.fr_us(F0), "") == None{} : Maybe<&2, U32>}, +hg0: {M.acct_id(RL79.fr_gs(F0), "") == None{} : Maybe<&2, U32>})
    -> RL79.MSF(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}, tl, z, RL77.cz(RP7.pc(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}), RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path)))), U, F0, inp, out, th):
  q => X => i => tm => fb => hf => hw =>
    MSF49D.k(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, tl, z, U, eU, eU2, inp, out, th, N0, eN, ok, mok, hm, hl0, kb, hI, h8, hcc, hcn, F0, hu0, hg0, q, X, i, tm, fb, hf, hw)

def PRS49D.k(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +mok: {RX0.mok(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}, +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool},
    +X: M.Xs, +tm: {F39.tame_e(CE1.rd(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), F6.xw(X)) == True{} : Bool})
    -> {RL79.fr(F6.xw(M.x_ent(CE1.rd(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}), X))) == RL79.fr(F6.xw(X)) : RL79.Fr}:
  PRSA(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}, RL105.PRS49(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, hcc, hcn, HTCM(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, mok, F6.xw(X), tm)), X, tm)

def PRS49D(+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +mok: {RX0.mok(Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}) == True{} : Bool},
    +hcc: {Tar.comps(Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")) == Tar.comps(path) : List<&2, String>}, +hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool})
    -> RL79.PRS(CE1.Mm{Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}, []}):
  X => tm => PRS49D.k(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, mok, hcc, hcn, X, tm)

# The symlink's hnul
# ------------------

def NZ(b: Bool, +x: U32, +e: {U32.is_eq(x, 0) == b : Bool}, +h: {U32.is_lt(0, x) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +ex = Nt.ueq(x, 0, e)
      +h2 = Equal.trans(Bool, U32.is_lt(0, 0), U32.is_lt(0, x), True{}, Equal.cong(U32, Bool, y => U32.is_lt(0, y), 0, x, Equal.sym(U32, x, 0, ex)), h)
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h2)

def HNUL(s: String, +h: {M.str_ok(s) == True{} : Bool}) -> {Tar.has_nul(s) == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +a = Bool.and(U32.is_lt(0, x), U32.is_lt(x, 256))
      +h0 = NZ(U32.is_eq(x, 0), x, {==}, Arr.BP.and.l(U32.is_lt(0, x), U32.is_lt(x, 256), Arr.BP.and.l(a, M.str_ok(t), h)))
      +ht = HNUL(t, Arr.BP.and.r(a, M.str_ok(t), h))
      %Equal.sym(Bool, U32.is_eq(x, 0), False{}, h0) : {Bool.or(_, Tar.has_nul(t)) == False{} : Bool}
      ht

# A larger cost
# -------------

def MSFW.r(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +c2: Nat, +q: RL53.Lx, +X: M.Xs, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hc: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, r: RL53.MST(m, t, z, c, q, X, inp, out, th)) -> RL53.MST(m, t, z, c2, q, X, inp, out, th):
  match r:
    case (+C, r1):
      match r1:
        case (+q2, r2):
          match r2:
            case (e, r3):
              match r3:
                case (i2, r4):
                  match r4:
                    case (fb2, +hl):
                      +R = Nat.add(RL53.qlw(q2), RL53.qfc(q))
                      (C, (q2, (e, (i2, (fb2, Nt.le.trans(Nat.add(RL53.qlw(q), RL53.qfc(q2)), Nat.add(c, R), Nat.add(c2, R), hl, Nt.add.le.l(c, c2, R, hc)))))))

def MSFW.k(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +c2: Nat, +U: Nat, +F0: RL79.Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hc: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, s: RL79.MSF(m, t, z, c, U, F0, inp, out, th),
    +q: RL53.Lx, +X: M.Xs, i: RL53.INV(q, inp, CE2.plain(Con{m, t}, z), X), +tm: {F39.tame_e(CE1.rd(m), F6.xw(X)) == True{} : Bool},
    +fb: {Nat.is_lt(Nat.add(RL53.qfl(q), Nat.add(SM.x_one(CE1.rd(m)), RL53.dresX(X))), U) == True{} : Bool},
    +hf: {Nat.is_lt(c2, RL53.qlw(q)) == True{} : Bool}, +hw: {RL79.fr(F6.xw(X)) == F0 : RL79.Fr}) -> RL53.MST(m, t, z, c2, q, X, inp, out, th):
  MSFW.r(m, t, z, c, c2, q, X, inp, out, th, hc, s(q, X, i, tm, fb, Nt.le.lt(c, c2, RL53.qlw(q), hc, hf), hw))

def MSFW(+m: CE1.Mm, +t: List<&2, CE1.Mm>, +z: Nat, +c: Nat, +c2: Nat, +U: Nat, +F0: RL79.Fr, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hc: {Nat.is_lt(c, 1n+c2) == True{} : Bool}, s: RL79.MSF(m, t, z, c, U, F0, inp, out, th)) -> RL79.MSF(m, t, z, c2, U, F0, inp, out, th):
  q => X => i => tm => fb => hf => hw => MSFW.k(m, t, z, c, c2, U, F0, inp, out, th, hc, s, q, X, i, tm, fb, hf, hw)

# One cost for every kind
# -----------------------

def cx(+P: Nat, +U: Nat, +path: String, +link: String, +sz: U64.U64) -> Nat:
  RL100.cr(P, RL100.Fk49(U, path, link), RL90.G53(U, Tar.comps(path)), sz)

# p <= pf(l, p), p <= pt(t, p), p <= pf2(k, p)
def PFG(l: List<&2, String>, +p: Nat) -> {Nat.is_lt(p, 1n+RL13.pf(l, p)) == True{} : Bool}:
  match l:
    case Nil{}:
      Nt.le.refl(p)
    case Con{c, +t}:
      Nt.le.trans(p, RL13.pf(t, p), Nat.add(2n, RL13.pf(t, p)), PFG(t, p), Nt.le.addl(2n, RL13.pf(t, p)))

def PTG(l: List<&2, U32>, +p: Nat) -> {Nat.is_lt(p, 1n+RL14.pt(l, p)) == True{} : Bool}:
  match l:
    case Nil{}:
      Nt.le.refl(p)
    case Con{c, +t}:
      Nt.le.trans(p, RL14.pt(t, p), Nat.add(2n, RL14.pt(t, p)), PTG(t, p), Nt.le.addl(2n, RL14.pt(t, p)))

def PF2G(k: Nat, +p: Nat) -> {Nat.is_lt(p, 1n+RL13.pf2(k, p)) == True{} : Bool}:
  match k:
    case 0n:
      Nt.le.refl(p)
    case 1n+(+j):
      Nt.le.trans(p, RL13.pf2(j, p), Nat.add(2n, RL13.pf2(j, p)), PF2G(j, p), Nt.le.addl(2n, RL13.pf2(j, p)))

# 6 <= L49(link)
def L6(+link: String) -> {Nat.is_lt((6n + 0n : Nat), 1n+RL100.L49(link)) == True{} : Bool}:
  +Li = Tar.ini(Tar.comps(link))
  +T = RL14.pt(RL14.tpush(Li, [], 0n), (4n + 0n : Nat))
  +Xv = (2n + T : Nat)
  +a = Nt.add.le.r(2n, (4n + 0n : Nat), T, PTG(RL14.tpush(Li, [], 0n), (4n + 0n : Nat)))
  Nt.le.trans((6n + 0n : Nat), Xv, RL100.L49(link), a,
    Nt.le.trans(Xv, RL13.pf(Li, Xv), Nat.add(2n, RL13.pf(Li, Xv)), PFG(Li, Xv), Nt.le.addl(2n, RL13.pf(Li, Xv))))

def L4(+link: String) -> {Nat.is_lt((4n + 0n : Nat), 1n+RL100.L49(link)) == True{} : Bool}:
  Nt.le.trans((4n + 0n : Nat), (6n + 0n : Nat), RL100.L49(link), {==}, L6(link))

# the fs layer's bound grows with its inner fuel
def FKM(+U: Nat, +path: String, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), a)))), 1n+Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), b))))) == True{} : Bool}:
  +P = Tar.ini(Tar.comps(path))
  Nt.add.le.r(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(P, a))), Nat.add(2n, RL13.pf2(U, RL13.pf(P, b))),
    Nt.add.le.r(2n, RL13.pf2(U, RL13.pf(P, a)), RL13.pf2(U, RL13.pf(P, b)), RL31.PF2_MP(U, RL13.pf(P, a), RL13.pf(P, b), RL31.PF_MP(P, a, b, h))))

# fcq(U, ini cs) <= G53(U, cs)
def GLE(+U: Nat, +cs: List<&2, String>) -> {Nat.is_lt(RL70.fcq(U, Tar.ini(cs)), 1n+RL90.G53(U, cs)) == True{} : Bool}:
  +F1 = RL70.fcq(U, Tar.ini(cs))
  +S = Nat.add(F1, RL70.fcq(U, cs))
  +Q = Nat.add((4n + 0n : Nat), S)
  Nt.le.trans(F1, S, RL90.G53(U, cs), Nt.le.addr(F1, RL70.fcq(U, cs)),
    Nt.le.trans(S, Q, RL90.G53(U, cs), Nt.le.addl((4n + 0n : Nat), S),
      Nt.le.trans(Q, RL13.pf(cs, Q), RL90.G53(U, cs), PFG(cs, Q), PF2G(RL13.npl(Tar.ini(cs), U), RL13.pf(cs, Q)))))

def CZM(+P: Nat, +Fk: Nat, +G: Nat, +Fk2: Nat, +G2: Nat, +h1: {Nat.is_lt(Fk, 1n+Fk2) == True{} : Bool}, +h2: {Nat.is_lt(G, 1n+G2) == True{} : Bool})
    -> {Nat.is_lt(RL77.cz(P, Fk, G), 1n+RL77.cz(P, Fk2, G2)) == True{} : Bool}:
  Nt.add.le.r(4n+(3n+P), Nat.add(Fk, Nat.add(3n, G)), Nat.add(Fk2, Nat.add(3n, G2)),
    Nt.add.le(Fk, Nat.add(3n, G), Fk2, Nat.add(3n, G2), h1, Nt.add.le.r(3n, G, G2, h2)))

def CRZ(+P: Nat, +Fk: Nat, +G: Nat, +Fk2: Nat, +G2: Nat, +s: U64.U64, +h1: {Nat.is_lt(Fk, 1n+Fk2) == True{} : Bool}, +h2: {Nat.is_lt(G, 1n+G2) == True{} : Bool})
    -> {Nat.is_lt(RL77.cz(P, Fk, G), 1n+RL100.cr(P, Fk2, G2, s)) == True{} : Bool}:
  Nt.le.trans(RL77.cz(P, Fk, G), RL77.cz(P, Fk2, G2), RL100.cr(P, Fk2, G2, s), CZM(P, Fk, G, Fk2, G2, h1, h2),
    Nt.le.addr(RL77.cz(P, Fk2, G2), (2n + RL46.k5(RL58.kd(s)) : Nat)))

def CRM(+P: Nat, +Fk: Nat, +G: Nat, +Fk2: Nat, +G2: Nat, +s: U64.U64, +h1: {Nat.is_lt(Fk, 1n+Fk2) == True{} : Bool}, +h2: {Nat.is_lt(G, 1n+G2) == True{} : Bool})
    -> {Nat.is_lt(RL100.cr(P, Fk, G, s), 1n+RL100.cr(P, Fk2, G2, s)) == True{} : Bool}:
  Nt.add.le.l(RL77.cz(P, Fk, G), RL77.cz(P, Fk2, G2), (2n + RL46.k5(RL58.kd(s)) : Nat), CZM(P, Fk, G, Fk2, G2, h1, h2))

# FIFO, devices, symlink (inner fuel 6, G = fcq)
def LE6(+P: Nat, +U: Nat, +path: String, +link: String)
    -> {Nat.is_lt(RL77.cz(P, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat))))), RL70.fcq(U, Tar.ini(Tar.comps(path)))), 1n+cx(P, U, path, link, U64.zero())) == True{} : Bool}:
  CRZ(P, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat))))), RL70.fcq(U, Tar.ini(Tar.comps(path))),
    RL100.Fk49(U, path, link), RL90.G53(U, Tar.comps(path)), U64.zero(), FKM(U, path, (6n + 0n : Nat), RL100.L49(link), L6(link)), GLE(U, Tar.comps(path)))

# directory (inner fuel 4, G53)
def LE4(+P: Nat, +U: Nat, +path: String, +link: String)
    -> {Nat.is_lt(RL77.cz(P, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (4n + 0n : Nat))))), RL90.G53(U, Tar.comps(path))), 1n+cx(P, U, path, link, U64.zero())) == True{} : Bool}:
  CRZ(P, Nat.add(2n, Nat.add(2n, RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (4n + 0n : Nat))))), RL90.G53(U, Tar.comps(path)),
    RL100.Fk49(U, path, link), RL90.G53(U, Tar.comps(path)), U64.zero(), FKM(U, path, (4n + 0n : Nat), RL100.L49(link), L4(link)), Nt.le.refl(RL90.G53(U, Tar.comps(path))))

# hard link
def LE49(+P: Nat, +U: Nat, +path: String, +link: String)
    -> {Nat.is_lt(RL77.cz(P, RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path)))), 1n+cx(P, U, path, link, U64.zero())) == True{} : Bool}:
  CRZ(P, RL100.Fk49(U, path, link), RL70.fcq(U, Tar.ini(Tar.comps(path))), RL100.Fk49(U, path, link), RL90.G53(U, Tar.comps(path)), U64.zero(),
    Nt.le.refl(RL100.Fk49(U, path, link)), GLE(U, Tar.comps(path)))

# regular
def LE48(+P: Nat, +U: Nat, +path: String, +link: String, +sz: U64.U64)
    -> {Nat.is_lt(RL100.cr(P, RL100.Fk48(U, path), RL70.fcq(U, Tar.ini(Tar.comps(path))), sz), 1n+cx(P, U, path, link, sz)) == True{} : Bool}:
  CRM(P, RL100.Fk48(U, path), RL70.fcq(U, Tar.ini(Tar.comps(path))), RL100.Fk49(U, path, link), RL90.G53(U, Tar.comps(path)), sz,
    FKM(U, path, (4n + 0n : Nat), RL100.L49(link), L4(link)), GLE(U, Tar.comps(path)))

# the members' costs
def cmx(m: CE1.Mm, +U: Nat) -> Nat:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          cx(RP7.pc(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), U, path, link, sz)

def csx(ms: List<&2, CE1.Mm>, +U: Nat) -> List<&2, Nat>:
  match ms:
    case Nil{}:
      []
    case Con{m, t}:
      Con{cmx(m, U), csx(t, U)}
