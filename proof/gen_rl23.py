# gen_rl23.py 23 > proof/rl23.bend, gen_rl23.py 24 > proof/rl24.bend:
# MEM, one tame member answered by the model, per kind (rl24), and its
# common parts (rl23). Long parameter lists repeat: generated (tokens
# @NAME@ expand from T, repeatedly).
import re, sys

T = {}
def hdr(k, uid, gid):
  return "path, %s, mode, %s, %s, size, mtime, nx, uname, gname, link, maj, min" % (k, uid, gid)
T["HDRP"] = "+path: String, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32"
T["HDRa"] = "path, mode, uid, gid, size, mtime, nx, uname, gname, link, maj, min"
T["XFU"] = "+defer: List<&2, Tar.Dm>, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cu: Tar.Ic, +cg: Tar.Ic, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>"
T["XFUa"] = "defer, bad, slash, at, kv, cu, cg, uw, gw, gk"
T["XFR"] = "+defer: List<&2, Tar.Dm>, +bad: Bool, +slash: Bool, +at: U32, +kv: List<&2, Tar.Kv>, +cun: String, +cuok: Bool, +cuid: U32, +cgn: String, +cgok: Bool, +cgid: U32, +uw: U32, +gw: U32, +gk: List<&2, Tar.Kv>"
T["XFRa"] = "defer, bad, slash, at, kv, cun, cuok, cuid, cgn, cgok, cgid, uw, gw, gk"
def xr(cu, cg, bad="bad"): return "%s, slash, at, kv, %s, %s, uw, gw, gk" % (bad, cu, cg)
def xs(stk, R, cu, cg, defer="defer", bad="bad"): return "RL7.xs_of(True{}, %s, %s, %s, %s)" % (stk, defer, R, xr(cu, cg, bad))
T["CU0R"] = "Tar.Ic{cun, cuok, cuid}"
T["CG0R"] = "Tar.Ic{cgn, cgok, cgid}"
T["BU1"] = 'String.eq(uname, "")'
T["BU2"] = "String.eq(uname, cun)"
T["MU"] = "M.acct_id(Fs.users(w), uname)"
T["BG1"] = 'String.eq(gname, "")'
T["BG2"] = "String.eq(gname, cgn)"
T["MG"] = "M.acct_id(Fs.groups(w), gname)"
T["UR"] = "M.own_id(M.acct_id(Fs.users(w), uname), uid)"
T["GR"] = "M.own_id(M.acct_id(Fs.groups(w), gname), gid)"
T["CU1R"] = "RL15.ou_c(@BU1@, @BU2@, uname, cun, cuok, cuid, @MU@)"
T["CG1R"] = "RL15.ou_c(@BG1@, @BG2@, gname, cgn, cgok, cgid, @MG@)"
T["P"] = "Tar.ini(cs)"
T["TODO"] = "RL19.ptodo(stk, Tar.ini(cs))"
T["K"] = "RL19.pk(stk, Tar.ini(cs))"
T["S3"] = "RL13.spush(@TODO@, RL13.sdrop(@K@, stk), M.flen(fds))"
T["Z"] = "U64.zero()"
T["NS"] = "Fs.nodes(w)"
T["CW"] = "Fs.cwd(w)"
T["DFRH"] = "+hd: {RL4.dfr(defer, dfs, @NS@, @CW@, M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool}"
T["NAMEH"] = ("+hp: {M.clean(pe) == Some{cs} : Maybe<&2, List<&2, String>>}, +htd: {F16.tres(M.sinit(cs), @NS@, @CW@) == Some{td} : Maybe<&2, Nat>},\n"
  "    +hdn: {M.nget(@NS@, td) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool}")
T["STKH"] = ("+hS: {RL4.stk_d(stk, fds, @NS@, @CW@) == Some{d0} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool},\n"
  "    +hb: {Nat.is_lt(RL13.npl(@TODO@, M.flen(fds)), U) == True{} : Bool}")
T["COMMON"] = ("+cs: List<&2, String>, +off: U32, +name: String, +stk: List<&2, Tar.Pd>, @XF@, "
  "+w: Fs.World, +fds: List<&2, M.Fd>, +fdsM: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +pe: String, @OWNP@"
  "+td: Nat, +d0: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},\n"
  "    @NAMEH@,\n    @STKH@,\n    @DFRH@, @ICH@")
T["COMMONa"] = "cs, off, name, stk, @XFa@, w, fds, fdsM, dfs, pe, @OWNa@td, d0, dm, dks, U, eU, hp, htd, hdn, hk, hcn, hS, hQ, hb, hd, @ICa@"
T["ICHU"] = "+hu: {RL4.ic_ok(cu, Fs.users(w)) == True{} : Bool}, +hg: {RL4.ic_ok(cg, Fs.groups(w)) == True{} : Bool}, +hr0: {M.is_root(w) == False{} : Bool}"
T["ICHUa"] = "hu, hg, hr0"
T["ICHR"] = ("+hu: {RL4.ic_ok(@CU0R@, Fs.users(w)) == True{} : Bool}, +hneu: {M.acct_id(Fs.users(w), \"\") == None{} : Maybe<&2, U32>},\n"
  "    +hg: {RL4.ic_ok(@CG0R@, Fs.groups(w)) == True{} : Bool}, +hneg: {M.acct_id(Fs.groups(w), \"\") == None{} : Maybe<&2, U32>}, +hr1: {M.is_root(w) == True{} : Bool}")
T["ICHRa"] = "hu, hneu, hg, hneg, hr1"

def ex(s):
  for _ in range(8):
    s2 = re.sub(r"@([A-Za-z0-9_]+)@", lambda m: T[m.group(1)], s)
    if s2 == s: break
    s = s2
  assert "@" not in s, s[:200]
  return s

def setmode(R):
  # tokens for one owner mode: U (non-root: the archive's ids, no lookup) or R (root: owner phase)
  if R:
    T.update(XF=T["XFR"], XFa=T["XFRa"], OWNP="", OWNa="", ICH=T["ICHR"], ICa=T["ICHRa"], RF="True{}",
      UID="@UR@", GID="@GR@", CU1="@CU1R@", CG1="@CG1R@", U0="uid", G0="gid", UN="uname", GN="gname",
      X0=xs("stk", "True{}", "@CU0R@", "@CG0R@"), X2=xs("stk", "True{}", "@CU1R@", "@CG1R@"),
      HRF="hr1", ICU2="RL15.OU_IC(@BU1@, @BU2@, @MU@, uname, cun, cuok, cuid, Fs.users(w), {==}, hu)",
      ICG2="RL15.OU_IC(@BG1@, @BG2@, @MG@, gname, cgn, cgok, cgid, Fs.groups(w), {==}, hg)")
  else:
    T.update(XF=T["XFU"], XFa=T["XFUa"], OWNP="+u0: U32, +g0: U32, +un: String, +gn: String, ", OWNa="u0, g0, un, gn, ", ICH=T["ICHU"], ICa=T["ICHUa"], RF="False{}",
      UID="uid", GID="gid", CU1="cu", CG1="cg", U0="u0", G0="g0", UN="un", GN="gn",
      X0=xs("stk", "False{}", "cu", "cg"), X2=xs("stk", "False{}", "cu", "cg"),
      HRF="RL23.b_not(M.is_root(w), hr0)", ICU2="hu", ICG2="hg")
  T["X3"] = xs("@S3@", "@RF@", "@CU1@", "@CG1@")
  T["XFr1"] = xr("@CU1@", "@CG1@")

def mcp(k, uid, gid): return "Tar.mc_plan(RL7.mh_k(%s), cs, @P@, Tar.lst(cs), off, False{}, name, stk, @Z@, @Z@)" % hdr(k, uid, gid)
def mcm(k, uid, gid, todo, pops): return "Tar.Mc{RL7.mh_k(%s), %s, Tar.lst(cs), cs, %s, off, False{}, name, @Z@, @Z@}" % (hdr(k, uid, gid), todo, pops)
def pick(F, a, b, mc, x): return "RL7.fxr(%s, RL7.FzX{Tar.x_pick(%s, %s, False{}, %s, %s), M.Ps{w, fds}})" % (F, a, b, mc, x)
def go(F, mc, x, fds="fds"): return "RL7.fxr(%s, RL7.FzX{Tar.x_go(%s, %s), M.Ps{w, %s}})" % (F, mc, x, fds)
T["FRR"] = "Nat.add(RL15.ou_f(@BU1@, @BU2@), Nat.add(RL15.ou_f(@BG1@, @BG2@), F))"

o = []
a = lambda s: o.append(ex(s))
which = sys.argv[1] if len(sys.argv) > 1 else "23"

if which == "23":
  a('''# GENERATED by proof/gen_rl23.py (python3 proof/gen_rl23.py 23 > proof/rl23.bend)
# bridge-real, layer 23: the parts of MEM (rl24) common to every kind.
#   RX_POST: RX (rl4) after a member whose world change only adds (nodes
#     grow, cwd/euid/accounts kept), given the new stack valid on the same
#     directory below flen(fds2) and the deferred lists related in the new
#     nodes.
#   PRE_U: a member's start as non-root: x_pick's checks pass (rl22
#     CS_LNIL / CS_HASDD), x_own -> x_udev (not a device) -> x_go on the
#     member's plan; no request.
#   PRE_R: the same as root: x_own -> the owner phase (rl15 OU, OG) -> x_go,
#     the header's ids now fs_apply's x_uid / x_gid (UH, GH), the caches
#     ou_c (ok: OU_IC).
#   DMNEW: a directory member's new deferred entry (rl12 dm_new) relates
#     to fs_apply's Df: same components, mode and times, as root the ids,
#     device {0, 1}, inode the new node (rl21 TRES_MK, IL).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm4.bend as F4
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl12.bend as RL12
import ./rl13.bend as RL13
import ./rl15.bend as RL15
import ./rl17.bend as RL17
import ./rl19.bend as RL19
import ./rl21.bend as RL21
import ./rl22.bend as RL22
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# RX after an adding member
# -------------------------

def RX_POST(+S: List<&2, Tar.Pd>, @XFU@, +R: Bool, +w: Fs.World, +W: Fs.World, +fds2: List<&2, M.Fd>, +X: M.Xs, +dfs: List<&2, M.Df>, +td: Nat,
    hx: F6.XR(X, W, dfs),
    +hgr: {F11.grows(@NS@, Fs.nodes(W)) == True{} : Bool}, +hcw: {Fs.cwd(W) == @CW@ : Nat}, +hro: {M.is_root(W) == M.is_root(w) : Bool},
    +hus: {Fs.users(W) == Fs.users(w) : List<&2, Fs.Acct>}, +hgs: {Fs.groups(W) == Fs.groups(w) : List<&2, Fs.Acct>},
    +hr: {RL4.b_eq(R, M.is_root(w)) == True{} : Bool}, +hs: {RL4.stk_d(S, fds2, @NS@, @CW@) == Some{td} : Maybe<&2, Nat>}, +hq: {RL4.sdec(S, M.flen(fds2)) == True{} : Bool},
    +hd: {RL4.dfr(defer, dfs, Fs.nodes(W), @CW@, M.is_root(w), Fs.users(w), Fs.groups(w)) == True{} : Bool}, +hu: {RL4.ic_ok(cu, Fs.users(w)) == True{} : Bool}, +hg: {RL4.ic_ok(cg, Fs.groups(w)) == True{} : Bool})
    -> RL4.RX(RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), M.Ps{W, fds2}, X):
  match hx:
    case (+hw, +hdf):
      +NW = Fs.nodes(W)
      +ha = Equal.trans(Bool, RL4.b_eq(R, M.is_root(W)), RL4.b_eq(R, M.is_root(w)), True{}, Equal.cong(Bool, Bool, z => RL4.b_eq(R, z), M.is_root(W), M.is_root(w), hro), hr)
      +es = Equal.trans(Maybe<&2, Nat>, RL4.stk_d(S, fds2, NW, Fs.cwd(W)), RL4.stk_d(S, fds2, NW, @CW@), Some{td},
        Equal.cong(Nat, Maybe<&2, Nat>, z => RL4.stk_d(S, fds2, NW, z), Fs.cwd(W), @CW@, hcw),
        RL21.STK_GROW(S, fds2, @NS@, NW, @CW@, td, hgr, hs))
      +hs2 = Equal.cong(Maybe<&2, Nat>, Bool, z => Maybe.is_some(&2, Nat, z), RL4.stk_d(S, fds2, NW, Fs.cwd(W)), Some{td}, es)
      +D0 = RL4.dfr(defer, F6.xdf(X), NW, Fs.cwd(W), M.is_root(W), Fs.users(W), Fs.groups(W))
      +D1 = RL4.dfr(defer, dfs, NW, Fs.cwd(W), M.is_root(W), Fs.users(W), Fs.groups(W))
      +D2 = RL4.dfr(defer, dfs, NW, @CW@, M.is_root(W), Fs.users(W), Fs.groups(W))
      +D3 = RL4.dfr(defer, dfs, NW, @CW@, M.is_root(w), Fs.users(W), Fs.groups(W))
      +D4 = RL4.dfr(defer, dfs, NW, @CW@, M.is_root(w), Fs.users(w), Fs.groups(W))
      +D5 = RL4.dfr(defer, dfs, NW, @CW@, M.is_root(w), Fs.users(w), Fs.groups(w))
      +hd2 = Equal.trans(Bool, D0, D1, True{}, Equal.cong(List<&2, M.Df>, Bool, z => RL4.dfr(defer, z, NW, Fs.cwd(W), M.is_root(W), Fs.users(W), Fs.groups(W)), F6.xdf(X), dfs, hdf),
        Equal.trans(Bool, D1, D2, True{}, Equal.cong(Nat, Bool, z => RL4.dfr(defer, dfs, NW, z, M.is_root(W), Fs.users(W), Fs.groups(W)), Fs.cwd(W), @CW@, hcw),
        Equal.trans(Bool, D2, D3, True{}, Equal.cong(Bool, Bool, z => RL4.dfr(defer, dfs, NW, @CW@, z, Fs.users(W), Fs.groups(W)), M.is_root(W), M.is_root(w), hro),
        Equal.trans(Bool, D3, D4, True{}, Equal.cong(List<&2, Fs.Acct>, Bool, z => RL4.dfr(defer, dfs, NW, @CW@, M.is_root(w), z, Fs.groups(W)), Fs.users(W), Fs.users(w), hus),
        Equal.trans(Bool, D4, D5, True{}, Equal.cong(List<&2, Fs.Acct>, Bool, z => RL4.dfr(defer, dfs, NW, @CW@, M.is_root(w), Fs.users(w), z), Fs.groups(W), Fs.groups(w), hgs), hd)))))
      +hu2 = Equal.trans(Bool, RL4.ic_ok(cu, Fs.users(W)), RL4.ic_ok(cu, Fs.users(w)), True{}, Equal.cong(List<&2, Fs.Acct>, Bool, z => RL4.ic_ok(cu, z), Fs.users(W), Fs.users(w), hus), hu)
      +hg2 = Equal.trans(Bool, RL4.ic_ok(cg, Fs.groups(W)), RL4.ic_ok(cg, Fs.groups(w)), True{}, Equal.cong(List<&2, Fs.Acct>, Bool, z => RL4.ic_ok(cg, z), Fs.groups(W), Fs.groups(w), hgs), hg)
      +A = Bool.and(True{}, RL4.b_eq(R, M.is_root(W)))
      +B1 = Bool.and(Maybe.is_some(&2, Nat, RL4.stk_d(S, fds2, NW, Fs.cwd(W))), RL4.sdec(S, M.flen(fds2)))
      +B = Bool.and(B1, D0)
      +C = Bool.and(RL4.ic_ok(cu, Fs.users(W)), RL4.ic_ok(cg, Fs.groups(W)))
      +hA = F11.ANDT(True{}, RL4.b_eq(R, M.is_root(W)), {==}, ha)
      +hB = F11.ANDT(B1, D0, F11.ANDT(Maybe.is_some(&2, Nat, RL4.stk_d(S, fds2, NW, Fs.cwd(W))), RL4.sdec(S, M.flen(fds2)), hs2, hq), hd2)
      +hC = F11.ANDT(RL4.ic_ok(cu, Fs.users(W)), RL4.ic_ok(cg, Fs.groups(W)), hu2, hg2)
      (Equal.sym(Fs.World, F6.xw(X), W, hw), F11.ANDT(Bool.and(A, B), C, F11.ANDT(A, B, hA, hB), hC))

# Small facts
# -----------

def b_not(b: Bool, +h: {b == False{} : Bool}) -> {RL4.b_eq(False{}, b) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(z), b, False{}, h)

def LST_K(+cs: List<&2, String>, +dks: List<&2, Fs.Kid>, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}) -> {M.kfind(dks, Tar.lst(cs)) == None{} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, M.kfind(dks, Tar.lst(cs)), M.kfind(dks, M.slast(cs)), None{}, Equal.cong(String, Maybe<&2, Nat>, z => M.kfind(dks, z), Tar.lst(cs), M.slast(cs), RL17.LST_EQ(cs)), hk)

def LST_C(+cs: List<&2, String>, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool}) -> {M.cname_ok(Tar.lst(cs)) == True{} : Bool}:
  Equal.trans(Bool, M.cname_ok(Tar.lst(cs)), M.cname_ok(M.slast(cs)), True{}, Equal.cong(String, Bool, z => M.cname_ok(z), Tar.lst(cs), M.slast(cs), RL17.LST_EQ(cs)), hcn)

def INI_P(+cs: List<&2, String>, +ns: List<&2, Fs.Node>, +cw: Nat, +td: Nat, +htd: {F16.tres(M.sinit(cs), ns, cw) == Some{td} : Maybe<&2, Nat>}) -> {F16.tres(Tar.ini(cs), ns, cw) == Some{td} : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>, F16.tres(Tar.ini(cs), ns, cw), F16.tres(M.sinit(cs), ns, cw), Some{td}, Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, ns, cw), Tar.ini(cs), M.sinit(cs), RL17.INI_EQ(cs)), htd)

def UCMP(+x: U32) -> {U32.cmp(x, x) == EQ{} : Cmp}:
  Equal.trans(Cmp, U32.cmp(x, x), Nat.cmp(U32.to_nat(x), U32.to_nat(x)), EQ{}, Equal.sym(Cmp, Nat.cmp(U32.to_nat(x), U32.to_nat(x)), U32.cmp(x, x), Arr.BP.U.cmp(x, x)), Nt.ncmp(U32.to_nat(x)))

def U64_EQR(x: U64.U64) -> {U64.eq(x, x) == True{} : Bool}:
  match x:
    case U64.U64{+h, +l}:
      %Equal.sym(Cmp, U32.cmp(h, h), EQ{}, UCMP(h)) : {Cmp.is_eq(U64.lex(_, U32.cmp(l, l))) == True{} : Bool}
      %Equal.sym(Cmp, U32.cmp(l, l), EQ{}, UCMP(l)) : {Cmp.is_eq(U64.lex(EQ{}, _)) == True{} : Bool}
      {==}

def SEQ_REFL(cs: List<&2, String>) -> {M.seq(cs, cs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      F11.ANDT(String.eq(c, c), M.seq(t, t), F1.seq(c), SEQ_REFL(t))

# A member's start
# ----------------

def PRE_U(+F: Nat, +k: U32, @HDRP@, +cs: List<&2, String>, +off: U32, +name: String, +stk: List<&2, Tar.Pd>, @XFU@, +w: Fs.World, +fds: List<&2, M.Fd>, +pe: String,
    +hp: {M.clean(pe) == Some{cs} : Maybe<&2, List<&2, String>>}, +hkd: {Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52)) == False{} : Bool})
    -> {''' + pick("F", "Tar.lnil(cs)", "Tar.has_dd(cs)", mcp("k", "uid", "gid"), xs("stk", "False{}", "cu", "cg")) + " == " + go("F", mcm("k", "uid", "gid", "@TODO@", "@K@"), xs("stk", "False{}", "cu", "cg")) + ''' : RL7.Fz}:
  +PS = {M.Ps{w, fds} : M.Ps}
  +MC = ''' + mcp("k", "uid", "gid") + '''
  +X0 = ''' + xs("stk", "False{}", "cu", "cg") + '''
  -A = ''' + pick("F", "Tar.lnil(cs)", "Tar.has_dd(cs)", "MC", "X0") + '''
  -B = ''' + pick("F", "False{}", "Tar.has_dd(cs)", "MC", "X0") + '''
  -C = ''' + pick("F", "False{}", "False{}", "MC", "X0") + '''
  -D = ''' + go("F", "MC", "X0") + '''
  +e0a = Equal.cong(Bool, RL7.Fz, z => RL7.fxr(F, RL7.FzX{Tar.x_pick(z, Tar.has_dd(cs), False{}, MC, X0), PS}), Tar.lnil(cs), False{}, RL22.CS_LNIL(pe, cs, hp))
  +e0b = Equal.cong(Bool, RL7.Fz, z => RL7.fxr(F, RL7.FzX{Tar.x_pick(False{}, z, False{}, MC, X0), PS}), Tar.has_dd(cs), False{}, RL22.CS_HASDD(pe, cs, hp))
  +e0c = Equal.cong(Bool, RL7.Fz, z => RL7.fxr(F, RL7.FzX{Tar.x_udev(z, MC, X0), PS}), Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52)), False{}, hkd)
  Equal.trans(RL7.Fz, A, B, D, e0a, Equal.trans(RL7.Fz, B, C, D, e0b, e0c))

def PRE_R(+F: Nat, +k: U32, @HDRP@, +cs: List<&2, String>, +off: U32, +name: String, +stk: List<&2, Tar.Pd>, @XFR@, +w: Fs.World, +fds: List<&2, M.Fd>, +pe: String,
    +hp: {M.clean(pe) == Some{cs} : Maybe<&2, List<&2, String>>},
    +hu: {RL4.ic_ok(@CU0R@, Fs.users(w)) == True{} : Bool}, +hneu: {M.acct_id(Fs.users(w), "") == None{} : Maybe<&2, U32>},
    +hg: {RL4.ic_ok(@CG0R@, Fs.groups(w)) == True{} : Bool}, +hneg: {M.acct_id(Fs.groups(w), "") == None{} : Maybe<&2, U32>})
    -> {''' + pick("@FRR@", "Tar.lnil(cs)", "Tar.has_dd(cs)", mcp("k", "uid", "gid"), xs("stk", "True{}", "@CU0R@", "@CG0R@")) + " == " + go("F", mcm("k", "@UR@", "@GR@", "@TODO@", "@K@"), xs("stk", "True{}", "@CU1R@", "@CG1R@")) + ''' : RL7.Fz}:
  +PS = {M.Ps{w, fds} : M.Ps}
  +MC = ''' + mcp("k", "uid", "gid") + '''
  +X0 = ''' + xs("stk", "True{}", "@CU0R@", "@CG0R@") + '''
  +X1 = ''' + xs("stk", "True{}", "@CU1R@", "@CG0R@") + '''
  +X2 = ''' + xs("stk", "True{}", "@CU1R@", "@CG1R@") + '''
  +REST = Nat.add(RL15.ou_f(@BG1@, @BG2@), F)
  +m0 = RL7.mh_k(''' + hdr("k", "uid", "gid") + ''')
  +m1 = RL7.mh_k(''' + hdr("k", "@UR@", "gid") + ''')
  +m2 = RL7.mh_k(''' + hdr("k", "@UR@", "@GR@") + ''')
  +hu1 = RL15.ou_h(@BU1@, @BU2@, True{}, m0, uname, cun, cuok, cuid, @MU@)
  +hg1 = RL15.ou_h(@BG1@, @BG2@, False{}, m1, gname, cgn, cgok, cgid, @MG@)
  -A = ''' + pick("@FRR@", "Tar.lnil(cs)", "Tar.has_dd(cs)", "MC", "X0") + '''
  -B = ''' + pick("@FRR@", "False{}", "Tar.has_dd(cs)", "MC", "X0") + '''
  -C = ''' + pick("@FRR@", "False{}", "False{}", "MC", "X0") + '''
  -D1 = RL7.fxr(REST, RL7.FzX{Tar.x_og(RL15.mcg(hu1, @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@), X1), PS})
  -D2 = RL7.fxr(REST, RL7.FzX{Tar.x_og(RL15.mcg(m1, @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@), X1), PS})
  -D3 = RL7.fxr(F, RL7.FzX{Tar.x_go(RL15.mcg(hg1, @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@), X2), PS})
  -D4 = RL7.fxr(F, RL7.FzX{Tar.x_go(RL15.mcg(m2, @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@), X2), PS})
  +e0a = Equal.cong(Bool, RL7.Fz, z => RL7.fxr(@FRR@, RL7.FzX{Tar.x_pick(z, Tar.has_dd(cs), False{}, MC, X0), PS}), Tar.lnil(cs), False{}, RL22.CS_LNIL(pe, cs, hp))
  +e0b = Equal.cong(Bool, RL7.Fz, z => RL7.fxr(@FRR@, RL7.FzX{Tar.x_pick(False{}, z, False{}, MC, X0), PS}), Tar.has_dd(cs), False{}, RL22.CS_HASDD(pe, cs, hp))
  +e1 = RL15.OU(@BU1@, @BU2@, @MU@, REST, ''' + hdr("k", "uid", "gid") + ''', @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@, True{}, stk, defer, True{}, bad, slash, at, kv, uw, gw, gk, w, fds, cun, cuok, cuid, @CG0R@, {==}, {==}, {==})
  +e2 = Equal.cong(Hd.Mh, RL7.Fz, h => RL7.fxr(REST, RL7.FzX{Tar.x_og(RL15.mcg(h, @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@), X1), PS}), hu1, m1,
    RL15.UH(@BU1@, @BU2@, @MU@, ''' + hdr("k", "uid", "gid") + ''', cun, cuok, cuid, Fs.users(w), {==}, {==}, {==}, hu, hneu))
  +e3 = RL15.OG(@BG1@, @BG2@, @MG@, F, ''' + hdr("k", "@UR@", "gid") + ''', @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@, True{}, stk, defer, True{}, bad, slash, at, kv, uw, gw, gk, w, fds, cgn, cgok, cgid, @CU1R@, {==}, {==}, {==})
  +e4 = Equal.cong(Hd.Mh, RL7.Fz, h => RL7.fxr(F, RL7.FzX{Tar.x_go(RL15.mcg(h, @TODO@, Tar.lst(cs), cs, @K@, off, False{}, name, @Z@, @Z@), X2), PS}), hg1, m2,
    RL15.GH(@BG1@, @BG2@, @MG@, ''' + hdr("k", "@UR@", "gid") + ''', cgn, cgok, cgid, Fs.groups(w), {==}, {==}, {==}, hg, hneg))
  Equal.trans(RL7.Fz, A, B, D4, e0a, Equal.trans(RL7.Fz, B, C, D4, e0b, Equal.trans(RL7.Fz, C, D1, D4, e1, Equal.trans(RL7.Fz, D1, D2, D4, e2, Equal.trans(RL7.Fz, D2, D3, D4, e3, e4)))))

# A directory's new deferred entry
# --------------------------------

# its owner ids: not set as non-root; as root the ones looked up
def OWN_U(+w: Fs.World, +UID: U32, +GID: U32, +u0: U32, +g0: U32, +un: String, +gn: String, +hr0: {M.is_root(w) == False{} : Bool})
    -> {RL4.own_ok(M.is_root(w), UID, GID, M.own_id(M.acct_id(Fs.users(w), un), u0), M.own_id(M.acct_id(Fs.groups(w), gn), g0)) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => RL4.own_ok(z, UID, GID, M.own_id(M.acct_id(Fs.users(w), un), u0), M.own_id(M.acct_id(Fs.groups(w), gn), g0)), M.is_root(w), False{}, hr0)

def OWN_R(+w: Fs.World, +uname: String, +gname: String, +uid: U32, +gid: U32, +hr1: {M.is_root(w) == True{} : Bool})
    -> {RL4.own_ok(M.is_root(w), @UR@, @GR@, @UR@, @GR@) == True{} : Bool}:
  Equal.trans(Bool, RL4.own_ok(M.is_root(w), @UR@, @GR@, @UR@, @GR@), RL4.own_ok(True{}, @UR@, @GR@, @UR@, @GR@), True{},
    Equal.cong(Bool, Bool, z => RL4.own_ok(z, @UR@, @GR@, @UR@, @GR@), M.is_root(w), True{}, hr1),
    F11.ANDT(U32.is_eq(@UR@, @UR@), U32.is_eq(@GR@, @GR@), Nt.ueqr(@UR@), Nt.ueqr(@GR@)))

def DMNEW(+R: Bool, +path: String, +mode: U32, +UID: U32, +GID: U32, +size: U64.U64, +mtime: U64.U64, +nx: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +u0: U32, +g0: U32, +un: String, +gn: String, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>,
    +cs: List<&2, String>, +w: Fs.World, +td: Nat, +dm: Fs.Meta, +dks: List<&2, Fs.Kid>,
    +ho: {RL4.own_ok(R, UID, GID, M.own_id(M.acct_id(us, un), u0), M.own_id(M.acct_id(gs, gn), g0)) == True{} : Bool},
    +hln: {Tar.lnil(cs) == False{} : Bool}, +htd: {F16.tres(M.sinit(cs), @NS@, @CW@) == Some{td} : Maybe<&2, Nat>},
    +hdn: {M.nget(@NS@, td) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}, +hcn: {M.cname_ok(M.slast(cs)) == True{} : Bool})
    -> {RL4.dm_df(RL12.dm_new(cs, RL7.mh_k(path, 53, mode, UID, GID, size, mtime, nx, uname, gname, link, maj, min), M.nlen(@NS@)), M.Df{cs, Fs.Meta{mode, mtime, nx, u0, g0}, un, gn}, Fs.nodes(F4.mk(w, td, M.slast(cs), RL12.dir_n(w))), @CW@, R, us, gs) == True{} : Bool}:
  +L = M.nlen(@NS@)
  +NW = Fs.nodes(F4.mk(w, td, M.slast(cs), RL12.dir_n(w)))
  +O = RL4.own_ok(R, UID, GID, M.own_id(M.acct_id(us, un), u0), M.own_id(M.acct_id(gs, gn), g0))
  +a0 = Bool.and(Bool.and(U32.is_eq(mode, mode), U64.eq(mtime, mtime)), U32.is_eq(nx, nx))
  +ha0 = F11.ANDT(Bool.and(U32.is_eq(mode, mode), U64.eq(mtime, mtime)), U32.is_eq(nx, nx), F11.ANDT(U32.is_eq(mode, mode), U64.eq(mtime, mtime), Nt.ueqr(mode), U64_EQR(mtime)), Nt.ueqr(nx))
  +hm = F11.ANDT(a0, O, ha0, ho)
  +ht0 = RL21.TRES_MK(w, M.sinit(cs), td, M.slast(cs), RL12.dir_n(w), dm, dks, M.new_meta(w, 448), [], htd, hdn, hk, hcn, {==})
  +ht = Equal.trans(Maybe<&2, Nat>, F16.tres(cs, NW, @CW@), F16.tres(List.append(&2, String, M.sinit(cs), [M.slast(cs)]), NW, @CW@), Some{L},
    Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, NW, @CW@), cs, List.append(&2, String, M.sinit(cs), [M.slast(cs)]), Equal.sym(List<&2, String>, List.append(&2, String, M.sinit(cs), [M.slast(cs)]), cs, RL21.IL(cs, hln))), ht0)
  +hi = Equal.trans(Bool, RL4.ino_at(F16.tres(cs, NW, @CW@), U64.from_nat(L)), RL4.ino_at(Some{L}, U64.from_nat(L)), True{},
    Equal.cong(Maybe<&2, Nat>, Bool, z => RL4.ino_at(z, U64.from_nat(L)), F16.tres(cs, NW, @CW@), Some{L}, ht), U64_EQR(U64.from_nat(L)))
  +A = Bool.and(Bool.and(M.seq(cs, cs), Bool.not(Tar.lnil(cs))), RL4.dm_meta(RL7.mh_k(path, 53, mode, UID, GID, size, mtime, nx, uname, gname, link, maj, min), Fs.Meta{mode, mtime, nx, u0, g0}, un, gn, R, us, gs))
  +B = Bool.and(U64.eq(U64.U64{0, 1}, U64.U64{0, 1}), RL4.ino_at(F16.tres(cs, NW, @CW@), U64.from_nat(L)))
  +NL = Equal.cong(Bool, Bool, b => Bool.not(b), Tar.lnil(cs), False{}, hln)
  F11.ANDT(A, B, F11.ANDT(Bool.and(M.seq(cs, cs), Bool.not(Tar.lnil(cs))), RL4.dm_meta(RL7.mh_k(path, 53, mode, UID, GID, size, mtime, nx, uname, gname, link, maj, min), Fs.Meta{mode, mtime, nx, u0, g0}, un, gn, R, us, gs), F11.ANDT(M.seq(cs, cs), Bool.not(Tar.lnil(cs)), SEQ_REFL(cs), NL), hm),
    F11.ANDT(U64.eq(U64.U64{0, 1}, U64.U64{0, 1}), RL4.ino_at(F16.tres(cs, NW, @CW@), U64.from_nat(L)), {==}, hi))
''')

else:
  a('''# GENERATED by proof/gen_rl23.py (python3 proof/gen_rl23.py 24 > proof/rl24.bend)
# bridge-real, layer 24: MEM per kind, one tame member answered by the
# model (rl7's driver), from x_pick (not verbose) on the member's plan to
# FxSkip, related to fs_apply's x_ent step (fsm6 ENT_*) by RX (rl4):
#   MEM_<kind>_U (non-root) / MEM_<kind>_R (root):
#     start (rl23 PRE_U / PRE_R) -> the parents phase (rl20 XGO_PAR,
#     P = ini cs) -> the member made (rl7/rl9/rl11/rl12 FX_*) -> its node
#     fs_apply's (FIFO_EQ / SYM_EQ / DEV_EQ, rl17 LST_EQ) -> RX by rl23
#     RX_POST with ENT_*'s XR (directories: the deferred lists gain rl23
#     DMNEW's related pair).
#   MEM_DEV_U: a device as non-root, skipped before the parents (rl16
#     FX_UDEV; ENT_DEV_U: world unchanged).
# Root members take the caches as fields and ids_ok's "no account named
# \"\"" (hneu/hneg); their entry's owner names and ids are the header's.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm3.bend as F3
import ./fsm4.bend as F4
import ./fsm5.bend as F5
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./rl4.bend as RL4
import ./rl7.bend as RL7
import ./rl8.bend as RL8
import ./rl9.bend as RL9
import ./rl10.bend as RL10
import ./rl11.bend as RL11
import ./rl12.bend as RL12
import ./rl13.bend as RL13
import ./rl14.bend as RL14
import ./rl15.bend as RL15
import ./rl16.bend as RL16
import ./rl18.bend as RL18
import ./rl17.bend as RL17
import ./rl19.bend as RL19
import ./rl20.bend as RL20
import ./rl21.bend as RL21
import ./rl22.bend as RL22
import ./rl23.bend as RL23
import ../../bend2-libs/u64/u64.bend as U64

# A member's result: the descriptors after it, the driver's equation to
# FxSkip on the new world W, and RX there against fs_apply's state X
def MR(+F: Nat, -z0: RL7.Fz, +p: Nat, +S: List<&2, Tar.Pd>, @XFU@, +R: Bool, +W: Fs.World, +X: M.Xs) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, fds2 => Sigma<&1, &1, {RL7.fxr(F, z0) == RL7.fxr(p, RL7.FzX{Tar.FxSkip{RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk)}, M.Ps{W, fds2}}) : RL7.Fz}, e =>
    RL4.RX(RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), M.Ps{W, fds2}, X)>>
''')

  def mem(name, R, k, n, extra_p, extra_a, fx, nt, nm, eq, ek, mf, ent, isdir=False):
    setmode(R)
    T["KL"] = k
    T["NAME"] = name
    T["N"] = str(n)
    T["MF"] = mf
    T["NT"] = nt
    T["NM"] = nm
    T["WT"] = "F4.mk(w, td, Tar.lst(cs), @NT@)"
    T["WM"] = "F4.mk(w, td, M.slast(cs), @NM@)"
    T["XE"] = "M.x_ent(Fs.Xe{Fs.Ent{pe, %s}, @UN@, @GN@}, M.Xs{M.Ps{w, fdsM}, dfs})" % ek
    T["FK"] = "RL13.pf2(@K@, RL13.pf(@TODO@, (%sn + p : Nat)))" % n
    T["F0"] = T["FRR"].replace(", F))", ", @FK@))") if R else "@FK@"
    T["M1"] = "RL7.mh_k(" + hdr("@KL@", "@UID@", "@GID@") + ")"
    T["Z0"] = "RL7.FzX{Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), False{}, " + mcp("@KL@", "uid", "gid") + ", @X0@), M.Ps{w, fds}}"
    if isdir:
      T["DF2"] = "RL12.dm_new(cs, @M1@, M.nlen(@NS@)) <> defer"
      T["DFS2"] = "M.Df{cs, @MF@, @UN@, @GN@} <> dfs"
    else:
      T["DF2"] = "defer"
      T["DFS2"] = "dfs"
    T["X3F"] = xs("@S3@", "@RF@", "@CU1@", "@CG1@", defer="@DF2@")
    T["XFa2"] = "@DF2@, " + xr("@CU1@", "@CG1@")
    T["PRE"] = ("RL23.PRE_R(@FK@, @KL@, @HDRa@, cs, off, name, stk, @XFRa@, w, fds, pe, hp, hu, hneu, hg, hneg)" if R
      else "RL23.PRE_U(@FK@, @KL@, @HDRa@, cs, off, name, stk, @XFUa@, w, fds, pe, hp, {==})")
    T["EXP"] = extra_p
    T["EXa"] = extra_a
    T["FX"] = fx
    T["EQ"] = eq
    T["ENT"] = ent
    if isdir:
      own = "RL23.SEQ_REFL(cs)"  # placeholder, unused
      T["HD2"] = ("F11.ANDT(RL4.dm_df(RL12.dm_new(cs, @M1@, M.nlen(@NS@)), M.Df{cs, @MF@, @UN@, @GN@}, Fs.nodes(@WM@), @CW@, M.is_root(w), Fs.users(w), Fs.groups(w)), "
        "RL4.dfr(defer, dfs, Fs.nodes(@WM@), @CW@, M.is_root(w), Fs.users(w), Fs.groups(w)), "
        "RL23.DMNEW(M.is_root(w), " + hdr_dm() + ", @U0@, @G0@, @UN@, @GN@, Fs.users(w), Fs.groups(w), cs, w, td, dm, dks, @HOWN@, RL22.CS_LNIL(pe, cs, hp), htd, hdn, hk, hcn), hgrow)")
    else:
      T["HD2"] = "hgrow"
    a('''
def MEM_@NAME@.c(+p: Nat, @HDRP@, @EXP@@COMMON@,
    r: RL20.XP(@P@, (@N@n + p : Nat), @M1@, Tar.lst(cs), cs, off, False{}, name, @Z@, @Z@, True{}, stk, defer, @RF@, @XFr1@, w, fds, td))
    -> MR(@F0@, @Z0@, p, @S3@, @XFa2@, @RF@, @WM@, @XE@):
  match r:
    case (+fds2, r1):
      match r1:
        case (+e1, r2):
          match r2:
            case (+h2, r3):
              match r3:
                case (+h3, r4):
                  match r4:
                    case (+h4, +h5):
                      +hrF = @HRF@
                      -A = RL7.fxr(@F0@, @Z0@)
                      -C = ''' + go("@FK@", mcm("@KL@", "@UID@", "@GID@", "@TODO@", "@K@"), "@X2@") + '''
                      -D = ''' + go("(@N@n + p : Nat)", mcm("@KL@", "@UID@", "@GID@", "[]", "0n"), "@X3@", "fds2") + '''
                      -E = RL7.fxr(p, RL7.FzX{Tar.FxSkip{@X3F@}, M.Ps{@WT@, fds2}})
                      -G = RL7.fxr(p, RL7.FzX{Tar.FxSkip{@X3F@}, M.Ps{@WM@, fds2}})
                      +e0 = @PRE@
                      +e2 = @FX@
                      +eW = Equal.trans(Fs.World, @WT@, F4.mk(w, td, M.slast(cs), @NT@), @WM@,
                        Equal.cong(String, Fs.World, z => F4.mk(w, td, z, @NT@), Tar.lst(cs), M.slast(cs), RL17.LST_EQ(cs)),
                        Equal.cong(Fs.Node, Fs.World, z => F4.mk(w, td, M.slast(cs), z), @NT@, @NM@, @EQ@))
                      +e3 = Equal.cong(Fs.World, RL7.Fz, z => RL7.fxr(p, RL7.FzX{Tar.FxSkip{@X3F@}, M.Ps{z, fds2}}), @WT@, @WM@, eW)
                      +eq = Equal.trans(RL7.Fz, A, C, G, e0, Equal.trans(RL7.Fz, C, D, G, e1, Equal.trans(RL7.Fz, D, E, G, e2, e3)))
                      hx = @ENT@
                      +hgr = F11.GROWS_MK(w, td, M.slast(cs), @NM@)
                      +hgrow = RL21.DFR_GROW(defer, dfs, @NS@, Fs.nodes(@WM@), @CW@, M.is_root(w), Fs.users(w), Fs.groups(w), hgr, hd)
                      rx = RL23.RX_POST(@S3@, @XFa2@, @RF@, w, @WM@, fds2, @XE@, @DFS2@, td, hx, hgr,
                        RL21.CWD_MK(w, td, M.slast(cs), @NM@), RL21.ROOT_MK(w, td, M.slast(cs), @NM@), RL21.USERS_MK(w, td, M.slast(cs), @NM@), RL21.GROUPS_MK(w, td, M.slast(cs), @NM@),
                        hrF, h3, h4, @HD2@, @ICU2@, @ICG2@)
                      (fds2, (eq, rx))

def MEM_@NAME@(+p: Nat, @HDRP@, @EXP@@COMMON@)
    -> MR(@F0@, @Z0@, p, @S3@, @XFa2@, @RF@, @WM@, @XE@):
  MEM_@NAME@.c(p, @HDRa@, @EXa@@COMMONa@,
    RL20.XGO_PAR(@P@, td, d0, (@N@n + p : Nat), @M1@, Tar.lst(cs), cs, off, False{}, name, @Z@, @Z@, True{}, stk, defer, @RF@, @XFr1@, w, fds, U, eU, hS, hQ, RL23.INI_P(cs, @NS@, @CW@, td, htd), hb))
''')

  def hdr_dm():
    return "path, mode, @UID@, @GID@, size, mtime, nx, uname, gname, link, maj, min"

  def fx_rk(fxn, k, Rarg=True, extra=""):
    # FX lemmas over xs_of fields (FIFO/SYM take R; CHR/BLK are root only)
    r = "@RF@, " if Rarg else ""
    return ("%s(p, " % fxn) + hdr_dm() + ", Tar.lst(cs), cs, off, name, @Z@, @Z@, True{}, @S3@, defer, " + r + "@XFr1@, w, fds2, td, dm, dks, h2, hdn, RL23.LST_K(cs, dks, hk), RL23.LST_C(cs, hcn), " + extra + ("hrF)" if Rarg else "hr1)")

  CP = "F11.CPB_CP(M.sinit(cs), @NS@, @CW@, td, F16.TRES_CPB(M.sinit(cs), @NS@, @CW@, td, htd))"
  MF = "Fs.Meta{mode, mtime, nx, @U0@, @G0@}"
  MS = "Fs.Meta{511, mtime, nx, @U0@, @G0@}"
  for R, sfx in ((False, "U"), (True, "R")):
    mem("FIFO_" + sfx, R, "54", 6, "", "", fx_rk("RL7.FX_FIFO", "54"),
      "RL7.fifo_n(w, @RF@, mode, @UID@, @GID@, mtime, nx)", "F5.lmn(w, Fs.NFifo{M.new_meta(w, 384)}, True{}, @MF@, @UN@, @GN@)",
      "RL8.FIFO_EQ(w, @RF@, mode, @UID@, @GID@, mtime, nx, @U0@, @G0@, @UN@, @GN@, hrF, {==}, {==})",
      "Fs.EFifo{@MF@}", MF, "F6.ENT_FIFO(pe, @MF@, @UN@, @GN@, w, fdsM, dfs, cs, td, dm, dks, hp, " + CP + ", hdn, hk, hcn)")
    mem("SYM_" + sfx, R, "50", 6, "+hnul: {Tar.has_nul(link) == False{} : Bool}, ", "hnul, ", fx_rk("RL9.FX_SYM", "50", extra="hnul, "),
      "RL9.sym_n(w, @RF@, link, mode, @UID@, @GID@, mtime, nx)", "F5.lmn(w, F5.sym_node(w, link), False{}, @MF@, @UN@, @GN@)",
      "RL9.SYM_EQ(w, @RF@, link, mode, @UID@, @GID@, mtime, nx, @U0@, @G0@, @UN@, @GN@, hrF, {==}, {==})",
      "Fs.ESym{@MF@, link}", MS, "F6.ENT_SYM(pe, @MF@, link, @UN@, @GN@, w, fdsM, dfs, cs, td, dm, dks, hp, " + CP + ", hdn, hk, hcn)")
    T["HOWN"] = "RL23.OWN_R(w, uname, gname, uid, gid, hr1)" if R else "RL23.OWN_U(w, @UID@, @GID@, @U0@, @G0@, @UN@, @GN@, hr0)"
    mem("DIR_" + sfx, R, "53", 4, "", "",
      "RL12.FX_DIR(p, " + hdr_dm() + ", Tar.lst(cs), cs, off, name, @Z@, @Z@, @X3@, w, fds2, td, dm, dks, h2, hdn, RL23.LST_K(cs, dks, hk), RL23.LST_C(cs, hcn))",
      "RL12.dir_n(w)", "RL12.dir_n(w)", "{==}",
      "Fs.EDir{@MF@}", MF, "F6.ENT_DIR(pe, @MF@, @UN@, @GN@, w, fdsM, dfs, cs, td, dm, dks, hp, " + CP + ", hdn, hk, hcn)", isdir=True)
  for b, k, fx in (("False{}", "51", "RL11.FX_CHR"), ("True{}", "52", "RL11.FX_BLK")):
    mem(("CHR" if k == "51" else "BLK") + "_R", True, k, 6, "", "", fx_rk(fx, k, Rarg=False),
      "RL11.dev_n(w, %s, maj, min, mode, @UID@, @GID@, mtime, nx)" % b, "F5.lmn(w, Fs.NDev{M.new_meta(w, 384), %s, maj, min}, True{}, @MF@, @UN@, @GN@)" % b,
      "RL11.DEV_EQ(w, %s, maj, min, mode, @UID@, @GID@, mtime, nx, @U0@, @G0@, @UN@, @GN@, hr1, {==}, {==})" % b,
      "Fs.EDev{@MF@, %s, maj, min}" % b, MF, "F6.ENT_DEV_R(pe, @MF@, %s, maj, min, @UN@, @GN@, w, fdsM, dfs, cs, td, dm, dks, hr1, hp, " % b + CP + ", hdn, hk, hcn)")


  # hard links (target present / missing)
  T["TC"] = "Tar.comps(link)"
  T["TI"] = "Tar.ini(@TC@)"
  T["N2"] = "RL13.npl(@TODO@, M.flen(fds))"
  T["LKH"] = ("+tcs: List<&2, String>, +tdl: Nat, +tm: Fs.Meta, +tks: List<&2, Fs.Kid>, "
    "+hto: {M.clean(link) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, cs) == False{} : Bool},\n"
    "    +httd: {F16.tres(M.sinit(tcs), @NS@, @CW@) == Some{tdl} : Maybe<&2, Nat>}, +htn: {M.nget(@NS@, tdl) == Fs.NDir{tm, tks} : Fs.Node}, +htc: {M.cname_ok(M.slast(tcs)) == True{} : Bool},\n"
    "    +hbl: {Nat.is_lt(RL13.npl(@TI@, @N2@), U) == True{} : Bool}, ")
  T["LKHa"] = "tcs, tdl, tm, tks, hto, hne, httd, htn, htc, hbl, "
  T["LKJ"] = "+j: Nat, +htk: {M.kfind(tks, M.slast(tcs)) == Some{j} : Maybe<&2, Nat>}, +hjd: {M.is_dir(M.nget(@NS@, j)) == False{} : Bool}, +hjf: {M.is_free(M.nget(@NS@, j)) == False{} : Bool}, "
  T["LKJa"] = "j, htk, hjd, hjf, "
  T["LKM"] = "+htk: {M.kfind(tks, M.slast(tcs)) == None{} : Maybe<&2, Nat>}, "
  T["LKMa"] = "htk, "
  for R, sfx in ((False, "U"), (True, "R")):
    for ok in (True, False):
      setmode(R)
      name = ("LINK_" if ok else "LINKM_") + sfx
      T["NAME"] = name
      T["KL"] = "49"
      T["M1"] = "RL7.mh_k(" + hdr("@KL@", "@UID@", "@GID@") + ")"
      T["TAIL"] = "p" if ok else "(4n + p : Nat)"
      T["Q"] = "(2n + RL13.pf(@TI@, (2n + RL14.pt(RL14.tpush(@TI@, [], @N2@), @TAIL@) : Nat)) : Nat)"
      T["FK"] = "RL13.pf2(@K@, RL13.pf(@TODO@, @Q@))"
      T["F0"] = T["FRR"].replace(", F))", ", @FK@))") if R else "@FK@"
      T["Z0"] = "RL7.FzX{Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), False{}, " + mcp("@KL@", "uid", "gid") + ", @X0@), M.Ps{w, fds}}"
      T["PRE"] = ("RL23.PRE_R(@FK@, @KL@, @HDRa@, cs, off, name, stk, @XFRa@, w, fds, pe, hp, hu, hneu, hg, hneg)" if R
        else "RL23.PRE_U(@FK@, @KL@, @HDRa@, cs, off, name, stk, @XFUa@, w, fds, pe, hp, {==})")
      T["WM"] = "M.addkid(w, td, M.slast(cs), j)" if ok else "w"
      T["WT"] = "M.addkid(w, td, Tar.lst(cs), j)" if ok else "w"
      T["XE"] = "M.x_ent(Fs.Xe{Fs.Ent{pe, Fs.ELink{link}}, @UN@, @GN@}, M.Xs{M.Ps{w, fdsM}, dfs})"
      T["BADF"] = "bad" if ok else "True{}"
      T["X3F"] = xs("@S3@", "@RF@", "@CU1@", "@CG1@", bad="@BADF@")
      T["XFa3"] = "defer, " + xr("@CU1@", "@CG1@", bad="@BADF@")
      T["LJ"] = "@LKJ@" if ok else "@LKM@"
      T["LJa"] = "@LKJa@" if ok else "@LKMa@"
      T["FXR"] = ("RL14.FX_LINK.R(p, " if ok else "RL14.FX_LINKM.R(p, ") + hdr("", "@UID@", "@GID@").replace("path, , ", "path, ") + ", Tar.lst(cs), cs, off, name, @Z@, @Z@, @X3@, w, fds2, @N2@, td" + (", j)" if ok else ")")
      T["FXL"] = "RL14.FX_LINK" if ok else "RL14.FX_LINKM"
      T["HTKT"] = ("Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(@NS@, tdl)), Tar.lst(@TC@)), M.kfind(tks, M.slast(tcs)), " + ("Some{j}" if ok else "None{}") + ", "
        "Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(@NS@, tdl)), Tar.lst(@TC@)), M.kfind(M.kids_of(Fs.NDir{tm, tks}), Tar.lst(@TC@)), M.kfind(tks, M.slast(tcs)), "
        "Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), Tar.lst(@TC@)), M.nget(@NS@, tdl), Fs.NDir{tm, tks}, htn), "
        "Equal.cong(String, Maybe<&2, Nat>, z => M.kfind(tks, z), Tar.lst(@TC@), M.slast(tcs), eL)), htk)")
      T["ENTL"] = ("F6.ENT_LINK(pe, link, @UN@, @GN@, w, fdsM, dfs, cs, td, dm, dks, tcs, tdl, j, tm, tks, hp, @CPM@, hdn, hk, hcn, hto, hne, htn, htk, htc, hjd, hjf, @CPT@)" if ok
        else "F6.ENT_LINK_M(pe, link, @UN@, @GN@, w, fdsM, dfs, cs, td, dm, dks, tcs, tdl, tm, tks, hp, @CPM@, hdn, hk, hcn, hto, hne, htn, htk, htc, @CPT@)")
      T["CPM"] = "F11.CPB_CP(M.sinit(cs), @NS@, @CW@, td, F16.TRES_CPB(M.sinit(cs), @NS@, @CW@, td, htd))"
      T["CPT"] = "F11.CPB_CP(M.sinit(tcs), @NS@, @CW@, tdl, F16.TRES_CPB(M.sinit(tcs), @NS@, @CW@, tdl, httd))"
      if ok:
        T["POSTW"] = ("hgr = F11.GROWS_ADD(w, td, M.slast(cs), j)", "RL21.CWD_ADD(w, td, M.slast(cs), j), RL21.ROOT_ADD(w, td, M.slast(cs), j), RL21.USERS_ADD(w, td, M.slast(cs), j), RL21.GROUPS_ADD(w, td, M.slast(cs), j)")
        T["E3"] = "Equal.cong(String, RL7.Fz, z => RL7.fxr(p, RL7.FzX{Tar.FxSkip{@X3F@}, M.Ps{M.addkid(w, td, z, j), fds3}}), Tar.lst(cs), M.slast(cs), RL17.LST_EQ(cs))"
      else:
        T["POSTW"] = ("hgr = F11.GROWS_REFL(@NS@)", "{==}, {==}, {==}, {==}")
        T["E3"] = "{==}"
      T["HGR"], T["KEEP4"] = T["POSTW"]
      a("""
def MEM_@NAME@.l(+p: Nat, @HDRP@, @COMMON@, @LKH@@LJ@ZZEND, +fds2: List<&2, M.Fd>,
    -C: RL7.Fz, +eAD: {RL7.fxr(@F0@, @Z0@) == RL7.fxr(@Q@, RL7.FzX{Tar.x_go(""" + mcm("@KL@", "@UID@", "@GID@", "[]", "0n") + """, @X3@), M.Ps{w, fds2}}) : RL7.Fz},
    +h3: {RL4.stk_d(@S3@, fds2, @NS@, @CW@) == Some{td} : Maybe<&2, Nat>}, +h4: {RL4.sdec(@S3@, M.flen(fds2)) == True{} : Bool}, +h5: {M.flen(fds2) == @N2@ : Nat},
    r: @FXR@)
    -> MR(@F0@, @Z0@, p, @S3@, @XFa3@, @RF@, @WM@, @XE@):
  match r:
    case (+fds3, r1):
      match r1:
        case (+e2, r2):
          match r2:
            case (sg, +hlen):
              +hrF = @HRF@
              +hS3 = Equal.trans(Bool, RL4.sdec(@S3@, @N2@), RL4.sdec(@S3@, M.flen(fds2)), True{}, Equal.cong(Nat, Bool, z => RL4.sdec(@S3@, z), @N2@, M.flen(fds2), Equal.sym(Nat, M.flen(fds2), @N2@, h5)), h4)
              +hs = Equal.trans(Maybe<&2, Nat>, RL4.stk_d(@S3@, fds3, @NS@, @CW@), RL4.stk_d(@S3@, fds2, @NS@, @CW@), Some{td}, sg(@S3@, @NS@, @CW@, hS3), h3)
              +hq = RL18.SDEC_MONO(@S3@, @N2@, M.flen(fds3), hS3, hlen)
              -A = RL7.fxr(@F0@, @Z0@)
              -D = RL7.fxr(@Q@, RL7.FzX{Tar.x_go(""" + mcm("@KL@", "@UID@", "@GID@", "[]", "0n") + """, @X3@), M.Ps{w, fds2}})
              -E = RL7.fxr(p, RL7.FzX{Tar.FxSkip{@X3F@}, M.Ps{@WT@, fds3}})
              -G = RL7.fxr(p, RL7.FzX{Tar.FxSkip{@X3F@}, M.Ps{@WM@, fds3}})
              +eq = Equal.trans(RL7.Fz, A, D, G, eAD, Equal.trans(RL7.Fz, D, E, G, e2, @E3@))
              hx = @ENTL@
              +@HGR@
              +hgrow = RL21.DFR_GROW(defer, dfs, @NS@, Fs.nodes(@WM@), @CW@, M.is_root(w), Fs.users(w), Fs.groups(w), hgr, hd)
              rx = RL23.RX_POST(@S3@, @XFa3@, @RF@, w, @WM@, fds3, @XE@, dfs, td, hx, hgr, @KEEP4@, hrF, hs, hq, hgrow, @ICU2@, @ICG2@)
              (fds3, (eq, rx))

def MEM_@NAME@.c(+p: Nat, @HDRP@, @COMMON@, @LKH@@LJ@ZZEND,
    r: RL20.XP(@P@, @Q@, @M1@, Tar.lst(cs), cs, off, False{}, name, @Z@, @Z@, True{}, stk, defer, @RF@, @XFr1@, w, fds, td))
    -> MR(@F0@, @Z0@, p, @S3@, @XFa3@, @RF@, @WM@, @XE@):
  match r:
    case (+fds2, r1):
      match r1:
        case (+e1, r2):
          match r2:
            case (+h2, r3):
              match r3:
                case (+h3, r4):
                  match r4:
                    case (+h4, +h5):
                      -A = RL7.fxr(@F0@, @Z0@)
                      -C = """ + go("@FK@", mcm("@KL@", "@UID@", "@GID@", "@TODO@", "@K@"), "@X2@") + """
                      -D = """ + go("@Q@", mcm("@KL@", "@UID@", "@GID@", "[]", "0n"), "@X3@", "fds2") + """
                      +e0 = @PRE@
                      +eC = RL16.CLEAN_CS(link, tcs, hto)
                      +eL = Equal.trans(String, Tar.lst(@TC@), Tar.lst(tcs), M.slast(tcs), Equal.cong(List<&2, String>, String, z => Tar.lst(z), @TC@, tcs, eC), RL17.LST_EQ(tcs))
                      +eI = Equal.trans(List<&2, String>, @TI@, Tar.ini(tcs), M.sinit(tcs), Equal.cong(List<&2, String>, List<&2, String>, z => Tar.ini(z), @TC@, tcs, eC), RL17.INI_EQ(tcs))
                      +hself = Equal.trans(Bool, M.seq(@TC@, cs), M.seq(tcs, cs), False{}, Equal.cong(List<&2, String>, Bool, z => M.seq(z, cs), @TC@, tcs, eC), hne)
                      +hbad0 = Equal.trans(Bool, Bool.or(Tar.has_dd(@TC@), Tar.lnil(@TC@)), Bool.or(Tar.has_dd(tcs), Tar.lnil(tcs)), Bool.or(False{}, Tar.lnil(tcs)),
                        Equal.cong(List<&2, String>, Bool, z => Bool.or(Tar.has_dd(z), Tar.lnil(z)), @TC@, tcs, eC),
                        Equal.cong(Bool, Bool, z => Bool.or(z, Tar.lnil(tcs)), Tar.has_dd(tcs), False{}, RL22.CS_HASDD(link, tcs, hto)))
                      +hbad = Equal.trans(Bool, Bool.or(Tar.has_dd(@TC@), Tar.lnil(@TC@)), Bool.or(False{}, Tar.lnil(tcs)), False{}, hbad0, RL22.CS_LNIL(link, tcs, hto))
                      +htp = Equal.trans(Maybe<&2, Nat>, F16.tres(@TI@, @NS@, @CW@), F16.tres(M.sinit(tcs), @NS@, @CW@), Some{tdl}, Equal.cong(List<&2, String>, Maybe<&2, Nat>, z => F16.tres(z, @NS@, @CW@), @TI@, M.sinit(tcs), eI), httd)
                      +htc2 = Equal.trans(Bool, M.cname_ok(Tar.lst(@TC@)), M.cname_ok(M.slast(tcs)), True{}, Equal.cong(String, Bool, z => M.cname_ok(z), Tar.lst(@TC@), M.slast(tcs), eL), htc)
                      +htk2 = @HTKT@
                      MEM_@NAME@.l(p, @HDRa@, @COMMONa@, @LKHa@@LJa@ZZEND, fds2, C, Equal.trans(RL7.Fz, A, C, D, e0, e1), h3, h4, h5,
                        @FXL@(p, """ + hdr("", "@UID@", "@GID@").replace("path, , ", "path, ") + """, Tar.lst(cs), cs, off, name, @Z@, @Z@, @X3@, w, fds2, @N2@, td, dm, dks, tdl, U, eU, h5, h2, hdn, RL23.LST_K(cs, dks, hk), RL23.LST_C(cs, hcn),
                          hself, hbad, F11.CPB_CP(@TI@, @NS@, @CW@, tdl, F16.TRES_CPB(@TI@, @NS@, @CW@, tdl, htp)), hbl, htc2, """ + ("j, htk2, hjd, hjf))" if ok else "htk2))") + """

def MEM_@NAME@(+p: Nat, @HDRP@, @COMMON@, @LKH@@LJ@ZZEND)
    -> MR(@F0@, @Z0@, p, @S3@, @XFa3@, @RF@, @WM@, @XE@):
  MEM_@NAME@.c(p, @HDRa@, @COMMONa@, @LKHa@@LJa@ZZEND,
    RL20.XGO_PAR(@P@, td, d0, @Q@, @M1@, Tar.lst(cs), cs, off, False{}, name, @Z@, @Z@, True{}, stk, defer, @RF@, @XFr1@, w, fds, U, eU, hS, hQ, RL23.INI_P(cs, @NS@, @CW@, td, htd), hb))
""")


  # a regular file, up to its data (FxData): the walk then writes the chunks
  # (RD_X), QFMeta and QClose (rl6 CHUNKS_FM, fsm4 EREG.w)
  a("""
# A regular file's start: its data descriptor open at flen(fds2) on the new
# empty file, the stack valid on td in the descriptors after that open,
# its words below flen(fds2)
def RR(+F: Nat, -z0: RL7.Fz, +p: Nat, +S: List<&2, Tar.Pd>, @XFU@, +R: Bool, +h: Hd.Mh, +w: Fs.World, +td: Nat, +c: String, +N: Nat) -> Type:
  Sigma<&1, &1, List<&2, M.Fd>, fds2 => Sigma<&1, &1, {RL7.fxr(F, z0) == RL7.fxr(p, RL7.FzX{Tar.FxData{RL7.xs_of(True{}, S, defer, R, bad, slash, at, kv, cu, cg, uw, gw, gk), U32.from_nat(M.flen(fds2)), h}, RL10.reg_ps(w, fds2, td, c)}) : RL7.Fz}, e =>
    Sigma<&1, &1, {RL4.stk_d(S, M.fadd(fds2, M.FdOpen{M.nlen(@NS@), True{}, 0n}), @NS@, @CW@) == Some{td} : Maybe<&2, Nat>}, h3 =>
    Sigma<&1, &1, {RL4.sdec(S, M.flen(fds2)) == True{} : Bool}, h4 => {M.flen(fds2) == N : Nat}>>>>
""")
  for R, sfx in ((False, "U"), (True, "R")):
    setmode(R)
    T["NAME"] = "REG_" + sfx
    T["KL"] = "48"
    T["M1"] = "RL7.mh_k(" + hdr("@KL@", "@UID@", "@GID@") + ")"
    T["FK"] = "RL13.pf2(@K@, RL13.pf(@TODO@, (4n + p : Nat)))"
    T["F0"] = T["FRR"].replace(", F))", ", @FK@))") if R else "@FK@"
    T["Z0"] = "RL7.FzX{Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), False{}, " + mcp("@KL@", "uid", "gid") + ", @X0@), M.Ps{w, fds}}"
    T["PRE"] = ("RL23.PRE_R(@FK@, @KL@, @HDRa@, cs, off, name, stk, @XFRa@, w, fds, pe, hp, hu, hneu, hg, hneg)" if R
      else "RL23.PRE_U(@FK@, @KL@, @HDRa@, cs, off, name, stk, @XFUa@, w, fds, pe, hp, {==})")
    T["N2"] = "RL13.npl(@TODO@, M.flen(fds))"
    T["RRT"] = "RR(@F0@, @Z0@, p, @S3@, defer, @XFr1@, @RF@, @M1@, w, td, Tar.lst(cs), @N2@)"
    a("""
def MEM_@NAME@.c(+p: Nat, @HDRP@, @COMMON@, +hbr: {Nat.is_lt(1n+RL13.npl(@TODO@, M.flen(fds)), U) == True{} : Bool},
    r: RL20.XP(@P@, (4n + p : Nat), @M1@, Tar.lst(cs), cs, off, False{}, name, @Z@, @Z@, True{}, stk, defer, @RF@, @XFr1@, w, fds, td))
    -> @RRT@:
  match r:
    case (+fds2, r1):
      match r1:
        case (+e1, r2):
          match r2:
            case (+h2, r3):
              match r3:
                case (+h3, r4):
                  match r4:
                    case (+h4, +h5):
                      -A = RL7.fxr(@F0@, @Z0@)
                      -C = """ + go("@FK@", mcm("@KL@", "@UID@", "@GID@", "@TODO@", "@K@"), "@X2@") + """
                      -D = """ + go("(4n + p : Nat)", mcm("@KL@", "@UID@", "@GID@", "[]", "0n"), "@X3@", "fds2") + """
                      -G = RL7.fxr(p, RL7.FzX{Tar.FxData{@X3@, U32.from_nat(M.flen(fds2)), @M1@}, RL10.reg_ps(w, fds2, td, Tar.lst(cs))})
                      +e0 = @PRE@
                      +e2 = RL10.FX_REG(p, """ + hdr("", "@UID@", "@GID@").replace("path, , ", "path, ") + """, Tar.lst(cs), cs, off, name, @Z@, @Z@, @X3@, w, fds2, td, dm, dks, h2, hdn, RL23.LST_K(cs, dks, hk), RL23.LST_C(cs, hcn), RL13.FITN(fds2, @N2@, U, eU, h5, hbr))
                      +hs = Equal.trans(Maybe<&2, Nat>, RL4.stk_d(@S3@, M.fadd(fds2, M.FdOpen{M.nlen(@NS@), True{}, 0n}), @NS@, @CW@), RL4.stk_d(@S3@, fds2, @NS@, @CW@), Some{td},
                        RL18.STK_FR_ADD(@S3@, fds2, M.FdOpen{M.nlen(@NS@), True{}, 0n}, @NS@, @CW@, M.flen(fds2), h4, F3.NLT_REFL(M.flen(fds2))), h3)
                      (fds2, (Equal.trans(RL7.Fz, A, C, G, e0, Equal.trans(RL7.Fz, C, D, G, e1, e2)), (hs, (h4, h5))))

def MEM_@NAME@(+p: Nat, @HDRP@, @COMMON@, +hbr: {Nat.is_lt(1n+RL13.npl(@TODO@, M.flen(fds)), U) == True{} : Bool})
    -> @RRT@:
  MEM_@NAME@.c(p, @HDRa@, @COMMONa@, hbr,
    RL20.XGO_PAR(@P@, td, d0, (4n + p : Nat), @M1@, Tar.lst(cs), cs, off, False{}, name, @Z@, @Z@, True{}, stk, defer, @RF@, @XFr1@, w, fds, U, eU, hS, hQ, RL23.INI_P(cs, @NS@, @CW@, td, htd), hb))
""")

  # a device as non-root: skipped before the parents
  setmode(False)
  a('''
def MEM_DEV_U(+p: Nat, +k: U32, +b: Bool, @HDRP@, +u0: U32, +g0: U32, +un: String, +gn: String,
    +cs: List<&2, String>, +off: U32, +name: String, +stk: List<&2, Tar.Pd>, @XFU@,
    +w: Fs.World, +fds: List<&2, M.Fd>, +fdsM: List<&2, M.Fd>, +dfs: List<&2, M.Df>, +pe: String, +td: Nat, +d0: Nat,
    +hkt: {Bool.or(U32.is_eq(k, 51), U32.is_eq(k, 52)) == True{} : Bool},
    +hp: {M.clean(pe) == Some{cs} : Maybe<&2, List<&2, String>>}, +htd: {F16.tres(M.sinit(cs), @NS@, @CW@) == Some{td} : Maybe<&2, Nat>},
    +hS: {RL4.stk_d(stk, fds, @NS@, @CW@) == Some{d0} : Maybe<&2, Nat>}, +hQ: {RL4.sdec(stk, M.flen(fds)) == True{} : Bool},
    @DFRH@, @ICHU@)
    -> MR((2n + p : Nat), RL7.FzX{Tar.x_pick(Tar.lnil(cs), Tar.has_dd(cs), False{}, ''' + mcp("k", "uid", "gid") + ''', @X0@), M.Ps{w, fds}}, p, stk, defer, True{}, slash, at, kv, cu, cg, uw, gw, gk, False{}, w, M.x_ent(Fs.Xe{Fs.Ent{pe, Fs.EDev{Fs.Meta{mode, mtime, nx, u0, g0}, b, maj, min}}, un, gn}, M.Xs{M.Ps{w, fdsM}, dfs})):
  +PS = {M.Ps{w, fds} : M.Ps}
  +MC = ''' + mcp("k", "uid", "gid") + '''
  +X0 = @X0@
  -A = ''' + pick("(2n + p : Nat)", "Tar.lnil(cs)", "Tar.has_dd(cs)", "MC", "X0") + '''
  -B = ''' + pick("(2n + p : Nat)", "False{}", "Tar.has_dd(cs)", "MC", "X0") + '''
  -C = ''' + pick("(2n + p : Nat)", "False{}", "False{}", "MC", "X0") + '''
  -G = RL7.fxr(p, RL7.FzX{Tar.FxSkip{Tar.xs_bad(X0)}, PS})
  +e0a = Equal.cong(Bool, RL7.Fz, z => RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_pick(z, Tar.has_dd(cs), False{}, MC, X0), PS}), Tar.lnil(cs), False{}, RL22.CS_LNIL(pe, cs, hp))
  +e0b = Equal.cong(Bool, RL7.Fz, z => RL7.fxr((2n + p : Nat), RL7.FzX{Tar.x_pick(False{}, z, False{}, MC, X0), PS}), Tar.has_dd(cs), False{}, RL22.CS_HASDD(pe, cs, hp))
  +e1 = RL16.FX_UDEV(p, k, hkt, MC, X0, PS)
  +eq = Equal.trans(RL7.Fz, A, B, G, e0a, Equal.trans(RL7.Fz, B, C, G, e0b, e1))
  hx = F6.ENT_DEV_U(pe, Fs.Meta{mode, mtime, nx, u0, g0}, b, maj, min, un, gn, w, fdsM, dfs, cs, td, hr0, hp, F11.CPB_CP(M.sinit(cs), @NS@, @CW@, td, F16.TRES_CPB(M.sinit(cs), @NS@, @CW@, td, htd)))
  rx = RL23.RX_POST(stk, defer, True{}, slash, at, kv, cu, cg, uw, gw, gk, False{}, w, w, fds, M.x_ent(Fs.Xe{Fs.Ent{pe, Fs.EDev{Fs.Meta{mode, mtime, nx, u0, g0}, b, maj, min}}, un, gn}, M.Xs{M.Ps{w, fdsM}, dfs}), dfs, d0, hx,
    F11.GROWS_REFL(@NS@), {==}, {==}, {==}, {==}, RL23.b_not(M.is_root(w), hr0), hS, hQ, hd, hu, hg)
  (fds, (eq, rx))
''')

print("".join(o).replace(", ZZEND", ""), end="")
