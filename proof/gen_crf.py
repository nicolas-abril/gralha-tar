#!/usr/bin/env python3
# Writes proof/crf.bend (tar_dies phase 3: JFACT, the facts the potential's
# decrease needs from cr8's J, with J handed back).
#   python3 proof/gen_crf.py > proof/crf.bend
# The case tables are gen_cr19's (STS, SCAN_CASES); the tuple helpers are
# gen_crj's (imported with its output swallowed: it writes crj.bend when
# imported).
import contextlib
import io
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_cr19  # noqa: E402

with contextlib.redirect_stdout(io.StringIO()):
    import gen_crj  # noqa: E402

nest = gen_crj.nest
tup = gen_crj.tup
W5 = gen_crj.W5
G5 = gen_crj.G5

MWF = "+ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>"
MWA = "ps, inp, out, th, tr, ms, log"
MWO = "Tar.Mw{Tar.OqM{}, " + MWA + "}"
HOK = "+hok: {Wo.create_ok(w, roots0) == True{} : Bool}"

STATES = [s for (s, n) in gen_cr19.STS]
CREATE = ["SCrHead", "SScan", "SCRead", "SCRd", "SCPlain", "SCParts", "SCTrail"]
SKS = [k for (k, l) in gen_cr19.SCAN_CASES]
for s in CREATE:
    assert s in STATES, s
assert SKS == ["KGo", "KStat", "KOpenF", "KFstat", "KOpenD", "KReadD", "KLink", "KErr", "KUser", "KGroup", "KEmit"], SKS

out = []
P = out.append
P("""# tar_dies phase 3: what cr8's J says that the potential's decrease needs,
# with J handed back (J is linear; JDUP's package shape). The facts are
# world-free Bools of the state and the answer, recomputed per state (not
# carried): jf(st, a). Every create state: the error flag is down (nb; BH
# with create_ok, as roots_hit(w, roots0) holds). The answer is the one
# the state's request succeeds with: a stat's of a node of the model
# (never a socket: stt_t != 7), an fstat's not the archive's own (the
# model's dev is 1, the output's odev 0), opens/readlinks with no error,
# a read in full (rd_ok), arrays for the batch writes; the stream's zero
# blocks only once the scan is done (as J). Under create_ok the scan's
# failure branches of J (a root missed, an open failed: SPN with
# roots_hit False) are refuted.
#   JFACT(w, roots0, U, B40, B64, st, -a, mw, +hok: {create_ok == True}, j: C8.J(.., st, a, mw))
#     : JFP = Sigma s m. {s == st} x {m == mw} x C8.J(.., s, a, m) x {jf(s, a) == True}
# Use as JDUP's: through a helper matching the package, rewrite the goal
# with the two equations.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./crj.bend as CRJ
import ./rl1.bend as R1
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr

# The facts
# ---------

# the error flag is down
def nb(+bx: Tar.Bx) -> Bool:
  Bool.not(Tar.bx_is_bad(bx))

# a stat that succeeded, of no socket
def kst(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AStat{k, v, ws}:
      Bool.and(U32.is_eq(k, 0), Bool.not(U32.is_eq(Tar.stt_t(Tar.stt_of(ws)), 7)))
    case _:
      False{}

# an fstat that succeeded, not of the archive itself
def kfs(a: Tar.Ans, +sc: Tar.Sc) -> Bool:
  match a:
    case Tar.AStat{k, v, ws}:
      Bool.and(U32.is_eq(k, 0), Bool.not(Tar.sc_self(sc, Tar.stt_of(ws))))
    case _:
      False{}

# an open that succeeded
def akv0(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AKv{k, v}:
      U32.is_eq(k, 0)
    case _:
      False{}

# a directory's names
def anm(a: Tar.Ans) -> Bool:
  match a:
    case Tar.ANames{err, names}:
      True{}
    case _:
      False{}

# a string with no error (readlink)
def astr0(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AStr{err, s}:
      U32.is_eq(err, 0)
    case _:
      False{}

# per scan request
def skg(k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc) -> Bool:
  match k:
""")
SKG = {"KGo": ("Tar.KGo{}", "True{}"), "KStat": ("Tar.KStat{d, name, path}", "kst(a)"), "KOpenF": ("Tar.KOpenF{path}", "akv0(a)"),
       "KFstat": ("Tar.KFstat{fd, path}", "kfs(a, sc)"), "KOpenD": ("Tar.KOpenD{st, path}", "akv0(a)"),
       "KReadD": ("Tar.KReadD{st, fd, path}", "anm(a)"), "KLink": ("Tar.KLink{st, path}", "astr0(a)"), "KErr": ("Tar.KErr{line}", "C8.is_str(a)"),
       "KUser": ("Tar.KUser{pm}", "C8.is_str(a)"), "KGroup": ("Tar.KGroup{pm, un}", "C8.is_str(a)"), "KEmit": ("Tar.KEmit{h, fd, size, path}", "False{}")}
for k in SKS:
    P("    case " + SKG[k][0] + ":\n      " + SKG[k][1] + "\n")
P("\n# per state (non-create states: J is Empty)\ndef jf(st: Tar.St, a: Tar.Ans) -> Bool:\n  match st:\n")
ZD = "C8.imp(C8.zd(src), Tar.sc_done(sc))"
JF = {"SCrHead": ("Tar.SCrHead{sc, +bx}", "C8.is_arr(a)"),
      "SScan": ("Tar.SScan{k, +sc, fuel, ob, +bx}", "skg(k, a, sc)"),
      "SCRead": ("Tar.SCRead{fuel, more, src, cap, pos, +n, path, +sc, +bx}", "Bool.and(C8.rd_ok(a, n), " + ZD + ")"),
      "SCRd": ("Tar.SCRd{fuel, more, src, arr, cap, pos, +sc, +bx}", "Bool.and(C8.is_go(a), " + ZD + ")"),
      "SCPlain": ("Tar.SCPlain{src, done, +sc, +bx}", "Bool.and(C8.is_arr(a), Bool.and(" + ZD + ", C8.imp(done, Tar.sc_done(sc))))"),
      "SCParts": ("Tar.SCParts{parts, kk, +sc, +bx}", "Bool.and(C8.is_arr(a), C8.kz(kk, Tar.sc_done(sc)))"),
      "SCTrail": ("Tar.SCTrail{+bx}", "C8.is_arr(a)")}
for s in STATES:
    if s in JF:
        P("    case " + JF[s][0] + ":\n      Bool.and(nb(bx), " + JF[s][1] + ")\n")
P("    case _:\n      False{}\n\n")

P("""# Lemmas
# ------

def AND2(-a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

# roots_hit(w, roots0) False contradicts create_ok
def RHF(+w: Fs.World, +roots0: List<&2, String>, e: {Wo.roots_hit(w, roots0) == False{} : Bool}, """ + HOK + """, -R: Type) -> R:
  +h = Equal.trans(Bool, False{}, Wo.create_ok(w, roots0), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, Wo.ents_fit(M.entries(w, roots0), U64.zero())), False{}, Wo.roots_hit(w, roots0), Equal.sym(Bool, Wo.roots_hit(w, roots0), False{}, e)), hok)
  Arr.C1.Bool.clash.ft(R, h)

# the error flag is down: BH up would make roots_hit(w, roots0) False
def NB(bad: Bool, +w: Fs.World, +roots0: List<&2, String>, +b: Bool, bh: C7.BH(bad, Wo.roots_hit(w, roots0), b), """ + HOK + """) -> {Bool.not(bad) == True{} : Bool}:
  match bad:
    case True{}:
      RHF(w, roots0, bh, hok, {Bool.not(True{}) == True{} : Bool})
    case False{}:
      {==}

def NBS(""" + W5 + """, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPT(""" + G5 + """, sc, bx, fds), """ + HOK + """) -> {nb(bx) == True{} : Bool}:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, bk):
                  match ci:
                    case (cw, c1):
                      match c1:
                        case (+B, c2):
                          match c2:
                            case (cm, bh):
                              NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, hok)

def NBK(""" + W5 + """, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat,
    h: C8.PK(""" + G5 + """, sc, bx, fds, mfs, xs, hl, B, p, i, g), """ + HOK + """) -> {nb(bx) == True{} : Bool}:
  match h:
    case (cw, h1):
      match h1:
        case (bh, h2):
          NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, hok)

def NBB(""" + W5 + """, +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String, h: C8.PB(""" + G5 + """, sc, bx, fdc, i, path), """ + HOK + """) -> {nb(bx) == True{} : Bool}:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (+B, h4):
                  match h4:
                    case (+g, h5):
                      match h5:
                        case (pk, cm):
                          NBK(""" + G5 + """, sc, bx, fdc, mfs, xs, hl, B, path, i, g, pk, hok)

def NBE(""" + W5 + """, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +pm: Tar.Pm, h: C8.EM(""" + G5 + """, sc, bx, fds, pm), """ + HOK + """) -> {nb(bx) == True{} : Bool}:
  match sc:
    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:
      match h:
        case (+mfs, r1):
          match r1:
            case (+xs, r2):
              match r2:
                case (+hl, r3):
                  match r3:
                    case (+B, r4):
                      match r4:
                        case (+x, r5):
                          match r5:
                            case (+fds1, r6):
                              match r6:
                                case (cw, r7):
                                  match r7:
                                    case (+e1, r8):
                                      match r8:
                                        case (fr, r9):
                                          match r9:
                                            case (cmt, r10):
                                              match r10:
                                                case (+e2, r11):
                                                  match r11:
                                                    case (bh, r12):
                                                      NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, roots), bh, hok)

# a scan point that missed a root: refuted under create_ok
def SPNX(""" + W5 + """, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPN(""" + G5 + """, sc, bx, fds), """ + HOK + """, -R: Type) -> R:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (cw, h4):
                  match h4:
                    case (+B, h5):
                      match h5:
                        case (cm, h6):
                          match h6:
                            case (e, bk):
                              RHF(w, roots0, e, hok, R)

# the model's stat of a node that is not free: no error, no socket
""")
# KSN: per node kind, the stat's type
KINDS = [("Fs.NReg{m, +d}", "1", "List.length(&2, U32, d)", "0", "0"),
         ("Fs.NDir{m, ks}", "2", "0n", "0", "0"),
         ("Fs.NSym{m, +t}", "3", "String.length(t)", "0", "0"),
         ("Fs.NFifo{m}", "4", "0n", "0", "0")]
SNG = "{kst(Tar.st_ans(M.st_node(n, i, nl))) == True{} : Bool}"
P("def KSN(n: Fs.Node, +i: Nat, +nl: Nat, +B40: Nat, +h: {Bool.and(Sm.kb_node(n, B40), Bool.not(M.is_free(n))) == True{} : Bool}) -> " + SNG + ":\n  match n:\n")


def stt_rw(I, t, size, ma, mi):
    sv = "R1.STTV(" + t + ", mode, mt, ns, uid, gid, " + size + ", i, nl, " + ma + ", " + mi + ")"
    lhs = "Tar.stt_of(Tar.st_words(M.St{" + t + ", Fs.Meta{mode, mt, ns, uid, gid}, " + size + ", i, nl, " + ma + ", " + mi + "}))"
    rhs = "Tar.Stt{" + t + ", mode, uid, gid, U64.from_nat(" + size + "), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), " + ma + ", " + mi + "}"
    return (I + "%Equal.sym(Tar.Stt, " + lhs + ", " + rhs + ", " + sv + ") : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}\n"
            + I + "{==}\n")


def stt_case(ind, t, size, ma, mi):
    I = " " * ind
    return I + "match m:\n" + I + "  case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:\n" + stt_rw(I + "    ", t, size, ma, mi)


for (pat, t, size, ma, mi) in KINDS:
    P("    case " + pat + ":\n" + stt_case(6, t, size, ma, mi))
P("    case Fs.NDev{m, blk, +x, +y}:\n      match m:\n        case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:\n          match blk:\n            case False{}:\n" + stt_rw(" " * 14, "5", "0n", "x", "y")
  + "            case True{}:\n" + stt_rw(" " * 14, "6", "0n", "x", "y"))
P("    case Fs.NFree{}:\n      Arr.C1.Bool.clash.ft(" + SNG + ", h)\n\n")

P("""def KSF(+w: Fs.World, +i: Nat, +B40: Nat, -a: Tar.Ans, ea: {a == C8.sti(w, i) : Tar.Ans},
    +e: {Bool.and(Sm.kb_node(M.nget(Fs.nodes(w), i), B40), Bool.not(M.is_free(M.nget(Fs.nodes(w), i)))) == True{} : Bool}) -> {kst(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, C8.sti(w, i), ea) : {kst(_) == True{} : Bool}
  KSN(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i), B40, e)

# KStat's fact from the member pending
def KSTF(""" + W5 + """, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat,
    -a: Tar.Ans, h: C8.PK(""" + G5 + """, sc, bx, fds, mfs, xs, hl, B, p, i, g), ea: {a == C8.sti(w, i) : Tar.Ans}, """ + HOK + """) -> {Bool.and(nb(bx), kst(a)) == True{} : Bool}:
  match h:
    case (cw, h1):
      match h1:
        case (bh, h2):
          match h2:
            case (bk, +e):
              AND2(nb(bx), kst(a), NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, hok), KSF(w, i, B40, a, ea, e))

# the fstat of the member's regular file: not the output (odev 0, the
# model's dev 1)
""")
SCA = "roots, frames, open, links, users, groups, warned, odev, oino, tot"
SCP = "+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot"
SC0 = "Tar.Sc{roots, frames, open, links, users, groups, warned, _, oino, tot}"
SCV = "Tar.Sc{" + SCA + "}"
ST1 = ("Tar.Stt{1, mode, uid, gid, U64.from_nat(List.length(&2, U32, data)), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(M.nlink(Fs.nodes(w), i)), 0, 0}")
LH1 = "Tar.stt_of(Tar.st_words(M.St{1, Fs.Meta{mode, mt, ns, uid, gid}, List.length(&2, U32, data), i, M.nlink(Fs.nodes(w), i), 0, 0}))"
SCT = "+roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64"
P("def KFS2(m: Fs.Meta, " + SCT + ", +w: Fs.World, +i: Nat, +data: List<&2, U32>, -a: Tar.Ans, +e5: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, ea: {a == C8.sti(w, i) : Tar.Ans},\n"
  "    +e7: {odev == U64.zero() : U64.U64}) -> {kfs(a, " + SCV + ") == True{} : Bool}:\n"
  "  match m:\n    case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:\n"
  "      %Equal.sym(Tar.Ans, a, C8.sti(w, i), ea) : {kfs(_, " + SCV + ") == True{} : Bool}\n"
  "      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{Fs.Meta{mode, mt, ns, uid, gid}, data}, e5) : {kfs(Tar.st_ans(M.st_node(_, i, M.nlink(Fs.nodes(w), i))), " + SCV + ") == True{} : Bool}\n"
  "      %Equal.sym(Tar.Stt, " + LH1 + ", " + ST1 + ", R1.STTV(1, mode, mt, ns, uid, gid, List.length(&2, U32, data), i, M.nlink(Fs.nodes(w), i), 0, 0)) : {Bool.and(U32.is_eq(0, 0), Bool.not(Tar.sc_self(" + SCV + ", _))) == True{} : Bool}\n"
  "      %Equal.sym(U64.U64, odev, U64.zero(), e7) : {Bool.and(U32.is_eq(0, 0), Bool.not(Tar.sc_self(" + SC0 + ", " + ST1 + "))) == True{} : Bool}\n"
  "      {==}\n\n")
P("def KFF(" + W5 + ", +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String, -a: Tar.Ans, h: C8.PB(" + G5 + ", sc, bx, fdc, i, path), +m: Fs.Meta, +data: List<&2, U32>,\n"
  "    +e5: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, ea: {a == C8.sti(w, i) : Tar.Ans}, " + HOK + ") -> {Bool.and(nb(bx), kfs(a, sc)) == True{} : Bool}:\n"
  "  match sc:\n    case Tar.Sc{" + SCP + "}:\n"
  "      match h:\n        case (+mfs, h1):\n          match h1:\n            case (+xs, h2):\n              match h2:\n                case (+hl, h3):\n"
  "                  match h3:\n                    case (+B, h4):\n                      match h4:\n                        case (+g, h5):\n                          match h5:\n                            case (pk, cm):\n"
  "                              match cm:\n                                case (hB, c1):\n                                  match c1:\n                                    case (fr, c2):\n                                      match c2:\n                                        case (op, ct):\n"
  "                                          match ct:\n                                            case (t1, u1):\n                                              match u1:\n                                                case (t2, u2):\n"
  "                                                  match u2:\n                                                    case (t3, u3):\n                                                      match u3:\n                                                        case (t4, u4):\n"
  "                                                          match u4:\n                                                            case (t5, u5):\n                                                              match u5:\n                                                                case (t6, u6):\n"
  "                                                                  match u6:\n                                                                    case (+e7, t8):\n"
  "                                                                      AND2(nb(bx), kfs(a, " + SCV + "), NBK(" + G5 + ", " + SCV + ", bx, fdc, mfs, xs, hl, B, path, i, g, pk, hok), KFS2(m, " + SCA + ", w, i, data, a, e5, ea, e7))\n\n")

P("""# an answer equal to a good one
def AKV(-a: Tar.Ans, -x: U32, ea: {a == Tar.AKv{0, x} : Tar.Ans}) -> {akv0(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.AKv{0, x}, ea) : {akv0(_) == True{} : Bool}
  {==}

def ANM(-a: Tar.Ans, -xs: List<String>, ea: {a == Tar.ANames{0, xs} : Tar.Ans}) -> {anm(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.ANames{0, xs}, ea) : {anm(_) == True{} : Bool}
  {==}

def AS0(-a: Tar.Ans, -s: String, ea: {a == Tar.AStr{0, s} : Tar.Ans}) -> {astr0(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.AStr{0, s}, ea) : {astr0(_) == True{} : Bool}
  {==}

def ASS(-a: Tar.Ans, -s: String, ea: {a == Tar.AStr{0, s} : Tar.Ans}) -> {C8.is_str(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.AStr{0, s}, ea) : {C8.is_str(_) == True{} : Bool}
  {==}

# The package
# -----------

def JFP(""" + W5 + """, -st: Tar.St, -a: Tar.Ans, -mw: Tar.Mw) -> Type:
  Sigma<&1, &1, Tar.St, s => Sigma<&1, &1, Tar.Mw, m => Sigma<&1, &1, {s == st : Tar.St}, _ => Sigma<&1, &1, {m == mw : Tar.Mw}, _ =>
  Sigma<&1, &1, C8.J(""" + G5 + """, s, a, m), _ => {jf(s, a) == True{} : Bool}>>>>>

def MKF(""" + W5 + """, s: Tar.St, -a: Tar.Ans, """ + MWF + """, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps},
    +hak: {C8.ak(s, a) == True{} : Bool}, x: C8.JS(""" + G5 + """, s, a, fds), +f: {jf(s, a) == True{} : Bool}) -> JFP(""" + G5 + """, s, a, """ + MWO + """):
  (s, (""" + MWO + """, ({==}, ({==}, ((fds, (hps, (hak, x))), f)))))

""")


def JPT(st):
    return "JFP(" + G5 + ", " + st + ", a, " + MWO + ")"


def mk(st, x, f):
    return "MKF(" + G5 + ", " + st + ", a, " + MWA + ", fds, hps, hak, " + x + ", " + f + ")"


def sscan(kk):
    return "Tar.SScan{" + kk + ", sc, fuel, ob, bx}"


JSF = "-a: Tar.Ans, " + MWF + ", +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}"
P("# a scan state, by its request\n")
P("def JKX(k: Tar.Sk, " + W5 + ", +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, " + JSF + ", +hak: {C8.sk_ok(k, a) == True{} : Bool}, " + HOK + ",\n"
  "    js: C8.JK(" + G5 + ", k, a, sc, bx, fds)) -> " + JPT(sscan("k")) + ":\n  match k:\n")

NBSX = "NBS(" + G5 + ", sc, bx, fds, x2, hok)"


def pb_case(kname, kargs, pats, ansT, pbargs, fact, ind=6, jsv="js", wrap=lambda s: s):
    # JK = witnesses, Data equalities, the answer's equality (ea), PB (pb)
    st = sscan("Tar." + kname + "{" + kargs + "}")
    R = JPT(st)
    txt, i2 = nest(ind, pats)
    txt = txt.replace("match js:", "match " + jsv + ":", 1)
    names = [p.lstrip("+") for p in pats]
    t1 = tup([n if n != "ea" else "a1" for n in names]).replace("pb", "b1")
    body = (" " * i2 + "CRJ.PBD(" + G5 + ", sc, bx, " + pbargs + ", pb, " + R + ", b1 => b2 => CRJ.EQK(Tar.Ans, a, " + ansT + ", ea, " + R + ", a1 => a2 => "
            + mk(st, wrap(t1), fact) + "))\n")
    return txt + body


def nbb(pbargs):
    return "NBB(" + G5 + ", sc, bx, " + pbargs + ", b2, hok)"


for k in SKS:
    if k in ("KGo", "KErr"):
        pat = "Tar.KGo{}" if k == "KGo" else "Tar.KErr{+line}"
        st = sscan(pat.replace("+", ""))
        g = "True{}" if k == "KGo" else "C8.is_str(a)"
        h = "{==}" if k == "KGo" else "hak"
        P("    case " + pat + ":\n      CRJ.SPTD(" + G5 + ", sc, bx, fds, js, " + JPT(st) + ", x1 => x2 => " + mk(st, "x1", "AND2(nb(bx), " + g + ", " + NBSX + ", " + h + ")") + ")\n")
    elif k == "KStat":
        st = sscan("Tar.KStat{d, name, path}")
        R = JPT(st)
        pats = ["+mfs", "+xs", "+hl", "+B", "+p", "+i", "+g", "pk", "cm", "+dd", "+cc", "+e1", "+e2", "+e3", "ea"]
        P("    case Tar.KStat{+d, +name, +path}:\n      match js:\n        case Inl{q}:\n")
        txt, i2 = nest(10, pats)
        P(txt.replace("match js:", "match q:", 1))
        t1 = tup(["mfs", "xs", "hl", "B", "p", "i", "g", "p1", "cm", "dd", "cc", "e1", "e2", "e3", "a1"])
        P(" " * i2 + "CRJ.PKD(" + G5 + ", sc, bx, fds, mfs, xs, hl, B, p, i, g, pk, " + R + ", p1 => p2 => CRJ.EQK(Tar.Ans, a, C8.sti(w, i), ea, " + R + ", a1 => a2 => "
          + mk(st, "Inl{" + t1 + "}", "KSTF(" + G5 + ", sc, bx, fds, mfs, xs, hl, B, p, i, g, a, p2, a2, hok)") + "))\n")
        P("        case Inr{q}:\n          match q:\n")
        P("            case Inl{r}:\n              match r:\n                case (sp, r1):\n                  SPNX(" + G5 + ", sc, bx, fds, sp, hok, " + R + ")\n")
        P("            case Inr{r}:\n              match r:\n                case (sp, r1):\n                  SPNX(" + G5 + ", sc, bx, fds, sp, hok, " + R + ")\n")
    elif k == "KOpenF":
        P("    case Tar.KOpenF{+path}:\n")
        P(pb_case("KOpenF", "path", ["+fds1", "+i", "+m", "+data", "+e1", "+e2", "ea", "+e4", "pb"], "Tar.AKv{0, U32.from_nat(M.flen(fds1))}", "fds1, i, path",
                  "AND2(nb(bx), akv0(a), " + nbb("fds1, i, path") + ", AKV(a, U32.from_nat(M.flen(fds1)), a2))"))
    elif k == "KFstat":
        P("    case Tar.KFstat{+fd, +path}:\n")
        P(pb_case("KFstat", "fd, path", ["+fds1", "+i", "+m", "+data", "+e1", "+e2", "+e3", "ea", "+e5", "pb"], "C8.sti(w, i)", "fds1, i, path",
                  "KFF(" + G5 + ", sc, bx, fds1, i, path, a, b2, m, data, e5, a2, hok)"))
    elif k == "KOpenD":
        st = sscan("Tar.KOpenD{st, path}")
        P("    case Tar.KOpenD{+st, +path}:\n      match js:\n        case Inl{q}:\n")
        P(pb_case("KOpenD", "st, path", ["+fds1", "+i", "+m", "+ks", "+e1", "+e2", "ea", "+e4", "+e5", "pb"], "Tar.AKv{0, U32.from_nat(M.flen(fds1))}", "fds1, i, path",
                  "AND2(nb(bx), akv0(a), " + nbb("fds1, i, path") + ", AKV(a, U32.from_nat(M.flen(fds1)), a2))", 10, "q", lambda s: "Inl{" + s + "}"))
        P("        case Inr{q}:\n          match q:\n            case (sp, e):\n              SPNX(" + G5 + ", sc, bx, fds, sp, hok, " + JPT(st) + ")\n")
    elif k == "KReadD":
        P("    case Tar.KReadD{+st, +fd, +path}:\n")
        P(pb_case("KReadD", "st, fd, path", ["+fds1", "+i", "+m", "+ks", "+e1", "+e2", "+e3", "ea", "+e5", "+e6", "pb"], "Tar.ANames{0, Tar.strs(M.knames(ks))}", "fds1, i, path",
                  "AND2(nb(bx), anm(a), " + nbb("fds1, i, path") + ", ANM(a, Tar.strs(M.knames(ks)), a2))"))
    elif k == "KLink":
        P("    case Tar.KLink{+st, +path}:\n")
        P(pb_case("KLink", "st, path", ["+i", "+m", "+tg", "+e1", "+e2", "ea", "pb"], "Tar.AStr{0, tg}", "fds, i, path",
                  "AND2(nb(bx), astr0(a), " + nbb("fds, i, path") + ", AS0(a, tg, a2))"))
    elif k in ("KUser", "KGroup"):
        if k == "KUser":
            pat, kv, nm = "Tar.KUser{+pm}", "Tar.KUser{pm}", "M.acct_name(Fs.users(w), Tar.pm_uid(pm))"
            P("    case " + pat + ":\n      match js:\n        case (em, ea):\n")
            ind, t1 = 10, "(m1, a1)"
        else:
            pat, kv, nm = "Tar.KGroup{+pm, +un}", "Tar.KGroup{pm, un}", "M.acct_name(Fs.groups(w), Tar.pm_gid(pm))"
            P("    case " + pat + ":\n      match js:\n        case (em, r1):\n          match r1:\n            case (+e, ea):\n")
            ind, t1 = 14, "(m1, (e, a1))"
        st = sscan(kv)
        R = JPT(st)
        P(" " * ind + "CRJ.EMD(" + G5 + ", sc, bx, fds, pm, em, " + R + ", m1 => m2 => CRJ.EQK(Tar.Ans, a, Tar.AStr{0, " + nm + "}, ea, " + R + ", a1 => a2 => "
          + mk(st, t1, "AND2(nb(bx), C8.is_str(a), NBE(" + G5 + ", sc, bx, fds, pm, m2, hok), ASS(a, " + nm + ", a2))") + "))\n")
    elif k == "KEmit":
        P("    case Tar.KEmit{h, fd, size, path}:\n      Empty.absurd(" + JPT(sscan("Tar.KEmit{h, fd, size, path}")) + ", js)\n")
P("\n")

P("# a state, by its kind\n")
P("def JSX(st: Tar.St, " + W5 + ", " + JSF + ", +hak: {C8.ak(st, a) == True{} : Bool}, " + HOK + ", js: C8.JS(" + G5 + ", st, a, fds)) -> " + JPT("st") + ":\n  match st:\n")


def fl(n, pre):
    return ", ".join(pre + str(i) for i in range(n))


def spt_rebuild(st, x1, rest):
    return "CRJ.SPTD(" + G5 + ", sc, bx, fds, sp, " + JPT(st) + ", x1 => x2 => " + mk(st, x1, "AND2(nb(bx), " + rest[0] + ", " + NBSX + ", " + rest[1] + ")") + ")"


for (s, n) in gen_cr19.STS:
    if s == "SCrHead":
        st = "Tar.SCrHead{sc, bx}"
        P("    case Tar.SCrHead{+sc, +bx}:\n      CRJ.SPTD(" + G5 + ", sc, bx, fds, js, " + JPT(st) + ", x1 => x2 => " + mk(st, "x1", "AND2(nb(bx), C8.is_arr(a), " + NBSX + ", hak)") + ")\n")
    elif s == "SScan":
        P("    case Tar.SScan{k, +sc, fuel, ob, +bx}:\n      JKX(k, " + G5 + ", sc, fuel, ob, bx, a, " + MWA + ", fds, hps, hak, hok, js)\n")
    elif s in ("SCRead", "SCRd"):
        if s == "SCRead":
            pat = "Tar.SCRead{fuel, more, src, +cap, +pos, +n, +path, +sc, +bx}"
            st = "Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}"
            g = "C8.rd_ok(a, n)"
        else:
            pat = "Tar.SCRd{fuel, more, src, arr, +cap, +pos, +sc, +bx}"
            st = "Tar.SCRd{fuel, more, src, arr, cap, pos, sc, bx}"
            g = "C8.is_go(a)"
        P("    case " + pat + ":\n      match js:\n        case (di, r1):\n          match r1:\n            case (sp, +ez):\n")
        P("              " + spt_rebuild(st, "(di, (x1, ez))", ["Bool.and(" + g + ", " + ZD + ")", "AND2(" + g + ", " + ZD + ", hak, ez)"]) + "\n")
    elif s == "SCPlain":
        st = "Tar.SCPlain{src, done, sc, bx}"
        P("    case Tar.SCPlain{src, done, +sc, +bx}:\n      match js:\n        case (di, r1):\n          match r1:\n            case (sp, r2):\n              match r2:\n                case (+ez, +ed):\n")
        ED = "C8.imp(done, Tar.sc_done(sc))"
        P("                  " + spt_rebuild(st, "(di, (x1, (ez, ed)))", ["Bool.and(C8.is_arr(a), Bool.and(" + ZD + ", " + ED + "))",
                                                                           "AND2(C8.is_arr(a), Bool.and(" + ZD + ", " + ED + "), hak, AND2(" + ZD + ", " + ED + ", ez, ed))"]) + "\n")
    elif s == "SCParts":
        st = "Tar.SCParts{parts, kk, sc, bx}"
        KZ = "C8.kz(kk, Tar.sc_done(sc))"
        P("    case Tar.SCParts{parts, kk, +sc, +bx}:\n      match js:\n        case (di, r1):\n          match r1:\n            case (sp, +ez):\n")
        P("              " + spt_rebuild(st, "(di, (x1, ez))", ["Bool.and(C8.is_arr(a), " + KZ + ")", "AND2(C8.is_arr(a), " + KZ + ", hak, ez)"]) + "\n")
    elif s == "SCTrail":
        st = "Tar.SCTrail{bx}"
        P("    case Tar.SCTrail{+bx}:\n      CRJ.EQK(Bool, Bool.not(Tar.bx_is_bad(bx)), Wo.create_ok(w, roots0), js, " + JPT(st) + ", x1 => x2 => "
          + mk(st, "x1", "AND2(nb(bx), C8.is_arr(a), Equal.trans(Bool, Bool.not(Tar.bx_is_bad(bx)), Wo.create_ok(w, roots0), True{}, x2, hok), hak)") + ")\n")
    else:
        st = "Tar." + s + "{" + fl(n, "f") + "}"
        P("    case " + st + ":\n      Empty.absurd(" + JPT(st) + ", js)\n")
P("\n")

P("""# JFACT: J handed back with jf. The oracle is the model's (J's is_oqm);
# create_ok rules out the error paths.
def JFACT(""" + W5 + """, st: Tar.St, -a: Tar.Ans, mw: Tar.Mw, """ + HOK + """, j: C8.J(""" + G5 + """, st, a, mw)) -> JFP(""" + G5 + """, st, a, mw):
  match mw:
    case Tar.Mw{os, +ps, inp, out, +th, tr, ms, log}:
      match os:
        case Tar.OqM{}:
          match j:
            case (+fds, j1):
              match j1:
                case (+hps, j2):
                  match j2:
                    case (+hos, js):
                      JSX(st, """ + G5 + """, a, """ + MWA + """, fds, hps, hos, hok, js)
""")
for (o, f) in [("OqL", "xs"), ("OqY", "n")]:
    MWX = "Tar.Mw{Tar." + o + "{" + f + "}, " + MWA + "}"
    P("        case Tar." + o + "{" + f + "}:\n          match j:\n            case (+fds, j1):\n              match j1:\n                case (+hps, j2):\n                  match j2:\n                    case (+hos, js):\n"
      "                      Arr.C1.Bool.clash.ft(JFP(" + G5 + ", st, a, " + MWX + "), hos)\n")

sys.stdout.write("".join(out))
