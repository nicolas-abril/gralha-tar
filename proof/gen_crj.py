#!/usr/bin/env python3
# Writes proof/crj.bend (tar_check/tar_dies' J, duplicated: JDUP).
#   python3 proof/gen_crj.py > proof/crj.bend
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_cr19  # noqa: E402

W5 = "+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat"
G5 = "w, roots0, U, B40, B64"
MWF = "os: Tar.Oq, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>"
MWA = "os, ps, inp, out, th, tr, ms, log"
MW = "Tar.Mw{" + MWA + "}"
SCF = "+sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>"


def K(t):
    # the continuation's parameters for a dup of type t
    return "-R: Type, k: @x1: " + t + " -> @x2: " + t + " -> R"


out = []
P = out.append
P("""# tar_check/tar_dies: J duplicated (bridge-entries' request: a run step
# needs J twice, for C19.STEP and for ce15's OSTEPK). J is not Data (its
# state and answer are linear), so JDUP takes it apart and rebuilds it
# twice: every witness is Data (lists, numbers, strings: `+`), every
# equality between Data values is Data too; an equality between answers
# (Tar.Ans is a Type) is doubled by rewriting (EQD). The state and the
# machine's world are matched to see J's shape and handed back rebuilt,
# with their equations (JP: a package; rewrite the goal with them).
# The component dups are in continuation style (k gets both copies).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words

def D2(-T: Type) -> Type:
  Sigma<&1, &1, T, _ => T>

# an equality, twice
def EQD(-A: Type, -x: A, -y: A, e: {x == y : A}) -> D2({x == y : A}):
  %Equal.sym(A, x, y, e) : D2({_ == y : A})
  ({==}, {==})

def EQK2(-A: Type, -x: A, -y: A, p: D2({x == y : A}), -R: Type, k: @x1: {x == y : A} -> @x2: {x == y : A} -> R) -> R:
  match p:
    case (e1, e2):
      k(e1, e2)

def EQK(-A: Type, -x: A, -y: A, e: {x == y : A}, -R: Type, k: @x1: {x == y : A} -> @x2: {x == y : A} -> R) -> R:
  EQK2(A, x, y, EQD(A, x, y, e), R, k)

""")

BH = "C7.BH(bad, a, b)"
P("def BHD(+bad: Bool, +a: Bool, +b: Bool, h: " + BH + ", " + K(BH) + ") -> R:\n"
  "  match bad:\n    case True{}:\n      EQK(Bool, a, False{}, h, R, k)\n    case False{}:\n      EQK(Bool, a, b, h, R, k)\n\n")

BOK = "C8.bok(c)"
P("def BOKD(+c: Tar.Cfg, h: " + BOK + ", " + K(BOK) + ") -> R:\n"
  "  match h:\n    case (+e1, r1):\n      match r1:\n        case (+e2, +e3):\n          k((e1, (e2, e3)), (e1, (e2, e3)))\n\n")

FR = "C7.FR(frs, mfs, w, fds, B, U)"
P("def FRD(+frs: List<&2, Tar.Fr>, +mfs: List<&2, C4.Mf>, +w: Fs.World, +fds: List<&2, M.Fd>, +B: Nat, +U: Nat, h: " + FR + ", " + K(FR) + ") -> R:\n"
  "  match frs, mfs:\n    case Nil{}, Nil{}:\n      k(Unit{}, Unit{})\n"
  "    case Con{Tar.Fr{+fdw, +pre, +names}, +ft}, Con{C4.Mf{+pre2, +ks, +f}, +mt}:\n"
  "      match h:\n        case (+n, q):\n          match q:\n            case (+d, q2):\n              match q2:\n                case (h1, ht):\n"
  "                  match h1:\n                    case (+e1, r1):\n                      match r1:\n                        case (+e2, r2):\n                          match r2:\n                            case (+e3, r3):\n"
  "                              match r3:\n                                case (+e4, +e5):\n"
  "                                  FRD(ft, mt, w, fds, n, U, ht, R, t1 => t2 => k((n, (d, ((e1, (e2, (e3, (e4, e5)))), t1))), (n, (d, ((e1, (e2, (e3, (e4, e5)))), t2)))))\n"
  "    case Nil{}, Con{m, mt}:\n      Empty.absurd(R, h)\n    case Con{fr, ft}, Nil{}:\n      Empty.absurd(R, h)\n\n")

OP = "C7.OP(open, B, fds, U)"
P("def OPD(+open: U32, +B: Nat, +fds: List<&2, M.Fd>, +U: Nat, h: " + OP + ", " + K(OP) + ") -> R:\n"
  "  match h:\n    case Inl{+e}:\n      k(Inl{e}, Inl{e})\n    case Inr{q}:\n      match q:\n        case (+o, q2):\n          match q2:\n            case (+e, +hb):\n"
  "              k(Inr{(o, (e, hb))}, Inr{(o, (e, hb))})\n\n")

NM = "C7.nmok(xs, ac)"
P("def NMD(+xs: List<&2, Tar.Nm>, +ac: List<&2, Fs.Acct>, h: " + NM + ", " + K(NM) + ") -> R:\n"
  "  match xs:\n    case Nil{}:\n      k(Unit{}, Unit{})\n    case Con{Tar.Nm{+id, +n}, +t}:\n      match h:\n        case (+e, ht):\n"
  "          NMD(t, ac, ht, R, t1 => t2 => k((e, t1), (e, t2)))\n\n")

CMTA = "w, U, B64, links, users, groups, tot, odev, xs, hl, fds"
CMT = "C7.CMT(" + CMTA + ")"
P("def CMTD(+w: Fs.World, +U: Nat, +B64: Nat, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +tot: U64.U64, +odev: U64.U64, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +fds: List<&2, M.Fd>, h: " + CMT + ", " + K(CMT) + ") -> R:\n"
  "  match h:\n    case (+e1, r1):\n      match r1:\n        case (+e2, r2):\n          match r2:\n            case (n1, r3):\n              match r3:\n                case (n2, r4):\n"
  "                  match r4:\n                    case (+e5, r5):\n                      match r5:\n                        case (+e6, r6):\n                          match r6:\n                            case (+e7, +e8):\n"
  "                              NMD(users, Fs.users(w), n1, R, u1 => u2 => NMD(groups, Fs.groups(w), n2, R, g1 => g2 => k((e1, (e2, (u1, (g1, (e5, (e6, (e7, e8))))))), (e1, (e2, (u2, (g2, (e5, (e6, (e7, e8))))))))))\n\n")

CM = "C7.CM(w, U, B64, sc, fds, mfs, xs, hl, B)"
P("def CMD(+w: Fs.World, +U: Nat, +B64: Nat, +sc: Tar.Sc, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, h: " + CM + ", " + K(CM) + ") -> R:\n"
  "  match sc:\n    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:\n"
  "      match h:\n        case (+hB, r1):\n          match r1:\n            case (fr, r2):\n              match r2:\n                case (op, cmt):\n"
  "                  FRD(frames, mfs, w, fds, B, U, fr, R, f1 => f2 => OPD(open, B, fds, U, op, R, o1 => o2 => CMTD(" + CMTA + ", cmt, R, c1 => c2 => k((hB, (f1, (o1, c1))), (hB, (f2, (o2, c2)))))))\n\n")

CW = "C7.CW(w, roots0, B40, roots, mfs, va)"
P("def CWD(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va, h: " + CW + ", " + K(CW) + ") -> R:\n"
  "  match h:\n    case (+e1, +e2):\n      k((e1, e2), (e1, e2))\n\n")

CI = "C7.CI(" + G5 + ", sc, bad, fds, mfs, xs, hl)"
P("def CID(" + W5 + ", +sc: Tar.Sc, +bad: Bool, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, h: " + CI + ", " + K(CI) + ") -> R:\n"
  "  match h:\n    case (cw, r1):\n      match r1:\n        case (+B, r2):\n          match r2:\n            case (cm, bh):\n"
  "              CWD(w, roots0, B40, Tar.sc_roots_of(sc), mfs, M.Va{xs, hl}, cw, R, w1 => w2 => CMD(w, U, B64, sc, fds, mfs, xs, hl, B, cm, R, m1 => m2 => "
  "BHD(bad, Wo.roots_hit(w, roots0), Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, R, b1 => b2 => k((w1, (B, (m1, b1))), (w2, (B, (m2, b2)))))))\n\n")

SPT = "C8.SPT(" + G5 + ", sc, bx, fds)"
P("def SPTD(" + W5 + ", " + SCF + ", h: " + SPT + ", " + K(SPT) + ") -> R:\n"
  "  match h:\n    case (+mfs, r1):\n      match r1:\n        case (+xs, r2):\n          match r2:\n            case (+hl, r3):\n              match r3:\n                case (ci, bk):\n"
  "                  CID(" + G5 + ", sc, Tar.bx_is_bad(bx), fds, mfs, xs, hl, ci, R, c1 => c2 => BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => k((mfs, (xs, (hl, (c1, b1)))), (mfs, (xs, (hl, (c2, b2)))))))\n\n")

SPN = "C8.SPN(" + G5 + ", sc, bx, fds)"
P("def SPND(" + W5 + ", " + SCF + ", h: " + SPN + ", " + K(SPN) + ") -> R:\n"
  "  match h:\n    case (+mfs, r1):\n      match r1:\n        case (+xs, r2):\n          match r2:\n            case (+hl, r3):\n              match r3:\n                case (cw, r4):\n"
  "                  match r4:\n                    case (+B, r5):\n                      match r5:\n                        case (cm, r6):\n                          match r6:\n                            case (+e, bk):\n"
  "                              CWD(w, roots0, B40, Tar.sc_roots_of(sc), mfs, M.Va{xs, hl}, cw, R, w1 => w2 => CMD(w, U, B64, sc, fds, mfs, xs, hl, B, cm, R, m1 => m2 => "
  "BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => k((mfs, (xs, (hl, (w1, (B, (m1, (e, b1))))))), (mfs, (xs, (hl, (w2, (B, (m2, (e, b2)))))))))))\n\n")

PK = "C8.PK(" + G5 + ", sc, bx, fds, mfs, xs, hl, B, p, i, g)"
P("def PKD(" + W5 + ", " + SCF + ", +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat, h: " + PK + ", " + K(PK) + ") -> R:\n"
  "  match h:\n    case (cw, r1):\n      match r1:\n        case (bh, r2):\n          match r2:\n            case (bk, +e):\n"
  "              CWD(w, roots0, B40, Tar.sc_roots_of(sc), C4.Mf{String.append(p, \"/\"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> mfs, M.vemit(True{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}), cw, R, w1 => w2 => "
  "BHD(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, R, h1 => h2 => BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => k((w1, (h1, (b1, e))), (w2, (h2, (b2, e)))))))\n\n")

PB = "C8.PB(" + G5 + ", sc, bx, fdc, i, path)"
P("def PBD(" + W5 + ", +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String, h: " + PB + ", " + K(PB) + ") -> R:\n"
  "  match h:\n    case (+mfs, r1):\n      match r1:\n        case (+xs, r2):\n          match r2:\n            case (+hl, r3):\n              match r3:\n                case (+B, r4):\n"
  "                  match r4:\n                    case (+g, r5):\n                      match r5:\n                        case (pk, cm):\n"
  "                          PKD(" + G5 + ", sc, bx, fdc, mfs, xs, hl, B, path, i, g, pk, R, p1 => p2 => CMD(w, U, B64, sc, fdc, mfs, xs, hl, B, cm, R, m1 => m2 => "
  "k((mfs, (xs, (hl, (B, (g, (p1, m1)))))), (mfs, (xs, (hl, (B, (g, (p2, m2)))))))))\n\n")

EO = "C8.em_ok(pm, x, w)"
P("def EOD(+pm: Tar.Pm, +x: Fs.Xe, +w: Fs.World, h: " + EO + ", " + K(EO) + ") -> R:\n"
  "  match x:\n    case Fs.Xe{e, +u, +g}:\n      match e:\n        case Fs.Ent{+p, +kd}:\n"
  "          match h:\n            case (+e1, r1):\n              match r1:\n                case (+e2, r2):\n                  match r2:\n                    case (+e3, r3):\n                      match r3:\n                        case (+e4, +e5):\n"
  "                          k((e1, (e2, (e3, (e4, e5)))), (e1, (e2, (e3, (e4, e5)))))\n\n")

DRF = "C8.DRF(w, fds, fd, size, at)"
P("def DRFD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +at: U64.U64, h: " + DRF + ", " + K(DRF) + ") -> R:\n"
  "  match h:\n    case (+i, r1):\n      match r1:\n        case (+m, r2):\n          match r2:\n            case (+data, r3):\n              match r3:\n                case (+e1, r4):\n"
  "                  match r4:\n                    case (+e2, r5):\n                      match r5:\n                        case (+e3, +e4):\n"
  "                          k((i, (m, (data, (e1, (e2, (e3, e4)))))), (i, (m, (data, (e1, (e2, (e3, e4)))))))\n\n")

DRZ = "C8.DRZ(w, fds, fd, size)"
P("def DRZD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, h: " + DRZ + ", " + K(DRZ) + ") -> R:\n"
  "  match h:\n    case Inl{+e}:\n      k(Inl{e}, Inl{e})\n    case Inr{d}:\n      DRFD(w, fds, fd, size, U64.zero(), d, R, d1 => d2 => k(Inr{d1}, Inr{d2}))\n\n")

EM = "C8.EM(" + G5 + ", sc, bx, fds, pm)"
P("def EMD(" + W5 + ", " + SCF + ", +pm: Tar.Pm, h: " + EM + ", " + K(EM) + ") -> R:\n"
  "  match sc:\n    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:\n"
  "      match h:\n        case (+mfs, r1):\n          match r1:\n            case (+xs, r2):\n              match r2:\n                case (+hl, r3):\n                  match r3:\n                    case (+B, r4):\n"
  "                      match r4:\n                        case (+x, r5):\n                          match r5:\n                            case (+fds1, r6):\n                              match r6:\n                                case (cw, r7):\n"
  "                                  match r7:\n                                    case (+e1, r8):\n                                      match r8:\n                                        case (fr, r9):\n                                          match r9:\n                                            case (cmt, r10):\n"
  "                                              match r10:\n                                                case (+e2, r11):\n                                                  match r11:\n                                                    case (bh, r12):\n"
  "                                                      match r12:\n                                                        case (bk, r13):\n                                                          match r13:\n                                                            case (eo, r14):\n"
  "                                                              match r14:\n                                                                case (dz, op):\n"
  "                                                                  CWD(w, roots0, B40, roots, mfs, M.Va{x <> xs, hl}, cw, R, w1 => w2 => FRD(frames, mfs, w, fds, B, U, fr, R, f1 => f2 => "
  "CMTD(w, U, B64, links, users, groups, tot, odev, xs, hl, fds1, cmt, R, c1 => c2 => BHD(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots), bh, R, h1 => h2 => "
  "BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => EOD(pm, x, w, eo, R, o1 => o2 => DRZD(w, fds, C8.pm_fd(pm), C8.pm_sz(pm), dz, R, z1 => z2 => OPD(C8.pm_fd(pm), B, fds, U, op, R, p1 => p2 => "
  "k((mfs, (xs, (hl, (B, (x, (fds1, (w1, (e1, (f1, (c1, (e2, (h1, (b1, (o1, (z1, p1))))))))))))))), (mfs, (xs, (hl, (B, (x, (fds1, (w2, (e1, (f2, (c2, (e2, (h2, (b2, (o2, (z2, p2))))))))))))))))))))))))\n\n")

# the package
P("# J twice, the state and the world handed back rebuilt\n")
P("def JP(" + W5 + ", -st: Tar.St, -a: Tar.Ans, -mw: Tar.Mw) -> Type:\n"
  "  Sigma<&1, &1, Tar.St, s => Sigma<&1, &1, Tar.Mw, m => Sigma<&1, &1, {s == st : Tar.St}, _ => Sigma<&1, &1, {m == mw : Tar.Mw}, _ =>\n"
  "  Sigma<&1, &1, C8.J(" + G5 + ", s, a, m), _ => C8.J(" + G5 + ", s, a, m)>>>>>\n\n")

P("def MK(" + W5 + ", s: Tar.St, -a: Tar.Ans, " + MWF + ", +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}, +hos: {Bool.and(C8.is_oqm(os), C8.ak(s, a)) == True{} : Bool},\n"
  "    x1: C8.JS(" + G5 + ", s, a, fds), x2: C8.JS(" + G5 + ", s, a, fds)) -> JP(" + G5 + ", s, a, " + MW + "):\n"
  "  (s, (" + MW + ", ({==}, ({==}, ((fds, (hps, (hos, x1))), (fds, (hps, (hos, x2))))))))\n\n")

MKA = "a, " + MWA + ", fds, hps, hos"
JSF = W5 + ", -a: Tar.Ans, " + MWF + ", +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}"


def JPT(st):
    return "JP(" + G5 + ", " + st + ", a, " + MW + ")"


# DI over a source, the source rebuilt
P("# DI twice, the source rebuilt (with imp(zd(src), d), handed on twice)\n")
DIT = "C8.DI(w, fds, s)"
P("def DIX(+w: Fs.World, +fds: List<&2, M.Fd>, src: Tar.Cs, h: C8.DI(w, fds, src), +d: Bool, +f: {C8.imp(C8.zd(src), d) == True{} : Bool}, -R: Tar.Cs -> Type, k: @s: Tar.Cs -> @x1: " + DIT + " -> @x2: " + DIT + " -> @f1: {C8.imp(C8.zd(s), d) == True{} : Bool} -> @f2: {C8.imp(C8.zd(s), d) == True{} : Bool} -> R(s)) -> R(src):\n"
  "  match src:\n    case Tar.CsNext{}:\n      k(Tar.CsNext{}, Unit{}, Unit{}, f, f)\n"
  "    case Tar.CsHead{+hh, +len, +fd, +size, +path}:\n      DRZD(w, fds, fd, size, h, R(Tar.CsHead{hh, len, fd, size, path}), x1 => x2 => k(Tar.CsHead{hh, len, fd, size, path}, x1, x2, f, f))\n"
  "    case Tar.CsData{+fd, +size, +at, +path}:\n      DRFD(w, fds, fd, size, at, h, R(Tar.CsData{fd, size, at, path}), x1 => x2 => k(Tar.CsData{fd, size, at, path}, x1, x2, f, f))\n"
  "    case Tar.CsPad{+left}:\n      k(Tar.CsPad{left}, Unit{}, Unit{}, f, f)\n"
  "    case Tar.CsZero{+left}:\n      k(Tar.CsZero{left}, Unit{}, Unit{}, f, f)\n"
  "    case Tar.CsDone{}:\n      k(Tar.CsDone{}, Unit{}, Unit{}, f, f)\n\n")

# JK per request
SCK = "Tar.SScan{K, sc, fuel, ob, bx}"


def sscan(kk):
    return "Tar.SScan{" + kk + ", sc, fuel, ob, bx}"


JKF = W5 + ", +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, " + JSF[len(W5) + 2:]
P("# a scan state, by its request\n")
P("def JKX(k: Tar.Sk, " + JKF + ", +hos: {Bool.and(C8.is_oqm(os), C8.sk_ok(k, a)) == True{} : Bool}, js: C8.JK(" + G5 + ", k, a, sc, bx, fds)) -> " + JPT(sscan("k")) + ":\n")
P("  match k:\n")


def mk(st, x1="x1", x2="x2"):
    return "MK(" + G5 + ", " + st + ", " + MKA + ", " + x1 + ", " + x2 + ")"


for kk, pat in [("KGo", "Tar.KGo{}"), ("KErr", "Tar.KErr{+line}")]:
    st = sscan(pat.replace("+", ""))
    P("    case " + pat + ":\n      SPTD(" + G5 + ", sc, bx, fds, js, " + JPT(st) + ", x1 => x2 => " + mk(st) + ")\n")
# KStat
st = sscan("Tar.KStat{d, name, path}")
R = JPT(st)
P("    case Tar.KStat{+d, +name, +path}:\n      match js:\n")
P("        case Inl{q}:\n")
I = "          "
for v in ["mfs", "xs", "hl", "B", "p", "i", "g"]:
    pass
P(I + "match q:\n" + I + "  case (+mfs, q1):\n" + I + "    match q1:\n" + I + "      case (+xs, q2):\n" + I + "        match q2:\n" + I + "          case (+hl, q3):\n")
I = I + " " * 12
P(I + "match q3:\n" + I + "  case (+B, q4):\n" + I + "    match q4:\n" + I + "      case (+p, q5):\n" + I + "        match q5:\n" + I + "          case (+i, q6):\n")
I = I + " " * 12
P(I + "match q6:\n" + I + "  case (+g, q7):\n" + I + "    match q7:\n" + I + "      case (pk, q8):\n" + I + "        match q8:\n" + I + "          case (cm, q9):\n")
I = I + " " * 12
P(I + "match q9:\n" + I + "  case (+dd, q10):\n" + I + "    match q10:\n" + I + "      case (+cc, q11):\n" + I + "        match q11:\n" + I + "          case (+e1, q12):\n")
I = I + " " * 12
P(I + "match q12:\n" + I + "  case (+e2, q13):\n" + I + "    match q13:\n" + I + "      case (+e3, ea):\n")
I = I + " " * 8
P(I + "PKD(" + G5 + ", sc, bx, fds, mfs, xs, hl, B, p, i, g, pk, " + R + ", p1 => p2 => CMD(w, U, B64, sc, fds, mfs, xs, hl, B, cm, " + R + ", m1 => m2 => "
  "EQK(Tar.Ans, a, C8.sti(w, i), ea, " + R + ", a1 => a2 => " + mk(st, "Inl{(mfs, (xs, (hl, (B, (p, (i, (g, (p1, (m1, (dd, (cc, (e1, (e2, (e3, a1))))))))))))))}", "Inl{(mfs, (xs, (hl, (B, (p, (i, (g, (p2, (m2, (dd, (cc, (e1, (e2, (e3, a2))))))))))))))}") + ")))\n")
P("        case Inr{q}:\n          match q:\n")
P("            case Inl{r}:\n              match r:\n                case (sp, r1):\n                  match r1:\n                    case (+e1, +e2):\n")
P("                      SPND(" + G5 + ", sc, bx, fds, sp, " + R + ", s1 => s2 => " + mk(st, "Inr{Inl{(s1, (e1, e2))}}", "Inr{Inl{(s2, (e1, e2))}}") + ")\n")
P("            case Inr{r}:\n              match r:\n                case (sp, r1):\n                  match r1:\n                    case (+e1, r2):\n                      match r2:\n                        case (+e2, ea):\n")
P("                          SPND(" + G5 + ", sc, bx, fds, sp, " + R + ", s1 => s2 => EQK(Tar.Ans, a, C8.sti(w, Fs.cwd(w)), ea, " + R + ", a1 => a2 => "
  + mk(st, "Inr{Inr{(s1, (e1, (e2, a1)))}}", "Inr{Inr{(s2, (e1, (e2, a2)))}}") + "))\n")


def nest(ind, pats):
    # nested matches over a right-nested tuple: pats = [p0, p1, ..., pn] (last two the final pair)
    r = []
    cur = "js"
    for idx in range(len(pats) - 2):
        r.append(" " * ind + "match " + cur + ":\n")
        nxt = "r" + str(idx)
        r.append(" " * ind + "  case (" + pats[idx] + ", " + nxt + "):\n")
        cur = nxt
        ind += 4
    r.append(" " * ind + "match " + cur + ":\n")
    r.append(" " * ind + "  case (" + pats[-2] + ", " + pats[-1] + "):\n")
    return "".join(r), ind + 4


def tup(xs):
    s = xs[-1]
    for x in reversed(xs[:-1]):
        s = "(" + x + ", " + s + ")"
    return s


def ofb(kname, kpat, kargs, pats, ansT, pbargs, wrap=lambda s: s, ind=6, jsv="js"):
    # a request whose JK is witnesses/equalities, an answer equality (ea) and PB (pb)
    st = sscan("Tar." + kname + "{" + kargs + "}")
    R = JPT(st)
    txt, i2 = nest(ind, pats)
    txt = txt.replace("match js:", "match " + jsv + ":", 1)
    names = [p.lstrip("+") for p in pats]
    t1 = tup([n if n != "ea" else "a1" for n in names]).replace("pb", "b1")
    t2 = tup([n if n != "ea" else "a2" for n in names]).replace("pb", "b2")
    body = (" " * i2 + "PBD(" + G5 + ", sc, bx, " + pbargs + ", pb, " + R + ", b1 => b2 => EQK(Tar.Ans, a, " + ansT + ", ea, " + R + ", a1 => a2 => "
            + mk(st, wrap(t1), wrap(t2)) + "))\n")
    return txt + body


P("    case Tar.KOpenF{+path}:\n")
P(ofb("KOpenF", "", "path", ["+fds1", "+i", "+m", "+data", "+e1", "+e2", "ea", "+e4", "pb"], "Tar.AKv{0, U32.from_nat(M.flen(fds1))}", "fds1, i, path"))
P("    case Tar.KFstat{+fd, +path}:\n")
P(ofb("KFstat", "", "fd, path", ["+fds1", "+i", "+m", "+data", "+e1", "+e2", "+e3", "ea", "+e5", "pb"], "C8.sti(w, i)", "fds1, i, path"))
P("    case Tar.KOpenD{+st, +path}:\n      match js:\n        case Inl{q}:\n")
P(ofb("KOpenD", "", "st, path", ["+fds1", "+i", "+m", "+ks", "+e1", "+e2", "ea", "+e4", "+e5", "pb"], "Tar.AKv{0, U32.from_nat(M.flen(fds1))}", "fds1, i, path", lambda s: "Inl{" + s + "}", 10, "q"))
st = sscan("Tar.KOpenD{st, path}")
P("        case Inr{q}:\n          match q:\n            case (sp, +e):\n              SPND(" + G5 + ", sc, bx, fds, sp, " + JPT(st) + ", s1 => s2 => " + mk(st, "Inr{(s1, e)}", "Inr{(s2, e)}") + ")\n")
P("    case Tar.KReadD{+st, +fd, +path}:\n")
P(ofb("KReadD", "", "st, fd, path", ["+fds1", "+i", "+m", "+ks", "+e1", "+e2", "+e3", "ea", "+e5", "+e6", "pb"], "Tar.ANames{0, Tar.strs(M.knames(ks))}", "fds1, i, path"))
P("    case Tar.KLink{+st, +path}:\n")
P(ofb("KLink", "", "st, path", ["+i", "+m", "+tg", "+e1", "+e2", "ea", "pb"], "Tar.AStr{0, tg}", "fds, i, path"))
st = sscan("Tar.KUser{pm}")
R = JPT(st)
P("    case Tar.KUser{+pm}:\n      match js:\n        case (em, ea):\n          EMD(" + G5 + ", sc, bx, fds, pm, em, " + R + ", m1 => m2 => EQK(Tar.Ans, a, Tar.AStr{0, M.acct_name(Fs.users(w), Tar.pm_uid(pm))}, ea, " + R + ", a1 => a2 => "
  + mk(st, "(m1, a1)", "(m2, a2)") + "))\n")
st = sscan("Tar.KGroup{pm, un}")
R = JPT(st)
P("    case Tar.KGroup{+pm, +un}:\n      match js:\n        case (em, r1):\n          match r1:\n            case (+e, ea):\n              EMD(" + G5 + ", sc, bx, fds, pm, em, " + R + ", m1 => m2 => EQK(Tar.Ans, a, Tar.AStr{0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm))}, ea, " + R + ", a1 => a2 => "
  + mk(st, "(m1, (e, a1))", "(m2, (e, a2))") + "))\n")
st = sscan("Tar.KEmit{h, fd, size, path}")
P("    case Tar.KEmit{h, fd, size, path}:\n      Empty.absurd(" + JPT(st) + ", js)\n\n")

# JS per state
P("# a state, by its kind\n")
P("def JSX(st: Tar.St, " + JSF + ", +hos: {Bool.and(C8.is_oqm(os), C8.ak(st, a)) == True{} : Bool}, js: C8.JS(" + G5 + ", st, a, fds)) -> " + JPT("st") + ":\n  match st:\n")


def fl(n, pre):
    return ", ".join(pre + str(i) for i in range(n))


ZF = "Tar.sc_done(sc)"
for (s, n) in gen_cr19.STS:
    if s == "SCrHead":
        st = "Tar.SCrHead{sc, bx}"
        P("    case Tar.SCrHead{+sc, +bx}:\n      SPTD(" + G5 + ", sc, bx, fds, js, " + JPT(st) + ", x1 => x2 => " + mk(st) + ")\n")
    elif s == "SScan":
        P("    case Tar.SScan{k, +sc, fuel, ob, +bx}:\n      JKX(k, " + G5 + ", sc, fuel, ob, bx, " + MKA + ", js)\n")
    elif s in ("SCRead", "SCRd"):
        if s == "SCRead":
            pat = "Tar.SCRead{fuel, more, src, +cap, +pos, +n, +path, +sc, +bx}"
            mkst = lambda v: "Tar.SCRead{fuel, more, " + v + ", cap, pos, n, path, sc, bx}"
        else:
            pat = "Tar.SCRd{fuel, more, src, arr, +cap, +pos, +sc, +bx}"
            mkst = lambda v: "Tar.SCRd{fuel, more, " + v + ", arr, cap, pos, sc, bx}"
        P("    case " + pat + ":\n      match js:\n        case (di, r1):\n          match r1:\n            case (sp, +ez):\n")
        P("              DIX(w, fds, src, di, " + ZF + ", ez, s => " + JPT(mkst("s")) + ", s => d1 => d2 => z1 => z2 => SPTD(" + G5 + ", sc, bx, fds, sp, " + JPT(mkst("s"))
          + ", t1 => t2 => " + mk(mkst("s"), "(d1, (t1, z1))", "(d2, (t2, z2))") + "))\n")
    elif s == "SCPlain":
        mkst = lambda v: "Tar.SCPlain{" + v + ", done, sc, bx}"
        P("    case Tar.SCPlain{src, done, +sc, +bx}:\n      match js:\n        case (di, r1):\n          match r1:\n            case (sp, r2):\n              match r2:\n                case (+ez, +ed):\n")
        P("                  DIX(w, fds, src, di, " + ZF + ", ez, s => " + JPT(mkst("s")) + ", s => d1 => d2 => z1 => z2 => SPTD(" + G5 + ", sc, bx, fds, sp, " + JPT(mkst("s"))
          + ", t1 => t2 => " + mk(mkst("s"), "(d1, (t1, (z1, ed)))", "(d2, (t2, (z2, ed)))") + "))\n")
    elif s == "SCParts":
        M3 = "match js:\n{I}  case (di, r1):\n{I}    match r1:\n{I}      case (sp, +ez):\n"
        P("    case Tar.SCParts{parts, kk, +sc, +bx}:\n      match kk:\n")
        st = "Tar.SCParts{parts, Tar.KaTrailer{}, sc, bx}"
        P("        case Tar.KaTrailer{}:\n          " + M3.format(I=" " * 10))
        P("                  SPTD(" + G5 + ", sc, bx, fds, sp, " + JPT(st) + ", t1 => t2 => " + mk(st, "(Unit{}, (t1, ez))", "(Unit{}, (t2, ez))") + ")\n")
        mkst = lambda v: "Tar.SCParts{parts, Tar.KaNext{" + v + ", dw}, sc, bx}"
        P("        case Tar.KaNext{src, dw}:\n          " + M3.format(I=" " * 10))
        P("                  DIX(w, fds, src, di, " + ZF + ", ez, s => " + JPT(mkst("s")) + ", s => d1 => d2 => z1 => z2 => SPTD(" + G5 + ", sc, bx, fds, sp, " + JPT(mkst("s"))
          + ", t1 => t2 => " + mk(mkst("s"), "(d1, (t1, z1))", "(d2, (t2, z2))") + "))\n")
    elif s == "SCTrail":
        st = "Tar.SCTrail{bx}"
        P("    case Tar.SCTrail{+bx}:\n      EQK(Bool, Bool.not(Tar.bx_is_bad(bx)), Wo.create_ok(w, roots0), js, " + JPT(st) + ", x1 => x2 => " + mk(st) + ")\n")
    else:
        st = "Tar." + s + "{" + fl(n, "f") + "}"
        P("    case " + st + ":\n      Empty.absurd(" + JPT(st) + ", js)\n")
P("\n")

P("# JDUP: J twice. Use: match JDUP(..) through a helper (s, (m, (es, (em, (j1, j2))))), rewrite the goal\n"
  "# with es : {s == st} and em : {m == mw} (%es : T(_) turns T(st) into T(s)), then j1 and j2 are J at (s, a, m).\n")
P("def JDUP(" + W5 + ", st: Tar.St, -a: Tar.Ans, mw: Tar.Mw, j: C8.J(" + G5 + ", st, a, mw)) -> JP(" + G5 + ", st, a, mw):\n"
  "  match mw:\n    case Tar.Mw{os, +ps, inp, out, +th, tr, ms, log}:\n      match j:\n        case (+fds, j1):\n          match j1:\n            case (+hps, j2):\n              match j2:\n                case (+hos, js):\n"
  "                  JSX(st, " + G5 + ", " + MKA + ", js)\n")

sys.stdout.write("".join(out))
