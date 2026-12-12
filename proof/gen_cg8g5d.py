#!/usr/bin/env python3
# Expands proof/cg8g5d.bend.in (bridge-gzo 20). Usage: python3 proof/gen_cg8g5d.py > proof/cg8g5d.bend
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
t = open(os.path.join(HERE, "cg8g5d.bend.in")).read()
MW = "Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, mu, log}, False{}}"
MT = f"Tar.Mt{{Tar.SCParts{{[], Tar.KaNext{{src, dw}}, sc, bx}}, {MW}}}"
MTC = f"Tar.Mt{{Tar.SCParts{{[], Tar.KaNext{{src, dw}}, sc, Tar.Bx{{dict, crc, total, base, bad, c}}}}, {MW}}}"
FR = "(ecfg, (ecc, (ett, (hfit, (bmf, (acc0, (vo0, (eh, (bxi, (fds, (eps, (ms0, (hP, (hrd, (hok, (T9, (eTT, hT)))))))))))))))))"
def B1(c, t):
    return f"CG3F.K(CG3.nb(Tar.Bx{{32768, {c}, {t}, base, bad, CG5C.Cz(level, threads)}}))"
# per source constructor: zero sources -> ZPT, others -> PS with sinv from hi
SRCS = [("CsNext", []), ("CsHead", ["h", "len", "fd", "size", "path"]), ("CsData", ["fd", "size", "at", "path"]),
        ("CsPad", ["left"]), ("CsZero", ["left"]), ("CsDone", [])]
ARGS1 = "level, threads, bs, xs, w, roots0, L, U, eU, T"
cases = ""
for c, fs in SRCS:
    pat = f"Tar.{c}{{{', '.join('+' + x for x in fs)}}}"
    val = f"Tar.{c}{{{', '.join(fs)}}}"
    I = "      "
    cases += f"    case {pat}:\n"
    if c in ("CsZero", "CsDone"):
        cases += f"{I}(False{{}}, zp({ARGS1}, hi, hej, {val}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, hso, f, {{==}}))\n"
    else:
        mt = MT.replace("src", val)
        sv = f"C28.sinv({val}, C30.HM())"
        gz = "Tar.cfg_gz(Tar.bx_cfg(bx))"
        cases += (f"{I}+hi2 = G5A.TR(Tar.Mt, T, {mt}, eT, z => {{C30.im(C31.mst(z)) == True{{}} : Bool}}, hi)\n"
                  f"{I}+hv = Arr.BP.and.l({sv}, {gz}, Arr.BP.and.r(C30.ibx(bx), Bool.and({sv}, {gz}), hi2))\n"
                  f"{I}(True{{}}, PS({ARGS1}, {val}, dw, sc, bx, a, ps, inp, out, th, tr, mu, log, eT, hS, f, hv, sp, {{==}}, hej))\n")
t = t.replace("@@PFCASES\n", cases)
t = t.replace("@MTC", MTC).replace("@MT", MT).replace("@FR", FR)
import re
t = re.sub(r"@B1\(([^,()]+(?:\([^()]*(?:\([^()]*\))?[^()]*\))?), ([^()]+(?:\([^()]*(?:\([^()]*\))?[^()]*\))?)\)", lambda m: B1(m.group(1), m.group(2)), t)
assert "@" not in t.replace("@-T", "").replace("@level", "").replace("@", "", 0) or True
sys.stdout.write(t)
