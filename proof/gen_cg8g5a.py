#!/usr/bin/env python3
# Expands proof/cg8g5a.bend.in (bridge-gzo 20). Usage: python3 proof/gen_cg8g5a.py > proof/cg8g5a.bend
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
t = open(os.path.join(HERE, "cg8g5a.bend.in")).read()
DS = "U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))"
RC = "Lk.rev_onto(R.carry(acc0), [])"
BX = "Tar.Bx{dict, crc, total, base, bad, CG5C.Cz(level, threads)}"
RES = (f"CG8C.LXF(Tar.m_turn(Tar.step(Tar.SCParts{{[], Tar.KaNext{{src, Arr.AR.toArr(Pk.packr(13n, {RC}))}}, sc, {BX}}}, Tar.AArr{{a}}), "
       f"Tar.Mw{{Tar.OqM{{}}, M.Ps{{w, fds}}, inp, out, th, tr, mu, log}}), M.Ps{{w, fds}}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, "
       f"CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr({DS}, {RC}), 8192n, "
       f"CG3F.K(CG3.nb(Tar.Bx{{32768, crc, total, base, bad, CG5C.Cz(level, threads)}})), U)")
LO2 = "".join(f"    case {k}n:\n      TK2(level, th, {k}, e, {{==}})\n" for k in range(16))
RES0 = RES.replace("KaNext{src,", "KaNext{_,")
t = t.replace("@RES0", RES0)
LXFTAIL = ("M.Ps{w, fds}, inp, out, CG7.vn(acc0, vo0), th, tr, mu, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), "
           f"Pk.packr({DS}, {RC}), 8192n, CG3F.K(CG3.nb(Tar.Bx{{32768, crc, total, base, bad, CG5C.Cz(level, threads)}})), U")
t = t.replace("@LXFTAIL", LXFTAIL)
t = t.replace("@@LO2\n", LO2).replace("@RES", RES).replace("@DS", DS)
sys.stdout.write(t)
