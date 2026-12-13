#!/usr/bin/env python3
# cg8i3.bend: SEEDP_MK : G0I.SEEDPT() (bridge-gzo 26, from bridge-gzo 24's
# draft), a seeded batch's start with cg8g0's LXFP.
# usage: python3 proof/gen_cg8i3.py > proof/cg8i3.bend
import os
here = os.path.dirname(os.path.abspath(__file__))
cg8d = open(os.path.join(here, "cg8d.bend")).read()
a = cg8d.index("def PSEEDF(")
e = cg8d.find("\n\n", a)
body = cg8d[a:(e if e >= 0 else len(cg8d))].split("\n")
b = cg8d.index(")\n    -> CG8C.LXF(", a)
PPS = cg8d[a + len("def PSEEDF("):b]
c = b + len(")\n    -> ")
RES = "G0.LXFP(" + cg8d[c:cg8d.index(":\n", c)][len("CG8C.LXF("):]
pre = [l.replace("CG8C.LXF(", "G0.LXFP(") for l in body if l.lstrip().startswith(("-MW =", "%Equal.sym"))]
assert len(pre) == 3, len(pre)

# the generic seeded fill (config C, limit L, batch bx, sink position pp)
D = "U32.to_nat(Tar.cfg_depth(C))"
SNK = f"CE4.snk({D}, acc, pp)"
T0 = f"Pk.packr({D}, acc)"
KB = "CG3F.K(CG3.nb(bx))"
MW = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}"
MWv = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, vo, th, tr, mu, log}"
FA = f"M.Ps{{w, fds}}, inp, out, vo, th, tr, mu, log, w, roots0, C, L, {T0}, N, {KB}, U"
def LXFP(tm): return f"G0.LXFP({tm}, {FA})"
def V(s): return f"Lk.rev_onto(acc, CE4.cb({s}, d))"
def CN(cf, bx): return f"Tar.cf_next({cf}, sc, {bx}, Tar.sc_done(sc))"
def GO(s, l="L"): return f"Tar.cf_go(16384n, True{{}}, {s}, {SNK}, {l})"
GP = ("+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +sc: Tar.Sc, +bx: Tar.Bx, "
      f"+hd: {{Nat.is_lt({D}, 32n) == True{{}} : Bool}}, +h2: {{Nat.is_lt(2n+{D}, 32n) == True{{}} : Bool}}, "
      f"+hBL: {{Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd({D})) == True{{}} : Bool}}, "
      "+hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == \"/dev/stdout\" : String}, "
      "+hgz: {Tar.cfg_gz(Tar.bx_cfg(bx)) == True{} : Bool}, +ec: {Tar.bx_cfg(CG3.nb(bx)) == C : Tar.Cfg}, "
      "+eL: {Tar.bx_limit(bx) == L : U32}, +eLn: {Tar.bx_limit(CG3.nb(bx)) == L : U32}, +hC: {Tar.cfg_chk(Tar.bx_cfg(CG3.nb(bx))) == True{} : Bool}, "
      "+acc: List<&2, U32>, +pp: U32, +hP: {U32.to_nat(pp) == Pk.lenn(acc) : Nat}, +hl: {Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{} : Bool}, "
      "+fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, "
      "+ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +z: Nat")
GA = "w, roots0, C, L, sc, bx, hd, h2, hBL, hg, hout, hgz, ec, eL, eLn, hC, acc, pp, hP, hl, fds, inp, out, vo, th, tr, mu, log, ms, xs, d, z"
def SP(s, hsd="hs: CE4.srcok({s}, d, L), ", pl="+"):
    return (f"tie: CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), +hb: {{BL.bytes_ok({V(s)}) == True{{}} : Bool}}, +ho: {{Lk.rev_onto(vo, {V(s)}) == CE2.plain(ms, z) : List<&2, U32>}}, "
            + hsd.format(s=s) +
            f"dds: CE9.dd(w, fds, {s}, d), " + ("+zks: {z == 0n : Nat}, " if pl else f"zks: CE9.zk({s}, z), ") + 
            f"+hk1: {{CG3T.cfk({GO(s)}, L) == True{{}} : Bool}}, "
            f"ksc: CE9.SCK(w, roots0, C, {D}, L, sc, CG3.nb(bx), fds, inp, vo, th, tr, mu, log), "
            f"+N: Nat, +hN: {{Nat.double(Nat.double(N)) == Pk.lenn(acc) : Nat}}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}, "
            "hej: @hc: {Tar.sc_done(sc) == True{} : Bool} -> Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ => {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>")
def P(s):
    return (f"cf => CE5.R(cf, {D}, d, {V(s)}, L) -> CE9.OM(w, roots0, C, {D}, L, Tar.m_turn({CN('cf', 'CG3.nb(bx)')}, {MWv})) -> "
            f"CG3F.FG({CN('cf', 'CG3.nb(bx)')}, {D}, {T0}, N, L, {KB}, U) -> {{CG3T.cfk(cf, L) == True{{}} : Bool}} -> "
            f"CG3G2.CR(cf, {D}, {T0}, N, L) -> {LXFP(f'Tar.m_turn({CN('cf', 'bx')}, {MW})')}")

# (source, pattern fields, srcok destructure, srcok rebuilt, HO proof, dd copy)
cases = [("Tar.CsNext{}", "", None, "Unit{}", "{==}", "u"),
         ("Tar.CsHead{h, len, fd, size, path}", "+h, +len, +fd, +size, +path", "(+x0, (+x1, (+x2, +x3)))", "(x0, (x1, (x2, x3)))", "CG8D.HOH(h, len, fd, size, path, L, U, eU, x0, x2)", "h"),
         ("Tar.CsData{fd, size, at, path}", "+fd, +size, +at, +path", "(+x0, +x1)", "(x0, x1)", "{==}", "p"),
         ("Tar.CsPad{left}", "+left", None, "Unit{}", "{==}", "u")]

o = [f"""# tar_entries, create half, gzip (bridge-gzo 26, from bridge-gzo 24's draft),
# step 8i3: SEEDP_MK, cg8i0's SEEDPT proved: a seeded batch's start (the
# SCParts{{[], KaNext{{src, dw}}, ..}} step: cr_seed -> cr_resume(src, snk(D, rc,
# 32768), sc, Bx{{32768, ..}})) has cg8g0's LXFP when src is not a zero source.
# cg8d PSEEDF's route to cr_resume, then per source SK.* (generic in the
# config C, limit L, batch bx and position pp: a closed config would let a
# conversion run the fill on the packed sink): ce9 CFDK keeps the fill open
# and its continuation takes the end cf with rf and R, cg5c OPLS's O and cg8d
# BSF's frame at the image move (along cr_resume's unfolding), cfk, and
# cg3g2 CFW's fill frame CR; cg8i2 CFLX makes LXFP
# (TL: PRE from TIE / ho at z = 0 and SEEDPT's hej).
# (Generated by gen_cg8i3.py.)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./cc.bend as CC
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce4.bend as CE4
import ./ce5.bend as CE5
import ./ce9.bend as CE9
import ./ce19.bend as CE19
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg3g.bend as CG3G
import ./cg3g2.bend as CG3G2
import ./cg3t.bend as CG3T
import ./cg5.bend as CG5
import ./cg5c.bend as CG5C
import ./cg8d.bend as CG8D
import ./cr7.bend as C7
import ./cg8g0.bend as G0
import ./cg8i0.bend as G0I
import ./cg8i2.bend as G8I2

# a copy of TIE
def TIEC(+w: Fs.World, +roots0: List<&2, String>, +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +tot: U64.U64, t: CE9.TIE(w, roots0, ms, xs, tot))
    -> Pair(CE9.TIE(w, roots0, ms, xs, tot), CE9.TIE(w, roots0, ms, xs, tot)):
  match t:
    case (+pre, (+e1, (+e2, (+e3, (+e4, (+e5, +e6)))))):
      ((pre, (e1, (e2, (e3, (e4, (e5, e6)))))), (pre, (e1, (e2, (e3, (e4, (e5, e6)))))))

def DDR(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +d: List<&2, U32>, q: Sigma<&1, &1, CE9.pd(w, fds, fd, d), _ => CE9.pd(w, fds, fd, d)>)
    -> Pair(Either<&1, &1, {{U64.is_zero(size) == True{{}} : Bool}}, CE9.pd(w, fds, fd, d)>, Either<&1, &1, {{U64.is_zero(size) == True{{}} : Bool}}, CE9.pd(w, fds, fd, d)>):
  match q:
    case (p1, p2):
      (Inr{{p1}}, Inr{{p2}})

# a copy of a head's dd
def DDH(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +d: List<&2, U32>, hd: Either<&1, &1, {{U64.is_zero(size) == True{{}} : Bool}}, CE9.pd(w, fds, fd, d)>)
    -> Pair(Either<&1, &1, {{U64.is_zero(size) == True{{}} : Bool}}, CE9.pd(w, fds, fd, d)>, Either<&1, &1, {{U64.is_zero(size) == True{{}} : Bool}}, CE9.pd(w, fds, fd, d)>):
  match hd:
    case Inl{{+e}}:
      (Inl{{e}}, Inl{{e}})
    case Inr{{p}}:
      DDR(w, fds, fd, size, d, CE9.PDUP(w, fds, fd, d, p))
"""]

TY = {"h": "String", "len": "U32", "fd": "U32", "size": "U64.U64", "path": "String", "at": "U64.U64", "left": "U32"}
for s, fp, hpat, hsv, hoh, ddk in cases:
    nm = s.split("{")[0].split(".")[1]
    ft = ", ".join(f"{x.strip()}: {TY[x.strip()[1:]]}" for x in fp.split(",")) if fp else ""
    TT = "tt: Pair(CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)))"
    DDT = f"CE9.dd(w, fds, {s}, d)"
    sp2 = SP(s).replace("tie: CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc))", TT)
    if ddk != "u":
        sp2 = sp2.replace(f"dds: {DDT}", f"dp: Pair({DDT}, {DDT})")
    fa = (fp.replace("+", "") + ", ") if fp else ""
    cp = {"u": "dds", "h": "DDH(w, fds, fd, size, d, dds)", "p": "CE9.PDUP(w, fds, fd, d, dds)"}[ddk]
    o.append(f"""
def SK2.{nm}({ft + ', ' if ft else ''}{GP}, {sp2})
    -> {LXFP(f'Tar.m_turn(Tar.cr_resume({s}, {SNK}, sc, bx), {MW})')}:""")
    o.append("  match tt:\n    case (t1, t2):")
    ind = "      "
    if hpat:
        o.append(f"{ind}match hs:\n{ind}  case {hpat}:")
        ind += "    "
    dd1, dd2 = "Unit{}", "Unit{}"
    if ddk != "u":
        o.append(f"{ind}match dp:\n{ind}  case (dd1, dd2):")
        ind += "    "
        dd1, dd2 = "dd1", "dd2"
    G = GO(s)
    ind = ind[:-4]
    o.append(f"""{ind}    +en = Equal.cong(U32, Tar.Go, l => {CN(GO(s, 'l'), 'CG3.nb(bx)')}, Tar.bx_limit(CG3.nb(bx)), L, eLn)
{ind}    +e = Equal.cong(U32, Tar.Go, l => {CN(GO(s, 'l'), 'bx')}, Tar.bx_limit(bx), L, eL)
{ind}    om0 = CG5.TRG(Tar.Go, Tar.cr_resume({s}, {SNK}, sc, CG3.nb(bx)), {CN(G, 'CG3.nb(bx)')}, en, g => CE9.OM(w, roots0, C, {D}, L, Tar.m_turn(g, {MWv})),
{ind}      CG5C.OPLS({s}, w, roots0, C, L, hd, h2, hBL, hg, hout, sc, CG3.nb(bx), fds, inp, vo, th, tr, mu, log, ms, xs, d, z, acc, pp, hP, hl, t1, ec, eLn, hb, ho, {hsv}, {dd1}, zks, ksc))
{ind}    fg0 = CG5.TRG(Tar.Go, Tar.cr_resume({s}, {SNK}, sc, CG3.nb(bx)), {CN(G, 'CG3.nb(bx)')}, en, g => CG3F.FG(g, {D}, {T0}, N, L, {KB}, U),
{ind}      CG8D.BSF({D}, L, U, eU, hd, h2, hBL, {s}, acc, pp, N, sc, bx, hP, hN, hl, {hoh}, eLn, hC))
{ind}    +eq = Equal.trans(Nat, N, Pk.q4(Nat.double(Nat.double(N))), Pk.q4(U32.to_nat(pp)), Equal.sym(Nat, Pk.q4(Nat.double(Nat.double(N))), N, Pk.q4.c0(N)),
{ind}      Equal.cong(Nat, Nat, q => Pk.q4(q), Nat.double(Nat.double(N)), U32.to_nat(pp), Equal.trans(Nat, Nat.double(Nat.double(N)), Pk.lenn(acc), U32.to_nat(pp), hN, Equal.sym(Nat, U32.to_nat(pp), Pk.lenn(acc), hP))))
{ind}    +hq = Nt.le.rwb(N, N, Pk.q4(U32.to_nat(pp)), eq, Nt.le.refl(N))
{ind}    cr0 = CG3G2.CFW({D}, {T0}, N, L, U, eU, hd, h2, hBL, 16384n, True{{}}, {s}, {T0}, pp, Pk.packr.perf({D}, acc), CG3G.WFR({D}, {T0}, N), hq, hl, {hoh})
{ind}    lx = CE9.CFDK(16384n, True{{}}, {s}, {SNK}, L, w, fds, d, z, {P(s)},
{ind}      cf => f => rr => om => fg => hk => cr => G8I2.CFLX(cf, w, roots0, C, L, fds, inp, out, vo, th, tr, mu, log, {T0}, N, {KB}, U, hd, h2, hBL, sc, bx, hgz,
{ind}        ms, xs, d, {V(s)}, z, t2, hb, ho, zks, rr, f, hk, om, fg, hej, cr),
{ind}      {dd2}, zks)(CE5.CFG({D}, d, {V(s)}, L, hd, h2, hBL, 16384n, True{{}}, {s}, acc, pp, hP, hl, {hsv}, {{==}}))(om0)(fg0)(hk1)(cr0)
{ind}    CG5.TRG(Tar.Go, {CN(G, 'bx')}, Tar.cr_resume({s}, {SNK}, sc, bx), Equal.sym(Tar.Go, Tar.cr_resume({s}, {SNK}, sc, bx), {CN(G, 'bx')}, e), g => {LXFP(f'Tar.m_turn(g, {MW})')}, lx)""")
    o.append(f"""
def SK.{nm}({ft + ', ' if ft else ''}{GP}, {SP(s)})
    -> {LXFP(f'Tar.m_turn(Tar.cr_resume({s}, {SNK}, sc, bx), {MW})')}:
  SK2.{nm}({fa}{GA}, TIEC(w, roots0, ms, xs, Tar.sc_tot(sc), tie), hb, ho, hs, {cp}, zks, hk1, ksc, N, hN, U, eU, hej)""")

# dispatch on the source
o.append(f"""
def SK(src: Tar.Cs, {GP}, {SP('src', 'hs: CE4.srcok({s}, d, L), ', '')}, +hnz: {{G0.zcs(src) == False{{}} : Bool}})
    -> {LXFP(f'Tar.m_turn(Tar.cr_resume(src, {SNK}, sc, bx), {MW})')}:
  match src:""")
A = f"{GA}, tie, hb, ho, hs, dds, zks, hk1, ksc, N, hN, U, eU, hej"
for s, fp, hpat, hsv, hoh, ddk in cases:
    nm = s.split("{")[0].split(".")[1]
    sp = s if not fp else s.split("{")[0] + "{" + fp + "}"
    args = (fp.replace("+", "") + ", ") if fp else ""
    o.append(f"    case {sp}:\n      SK.{nm}({args}{A})")
for zc in ["Tar.CsZero{+left}", "Tar.CsDone{}"]:
    zt = zc.replace("+", "")
    o.append(f"    case {zc}:\n      Arr.C1.Bool.clash.ft({LXFP(f'Tar.m_turn(Tar.cr_resume({zt}, {SNK}, sc, bx), {MW})')}, Equal.sym(Bool, True{{}}, False{{}}, hnz))")

# the seeded batch: PSEEDF's rewrites, then SK at C0, L1, Bx{32768, ..}, pp = 32768
C0 = "CE19.C0(level, threads)"
D0 = f"U32.to_nat(Tar.cfg_depth({C0}))"
L1 = "CG5C.L1(level, threads)"
BX = "Tar.Bx{32768, crc, total, base, bad, CG5C.Cz(level, threads)}"
FA0 = f"M.Ps{{w, fds}}, inp, out, vo, th, tr, mu, log, w, roots0, {C0}, {L1}, Pk.packr({D0}, rc), N, CG3F.K(CG3.nb({BX})), U"
o.append(f"""
# cg8d PSEEDF's route to cr_resume(src, snk(D, rc, 32768), sc, Bx{{32768, ..}})
def SEEDP({PPS}, +hnz: {{G0.zcs(src) == False{{}} : Bool}},
    hej: @hc: {{Tar.sc_done(sc) == True{{}} : Bool}} -> Sigma<&1, &1, {{Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}}, _ => {{C7.rfit(CE9.F(w, roots0)) == True{{}} : Bool}}>)
    -> {RES}:
""" + "\n".join(pre) + f"""
  %Equal.sym(Words.Sink, Words.Sink{{Arr.AR.toArr(Pk.packr({D0}, rc)), Tar.cfg_cap(CG5C.Cz(level, threads)), 32768}}, CE4.snk({D0}, rc, 32768), Equal.cong(U32, Words.Sink, c => Words.Sink{{Arr.AR.toArr(Pk.packr({D0}, rc)), c, 32768}}, Tar.cfg_cap(CG5C.Cz(level, threads)), U32.shln(1, {D0}), hcap)) : G0.LXFP(Tar.m_turn(Tar.cr_resume(src, _, sc, {BX}), MW), {FA0})
  SK(src, w, roots0, {C0}, {L1}, sc, {BX}, hd, h2, hBL, {{==}}, {{==}}, {{==}}, {{==}}, {{==}}, {{==}}, {{==}}, rc, 32768,
    Equal.trans(Nat, U32.to_nat(32768), 32768n, Pk.lenn(rc), Pk.eq.true(U32.to_nat(32768), 32768n, {{==}}), Equal.sym(Nat, Pk.lenn(rc), 32768n, hn)), hl,
    fds, inp, out, vo, th, tr, mu, log, ms, xs, d, z, tie, hb, ho, hs, dds, zks, hk1, ksc, N, hN, U, eU, hej, hnz)

def SEEDP_MK() -> G0I.SEEDPT():
  src => rc => sc => dict => crc => total => base => bad => a => w => roots0 => level => threads => hd => h2 => hBL => hl => hcap => hD => h30 => hn => fds => inp => out => vo => th => tr => mu => log => ms => xs => d => z => tie => hb => ho => hs => dds => zks => hk1 => ksc => N => hN => U => eU => hnz => hej =>
    SEEDP(src, rc, sc, dict, crc, total, base, bad, a, w, roots0, level, threads, hd, h2, hBL, hl, hcap, hD, h30, hn, fds, inp, out, vo, th, tr, mu, log, ms, xs, d, z, tie, hb, ho, hs, dds, zks, hk1, ksc, N, hN, U, eU, hnz, hej)
""")
print("\n".join(o), end="")
