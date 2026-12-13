#!/usr/bin/env python3
# python3 proof/gen_xf48.py > proof/xf48.bend
# bridge-xfile 16, layer 48: the member dispatch of tar x over the gzip'd
# archive FILE (xg51's twin, kb True, ip the archive's name), made from
# gen_xg51.py by the replacements below: each size-0 kind's step is xf44
# GMSZF with its closed FK' provider (bridge-real 29's RL132-135 / RL139
# FKW<k>), the regular member's step xf47 GMS48ZF (closed: RL114.FKDW48
# inside), so no kp parameter is left; px is the only open hypothesis.
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
S = open(os.path.join(here, "gen_xg51.py")).read()
S = S[:S.rindex('print("\\n".join(out))')]

def R(a, b, cnt=1):
    global S
    k = S.count(a)
    assert k == cnt, (k, a[:140])
    S = S.replace(a, b)

R('IO = "+inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32"\nIOA = "inp, z, D, out, th"',
  'IO = "+ip: String, +inp: List<&2, U32>, +z: List<&2, U32>, +D: List<&2, U32>, +out: List<&2, U32>, +th: U32"\nIOA = "ip, inp, z, D, out, th"\n'
  'HN = "{String.eq(ip, \\"/dev/stdin\\") == False{} : Bool}"\nHC = "{M.cname_ok(Hs.utf8(ip)) == True{} : Bool}"')
R('f"+gzv: {GZV}, +hz: {HZ}, +hI: {HI}, +eA: {EA}, +hu0: {HU0}, +hg0: {HG0}, k48: K48Z(v)")',
  'f"+gzv: {GZV}, +hz: {HZ}, +hI: {HI}, +eA: {EA}, +hu0: {HU0}, +hg0: {HG0}, +hn: {HN}, +hc: {HC}")')
R('CARGS = "v, t, zz, U, eU, eU2, A, F0, inp, z, D, out, th, gzv, hz, hI, eA, hu0, hg0, k48"',
  'CARGS = "v, t, zz, U, eU, eU2, A, F0, ip, inp, z, D, out, th, gzv, hz, hI, eA, hu0, hg0, hn, hc"')
R('False{{}}, \\"/dev/stdin\\", inp, z, D, out, th)"', 'True{{}}, ip, inp, z, D, out, th)"')
R('False{{}}, \\"/dev/stdin\\", v, inp, z, D, out, th)"', 'True{{}}, ip, v, inp, z, D, out, th)"')
R('False{{}}, "/dev/stdin", v, {IOA}', 'True{{}}, ip, v, inp, z, D, out, th', 7)
# header
i0 = S.index('p("""# bridge-xgx 3, layer 51')
i1 = S.index('p("""import Base')
S = S[:i0] + '''p("""# bridge-xfile 16, layer 48: the member dispatch of tar x over the gzip'd
# archive FILE (xg51's twin into xg15 GHYP at kb True, ip the archive's name;
# generated from gen_xg51.py). Every mokm member gets xg15 GMS at ONE cost
# RL95.cx(pc h, U, path, link, sz) and its frame fact RL79.PRS: kok splits k
# (48..54); each size-0 kind's step is xf44 GMSZF with its FK' provider
# (RL132.FKW54, RL133.FKW50, RL134.FKW51/52, RL135.FKW53, RL139.FKW49; the
# hard link's htc and xcn from tame at each state, RL95.HTCM), xcn per kind
# from hcc / hcn (XCN<k>, xf36's text); the regular member's is xf47 GMS48ZF.
#   PXL(ms, zz, ip, inp, z, D, out, th): the per-member xg26 PXZ (kb True, ip).
#   HYPXZF(ms, zz, U, eU, eU2, A, F0, v, ip, inp, z, D, out, th, gzv, hz, hI,
#     eA, hu0, hg0, hn, hc, px: PXL(ms, ..), hms, hax)
#     : XG15.GHYP(ms, RL95.csx(ms, U), zz, U, A, F0, True, ip, v, inp, z, D, out, th).""")
''' + S[i1:]
R("import ./xg42.bend as XG42\n", "import ./xf44.bend as XF44\nimport ./xf47.bend as XF47\nimport ./xf32.bend as XF32\nimport ./rl132.bend as RL132\nimport ./rl133.bend as RL133\nimport ./rl134.bend as RL134\nimport ./rl135.bend as RL135\nimport ./rl139.bend as RL139\nimport ../hdr.bend as Hs\n")
# no K48Z / KPZ: the regular member's step is closed
i0 = S.index("# K48Z: the regular member's gz step")
i1 = S.index("# small lemmas: rl96's text (UPC .. MOK)")
S = S[:i0] + S[i1:]
# xcn per kind (xf36's / xf35's text)
R("# GMS at a larger cost\n", '''xf36 = open(os.path.join(HERE, "xf36.bend")).read()
p(xf36[xf36.index("# xf32 xcn of a size-0 member"):xf36.index("# the hard link's file step")].rstrip() + "\\n")
xf35 = open(os.path.join(HERE, "xf35.bend")).read()
p(xf35[xf35.index("def XCN48("):xf35.index("\\n\\n", xf35.index("def XCN48("))].rstrip() + "\\n")

# GMS at a larger cost
''')
# the size-0 kinds' steps: GMSZF + provider
old_bs = '''{pre}  XG42.GMS{K}Z(v, {F0A}, t, zz, U, eU, eU2, F0, {IOA}, N0, {{==}}, CGH.HOKM(N0, {{==}}, {Hk}, [], mk), mok,
    LS25.MHF({K}, {{==}}), hl0, LS25.KBF({K}, {{==}}), gzv, hz, hI, A, eA, {hnul}hcc, hcn, hu0, hg0, px)
"""'''
new_bs = '''{pre}{bsbody}
"""'''
R(old_bs, new_bs)
R('''    # the kind's step at its own cost (a separate def, as xg33 BZS<K>)''',
'''    FkK = f"Nat.add(2n, Nat.add(2n, {Pf}))" if K != 49 else "RL100.Fk49(U, path, link)"
    GK = "RL90.G53(U, Tar.comps(path))" if K == 53 else "RL70.fcq(U, Tar.ini(Tar.comps(path)))"
    prov = {54: "RL132.FKW54", 50: "RL133.FKW50", 51: "RL134.FKW51", 52: "RL134.FKW52", 53: "RL135.FKW53", 49: "RL139.FKW49"}[K]
    gm = (f"XF44.GMSZF(path, {K}, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, t, zz, U, eU, A, F0, ip, v, inp, z, D, out, th, N0, {{==}}, CGH.HOKM(N0, {{==}}, {Hk}, [], mk), mok,\\n"
          f"    LS25.MHF({K}, {{==}}), hl0, LS25.KBF({K}, {{==}}), gzv, hz, hI, eA, {FkK}, {GK}, hn, hc, ")
    if K == 49:
        HT = "RL95.HTCM(path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min, mok, F6.xw(%s), %s)"
        bsbody = ("  +q => gs => +X => i => +tm => +fb => +hf => +hw =>\\n    " + gm.replace("\\n", "\\n    ")
                  + f"XCN49({F0A}, hcc, hcn, {HT % ('X', 'tm')}), px,\\n"
                  + f"      X2 => tm2 => hw2 => iF => {prov}({F0A}, U, eU2, hcc, hcn, {HT % ('X2', 'tm2')}, F0, hu0, hg0, X2, tm2, hw2, v, iF))(q, gs, X, i, tm, fb, hf, hw)")
    else:
        bsbody = ("  " + gm + f"XCN{K}({F0A}, hcc, hcn), px,\\n"
                  + f"    X => tm => hw => iF => {prov}({F0A}, U, eU2, {hnul}hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF))")
    # the kind's step at its own cost (a separate def, as xg33 BZS<K>)''')
# the regular member: xf47 GMS48ZF
R('''  k48(path, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hd, t, zz, U, eU, eU2, F0, {IOA}, N0, {{==}}, CGH.HOKM(N0, {{==}}, {H48v}, d, mk), mok,
    LS25.MHF(48, {{==}}), hl0, LS25.KBF(48, {{==}}), gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0, px)''',
  '''  XF47.GMS48ZF(v, path, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hd, t, zz, U, eU, eU2, F0, {IOA}, N0, {{==}}, CGH.HOKM(N0, {{==}}, {H48v}, d, mk), mok,
    LS25.MHF(48, {{==}}), hl0, LS25.KBF(48, {{==}}), gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0, hn, hc, XCN48(path, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, hcc, hcn), px)''')
# the list: no kp
i0 = S.index("# Exported: the regular member's step, one copy per member (a Pi value is used once)")
i1 = S.index("# Exported: the streamed heads, one per member")
S = S[:i0] + S[i1:]
R("+hu0: {HU0}, +hg0: {HG0}, kp: KPZ(ms, v), px: PXL(ms, zz, {IOA}),", "+hu0: {HU0}, +hg0: {HG0}, +hn: {HN}, +hc: {HC}, px: PXL(ms, zz, {IOA}),")
R('''              match kp:
                case (k48, kt):
                  match px:
                    case (p1, pr):
                      +M0 : CE1.Mm = {MM('k', 'sz', 'd')}
                      HYPX.p(M0, t, {CX('k', 'sz')}, RL95.csx(t, U), zz, U, A, F0, v, {IOA},
                        HYPM({FARGS}, {CARGS}, hms, hax, p1),
                        HYPXZ(t, zz, U, eU, eU2, A, F0, v, {IOA}, gzv, hz, hI, eA, hu0, hg0, kt, pr,
                          Arr.BP.and.r(CE21.mokm(M0), CE21.msok(t), hms), Arr.BP.and.r(KE8.xq(CE1.rd(M0)), KE8.allx(CE2.rdall(t)), hax)))''',
  '''              match px:
                case (p1, pr):
                  +M0 : CE1.Mm = {MM('k', 'sz', 'd')}
                  HYPX.p(M0, t, {CX('k', 'sz')}, RL95.csx(t, U), zz, U, A, F0, v, {IOA},
                    HYPM({FARGS}, {CARGS}, hms, hax, p1),
                    HYPXZF(t, zz, U, eU, eU2, A, F0, v, {IOA}, gzv, hz, hI, eA, hu0, hg0, hn, hc, pr,
                      Arr.BP.and.r(CE21.mokm(M0), CE21.msok(t), hms), Arr.BP.and.r(KE8.xq(CE1.rd(M0)), KE8.allx(CE2.rdall(t)), hax)))''')
R("# Exported: xg15 GHYP at RL95.csx(ms, U)\ndef HYPXZ(", "# Exported: xg15 GHYP at RL95.csx(ms, U)\ndef HYPXZF(")
S = S.replace('p("# GENERATED by proof/gen_xg51.py (python3 proof/gen_xg51.py > proof/xg51.bend)")',
              'p("# GENERATED by proof/gen_xf48.py (python3 proof/gen_xf48.py > proof/xf48.bend)")')

ns = {"__file__": os.path.join(here, "gen_xg51.py")}
exec(S, ns)
sys.stdout.write("\n".join(ns["out"]) + "\n")
