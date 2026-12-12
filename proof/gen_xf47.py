#!/usr/bin/env python3
# python3 proof/gen_xf47.py > proof/xf47.bend
# bridge-xfile 16, layer 47: XG15.GMS for a REGULAR member (kind 48) over
# the gzip'd archive FILE (kb True) at ANY v: xg49 GMS48Z's twin, made from
# gen_xg49.py by the replacements below. The fs layer is RL114.FKDW48 (xf39
# FKDW at Fk48 / fcq, at the walk's iF); the archive's frame before the data
# is xf38 FXR, the data loop is xf46 DATAZ (hF from xf8 HF_WRITE), and the
# frame at the next look xf30 FXP (hF there xf8 WFX).
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
S = open(os.path.join(here, "gen_xg49.py")).read()
S = S[:S.rindex("sys.stdout.write")]

def R(a, b, cnt=1):
    global S
    k = S.count(a)
    assert k == cnt, (k, a[:140])
    S = S.replace(a, b)

R("d('IP', '\"/dev/stdin\"')", "d('IP', 'ip')")
R("+eU2: {U64.up(32n, 1n) == U : Nat}, +F0: RL79.Fr, '", "+eU2: {U64.up(32n, 1n) == U : Nat}, +F0: RL79.Fr, +ip: String, '")
R("'+hu0: {M.acct_id(RL79.fr_us(F0), \"\") == None{} : Maybe<&2, U32>}, +hg0: {M.acct_id(RL79.fr_gs(F0), \"\") == None{} : Maybe<&2, U32>}')",
  "'+hu0: {M.acct_id(RL79.fr_us(F0), \"\") == None{} : Maybe<&2, U32>}, +hg0: {M.acct_id(RL79.fr_gs(F0), \"\") == None{} : Maybe<&2, U32>}, '\n"
  "        '+hn: {String.eq(ip, \"/dev/stdin\") == False{} : Bool}, +hc: {M.cname_ok(Hs.utf8(ip)) == True{} : Bool}, +hxc: {XF32.xcn(CE1.rd($MM)) == True{} : Bool}')")
R("d('CA', 'v, $HA, d, hd, tl, zz, U, eU, eU2, F0, inp, z, D, out, th, N0, eN, ok, mok, hm, hl0, kb, gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0')",
  "d('CA', 'v, $HA, d, hd, tl, zz, U, eU, eU2, F0, ip, inp, z, D, out, th, N0, eN, ok, mok, hm, hl0, kb, gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0, hn, hc, hxc')")
R("False{}, $IP", "True{}, $IP", 7)
R("XG3.GQ<False{}", "XG3.GQ<True{}")
R("XG6.fsrc(False{}, ps, $IP, inp)", "XG6.fsrc(True{}, ps, $IP, inp)")
R("XG8.GLT(False{}", "XG8.GLT(True{}", 2)
R("XG8.GLK(False{}", "XG8.GLK(True{}", 2)
R("XG3.GQT(False{}", "XG3.GQT(True{}")
R("d('FKT', 'RL116.FKDB($HA, d, X, U, v, $VK, $GG)')", "d('FKT', 'XF39.FKDW($HA, d, X, U, v, RL100.Fk48(U, path), $GG, iF)')")
# the X part
R("'+fb: ' + LT('Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd($MM)), RL53.dresX(X)))', 'U') + ', +hf: ' + LT('Nat.add($COST, A)', '$W0'))",
  "'+fb: ' + LT('Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd($MM)), RL53.dresX(X)))', 'U') + ', +hf: ' + LT('Nat.add($COST, A)', '$W0') + ', '\n"
  "        '+tm: {F39.tame_e(CE1.rd($MM), F6.xw(X)) == True{} : Bool}, +iF: Nat, +hk0: {M.kfind(M.kids_of(M.nget(Fs.nodes(M.ps_w(ps)), Fs.cwd(M.ps_w(ps)))), Hs.utf8(ip)) == Some{iF} : Maybe<&2, Nat>}, +hb0: {Tar.node_bytes(M.nget(Fs.nodes(M.ps_w(ps)), iF)) == Some{z} : Maybe<&2, List<&2, U32>>}, +ew: {M.ps_w(ps) == F6.xw(X) : Fs.World}, '\n        '+hw0: {XF8.fdw_ok(M.ps_fds(ps), iF) == True{} : Bool}, +hnF: {Nat.is_lt(iF, M.nlen(Fs.nodes(M.ps_w(ps)))) == True{} : Bool}')")
R("d('XA', 'X, hx, hF, fb, hf')", "d('XA', 'X, hx, hF, fb, hf, tm, iF, hk0, hb0, ew, hw0, hnF')")
# the frame and source fact at the next look, carried from .f to .e
R("+fu2: ' + LT('$L2', '1n+Nat.add(N, $L3)'))\nd('FRA', 'rx2, hx2, fb2, hc2, hN, fu2')",
  "+fu2: ' + LT('$L2', '1n+Nat.add(N, $L3)') + ', '\n"
  "        'gt3: Sigma<&1, &1, {XG6.fsrc(True{}, $PS3, $IP, inp) == Some{z} : Maybe<&2, List<&2, U32>>}, hF => XG15.gfx(True{}, $PS3, $IP, z)>')\n"
  "d('FRA', 'rx2, hx2, fb2, hc2, hN, fu2, gt3')")
R("(rx2, (hx2, (hF, Unit{})))", "(rx2, (hx2, gt3))")
# .f: FSRDW (fw last), FXR before the data, FXP after it
R("fr: RL116.FSRDB($HA, d, Arr.AR.toArr(T2), ''' + SRC('g1') + ''', f2, o2, x, off, n2, gg, kv, ps, inp, out, th, tr, ms, log, X, v, $VK, $GG))",
  "fr: XF39.FSRDW($HA, d, Arr.AR.toArr(T2), ''' + SRC('g1') + ''', f2, o2, x, off, n2, gg, kv, ps, inp, out, th, tr, ms, log, X, v, RL100.Fk48(U, path), $GG, iF))")
R("""                                                                                                  +hL = XG46.K5L($KK, A, $W3, hL0)
""", """                                                                                                  +hL = XG46.K5L($KK, A, $W3, hL0)
""")
R("inp, z, D, out, th, $REST, d, A, gzv, hz, {==}, hF, hI, eA, hfd, hn,", "inp, z, D, out, th, $REST, d, A, gzv, hz, hn, iF, hc, FXK(w2, fds2, Hs.utf8(ip), iF, z, XF38.FXR(CE1.rd($MM), X, ps, w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm($H), ns, 0), Hs.utf8(ip), iF, z, (hk0, (hb0, hw0)), ew, tm, hxc, ew2, fw)), FXB(w2, fds2, Hs.utf8(ip), iF, z, XF38.FXR(CE1.rd($MM), X, ps, w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm($H), ns, 0), Hs.utf8(ip), iF, z, (hk0, (hb0, hw0)), ew, tm, hxc, ew2, fw)), FXV(w2, fds2, Hs.utf8(ip), iF, z, XF38.FXR(CE1.rd($MM), X, ps, w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm($H), ns, 0), Hs.utf8(ip), iF, z, (hk0, (hb0, hw0)), ew, tm, hxc, ew2, fw)), hI, eA, hfd, hnd,")
R("case (+hn, r19):", "case (+hnd, r19):")
R("XG45.DATAZ(", "XF46.DATAZ(")
R("dz: XG45.DZT(", "dz: XF46.DZT(")
# .d2: FK''s hw / hu from FX
R("fsp = fk(x, ps, rx, hx, fb)", "fsp = fk(x, ps, rx, hx, fb, hw0, hnF)")
# .k: gfx and RX unpacked; the provider at iF
R("+hf: ''' + LT('Nat.add($COST, A)', 'XG15.gpot(q)') + ''', fk: $FKT)",
  "+hf: ''' + LT('Nat.add($COST, A)', 'XG15.gpot(q)') + ''', +tm: {F39.tame_e(CE1.rd($MM), F6.xw(X)) == True{} : Bool}, fkp: @+iF: Nat -> $FKT)")
R("GMS48Z.h($CA, $QA, gs, $XA, rx, fk,\n", "GMS48Z.h($CA, $QA, gs, $XA, (ew, rb), fkp(iF),\n")
R("XG26.HXZF(f, o, t, T, n, eof, gs, b, c, True{}, $IP, x, v, RP6.OCM{}, ps, inp, z, D, out, th, tr, ms, log, $H, $Q, gzv, hz, {==}, hF,",
  "XG26.HXZF(f, o, t, T, n, eof, gs, b, c, True{}, $IP, x, v, RP6.OCM{}, ps, inp, z, D, out, th, tr, ms, log, $H, $Q, gzv, hz, hn, hF,")
R("q => gs => X => i => tm => fb => hf => hw => GMS48Z.k($CA, px, q, gs, X, i, fb, hf, RL119.FK48(v, $HA, d, U, eU2, hcc, hcn, F0, hu0, hg0, X, tm, hw))",
  "q => gs => X => i => tm => fb => hf => hw => GMS48Z.k($CA, px, q, gs, X, i, fb, hf, tm, iF => RL114.FKDW48($HA, d, U, eU2, hcc, hcn, F0, hu0, hg0, X, tm, hw, v, iF))")
R("# Exported: the member step (xg15 GMS) for a regular member over the gzip'd standard input, at v\ndef GMS48Z(",
  "# Exported: the member step (xg15 GMS) for a regular member over the gzip'd archive file, at v\ndef GMS48ZF(")
# header, imports, the small lemmas
i0 = S.index("P('''# GENERATED by proof/gen_xg49.py")
i1 = S.index("import Base", i0)
S = S[:i0] + "P('''# GENERATED by proof/gen_xf47.py (python3 proof/gen_xf47.py > proof/xf47.bend)\n" + '''# bridge-xfile 16, layer 47: XF47.GMS48ZF -- the tar x member step (xg15 GMS,
# kb True, ip the archive's name) for a REGULAR member (kind 48) over the
# gzip'd archive FILE at ANY verbose flag v: xg49 GMS48Z's twin (generated
# from gen_xg49.py):
#   GMS48ZF(v, path, mode, uid, gid, size, mtime, ns, uname, gname, link, maj,
#     min, d, hd, tl, zz, U, eU, eU2, F0, ip, inp, z, D, out, th, N0, eN, ok,
#     mok, hm, hl0, kb, gzv, hz, hI, A, eA, hcc, hcn, hu0, hg0, hn: ip is not
#     "/dev/stdin", hc: cname_ok(utf8 ip), hxc: xf32 xcn(rd(Mm{H48, d})),
#     px: XG26.PXZ(H48, d ++ (zeros(padding size) ++ plain(tl, zz)), 3 + pc H48,
#       True, ip, inp, z, D, out, th))
#     : XG15.GMS(Mm{H48, d}, tl, zz, RL100.cr(pc H48, vn(v, Fk48(U, path)),
#       fcq(U, ini(comps path)), size), U, A, F0, True, ip, v, inp, z, D, out, th).
#   Route: xg49's, with GINV's gfx (iF, FX(ps, utf8 ip, iF, z)) giving the fs
#   layer RL114.FKDW48 (at iF) its hw / hu (xf33 NBL); FX before the data by
#   xf38 FXR (fw from FSRDW), the data by xf46 DATAZ with FX's parts
#   (FXK / FXB / FXV; xf45 takes xf8 HF_WRITE at every data written so far), FX at rl58 PSF by FXPF (xf30
#   FXP), hF there by xf8 WFX.
''' + S[i1:]
R("import ./rl116.bend as RL116\nimport ./rl119.bend as RL119\n", "import ./rl114.bend as RL114\n")
R("import ./xg45.bend as XG45\n", "import ./xf46.bend as XF46\nimport ./xf8.bend as XF8\nimport ./xf30.bend as XF30\nimport ./xf32.bend as XF32\nimport ./xf33.bend as XF33\nimport ./xf38.bend as XF38\nimport ./xf39.bend as XF39\nimport ../hdr.bend as Hs\n")
R("\n# The member step, in stages\n", '''
# Exported: FX's parts (the archive's slot, bytes and no writer) at Ps{w, fds}
def FXK(+w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(M.Ps{w, fds}, F, iF, B))
    -> {M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F) == Some{iF} : Maybe<&2, Nat>}:
  match fx:
    case (+hk, f1):
      hk

def FXB(+w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(M.Ps{w, fds}, F, iF, B))
    -> {Tar.node_bytes(M.nget(Fs.nodes(w), iF)) == Some{B} : Maybe<&2, List<&2, U32>>}:
  match fx:
    case (+hk, f1):
      match f1:
        case (+hb, +hw):
          hb

def FXV(+w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(M.Ps{w, fds}, F, iF, B))
    -> {XF8.fdw_ok(fds, iF) == True{} : Bool}:
  match fx:
    case (+hk, f1):
      match f1:
        case (+hb, +hw):
          hw

# Exported: GINV's source fact and frame (kb True) from FX
def GT(+ps: M.Ps, +ip: String, +inp: List<&2, U32>, +iF: Nat, +B: List<&2, U32>, +hc: {M.cname_ok(Hs.utf8(ip)) == True{} : Bool}, fx: XF8.FX(ps, Hs.utf8(ip), iF, B))
    -> Sigma<&1, &1, {XG6.fsrc(True{}, ps, ip, inp) == Some{B} : Maybe<&2, List<&2, U32>>}, hF => XG15.gfx(True{}, ps, ip, B)>:
  match fx:
    case (+hk, f1):
      match f1:
        case (+hb, +hw):
          (XF8.WFX(ps, Hs.utf8(ip), iF, B, hc, (hk, (hb, hw))), (iF, (hk, (hb, hw))))

# Exported: FX at rl58 PSF from FX at Ps{w, fds} (xf30 FXP)
def FXPF(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>, +x2: Tar.Xs, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(M.Ps{w, fds}, F, iF, B))
    -> XF8.FX(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), F, iF, B):
  match fx:
    case (+hk, f1):
      match f1:
        case (+hb, +hw):
          XF30.FXP(w, fds, fd, d, x2, uid, gid, mode, mtime, ns, F, iF, B, hk, hb, hw)

# The member step, in stages
''')

S_FIX = [('def RWF($HP, +d: List<&2, U32>, +T2:', 'def RWF($HP, +ip: String, +d: List<&2, U32>, +T2:'), ('RWF($HA, d, T2,', 'RWF($HA, ip, d, T2,')]

for _a, _b in S_FIX:
    assert S.count(_a) == 1, _a
    S = S.replace(_a, _b)

ns = {"__file__": os.path.join(here, "gen_xg49.py")}
exec(S, ns)
text = "".join(ns["out"])

def wrap(text, defname, anchor, old, new_head):
    i = text.index("\ndef " + defname + "(")
    j = text.find("\ndef ", i + 1)
    if j < 0: j = len(text)
    blk = text[i:j]
    lines = blk.split("\n")
    k = [n for n, l in enumerate(lines) if l.strip() == anchor]
    assert len(k) == 1, (defname, anchor, len(k))
    k = k[0]
    ind = len(lines[k]) - len(lines[k].lstrip())
    lines[k] = " " * ind + old
    m = k + 1
    while m < len(lines) and (lines[m].strip() == "" or len(lines[m]) - len(lines[m].lstrip()) > ind):
        m += 1
    while m > k + 1 and lines[m - 1].strip() == "":
        m -= 1
    extra = 2 * len(new_head)
    head = [" " * (ind + 2 + 2 * n) + h for n, h in enumerate(new_head)]
    body = [(" " * extra + l) if l.strip() else l for l in lines[k + 1:m]]
    lines = lines[:k + 1] + head + body + lines[m:]
    return text[:i] + "\n".join(lines) + text[j:]

def in_def(text, defname, a, b, cnt=1):
    i = text.index("\ndef " + defname + "(")
    j = text.find("\ndef ", i + 1)
    if j < 0: j = len(text)
    blk = text[i:j]
    assert blk.count(a) == cnt, (defname, blk.count(a), a[:100])
    return text[:i] + blk.replace(a, b) + text[j:]

text = in_def(text, "GMS48Z.f", "case (rx2, r20):", "case (rxq, r20):")
text = wrap(text, "GMS48Z.f", "case (rxq, r20):", "case (rxq, r20):", ["match rxq:", "case (+ew2, +rb2):"])
text = wrap(text, "GMS48Z.f", "case (+hN, +fu2):", "case (+hN, r24):", ["match r24:", "case (+fu2, +fw):"])
text = in_def(text, "GMS48Z.f", "rx2, hx2, fb2, hc2, hN, fu2, gt3", "(ew2, rb2), hx2, fb2, hc2, hN, fu2, GT(RL58.PSF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0)), ip, inp, iF, z, hc, FXPF(w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0), Hs.utf8(ip), iF, z, XF38.FXR(CE1.rd(CE1.Mm{Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}, d}), X, ps, w2, fds2, fd, d, x2, U2, G2, (mode .&. 4095 : U32), mtime, Hd.pick(M.needm(Hd.Mh{path, 48, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}), ns, 0), Hs.utf8(ip), iF, z, (hk0, (hb0, hw0)), ew, tm, hxc, ew2, fw)))")
text = wrap(text, "GMS48Z.k", "case (rx, i5):", "case (rx, i5):", ["match rx:", "case (+ew, +rb):"])
text = wrap(text, "GMS48Z.k", "case (+hF, fx):", "case (+hF, gfx):", ["match gfx:", "case (+iF, fx):", "match fx:", "case (+hk0, fx1):", "match fx1:", "case (+hb0, +hw0):"])
text = in_def(text, "GMS48Z.k", "tm, iF, hk0, hb0, ew, hw0, hnF, (ew, rb), fkp(iF)", "tm, iF, hk0, hb0, ew, hw0, XF33.NBL(Fs.nodes(M.ps_w(ps)), iF, z, hb0), (ew, rb), fkp(iF)")
sys.stdout.write(text)
