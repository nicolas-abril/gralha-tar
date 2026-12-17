# turns gen_xf10.py (tar x, OqM, file) into gen_lf8.py (tar t, OqY, file):
# ls8's oracle changes applied to xf10's source
import re, sys
t = open(sys.argv[1]).read()
def R(a, b, cnt=None):
    global t
    n = t.count(a)
    if n == 0:
        sys.exit("missing: " + a[:80])
    if cnt is not None and n != cnt:
        sys.exit(f"count {n} != {cnt}: " + a[:80])
    t = t.replace(a, b)
R("""# python3 proof/gen_xf10.py > proof/xf10.bend
# bridge-xfile, layer 10: the member data loop over the archive FILE (tar x
# of F), rl46's twin (generator copied from gen_rl46.py, bridge-real 15's,
# and changed): CFile{n, base, sz, ip} windows, xf7's WJF, xf4's
# PART_FILE/EMPTY_FILE; the archive's bytes are inp (hI: inp == B), each
# refill's read whole by xf3 FULLR.""",
"""# python3 proof/gen_lf8.py > proof/lf8.bend
# tar t of an archive FILE, layer 8: the member data loop over the file
# under OqY. Made from gen_xf10.py (tar x of a file, OqM) by
# x6's mk_gen_lf8.py with ls8's oracle changes (gen_ls8.py vs gen_rl46.py):
# the Mw is ls6's mwl (the log head's data D moves, nothing else), the
# windows ls6's WIN_*_Y, the refills lf7's PART_FILE_Y / EMPTY_FILE_Y.""")
R("""("v", "Bool"), ("w", "Fs.World"), ("fds", "List<&2, M.Fd>"), ("i", "Nat"), ("md", "U32"), ("t0", "U64.U64"),
       ("x0", "U32"), ("u0", "U32"), ("g0", "U32"), ("data", "List<&2, U32>"), ("inp", "List<&2, U32>"), ("sz", "U64.U64"), ("B", "List<&2, U32>"), ("iF", "Nat"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]""",
"""("v", "Bool"), ("ky", "U32"), ("ps", "M.Ps"), ("Ee", "Fs.Xe"), ("Lg", "List<&2, Fs.Xe>"), ("inp", "List<&2, U32>"), ("sz", "U64.U64"), ("B", "List<&2, U32>"),
       ("out", "List<&2, U32>"), ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"), ("rest", "List<&2, U32>"), ("DF", "List<&2, U32>")]""")
R("""       ("base", "U64.U64"), ("D", "List<&2, U32>"), ("tr", "List<&2, Ft.Ev>"),
       ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>")]""", """       ("base", "U64.U64"), ("D", "List<&2, U32>")]""")
R("""FIXH = [("hf", "{M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}"),
        ("hn", "{M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}"),
        ("hS",""", """FIXH = [("hS",""")
R("""def PS(V):
    return f"M.pr_ps(M.write(M.Ps{{w, fds}}, {FD}, {V['D']}))"
""", """LOG = "Con{Tar.xe_data(Ee, D), Lg}"
""")
R("""RL36.mwd(w, fds, {FD}, {V['D']}, inp, out, th, {V['tr']}, {V['ms']}, {V['log']}))")""", """L6.mwl(ky, ps, Ee, Lg, {V['D']}, inp, out, th, tr, ms))")""")
R("""def FINAL(f2, o2, t2, T2, n2, b2, tr2, ms2, log2, DFx="DF"):""", """def FINAL(f2, o2, t2, T2, n2, b2, DFx="DF"):""")
R("""f"Tar.Mw{{Tar.OqM{{}}, RL6.fmc(M.pr_ps(M.write(M.Ps{{w, fds}}, {FD}, {DFx})), {FD}, Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns), inp, out, th, {tr2}, {ms2}, {log2}}})")""",
  """f"L6.mwl(ky, ps, Ee, Lg, {DFx}, inp, out, th, tr, ms))")""")
for a in ['"tr2", "ms2", "log2"', "'tr2', 'ms2', 'log2'", '"tr3", "ms3", "log3"']:
    t = t.replace(", " + a, "")
R("""  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
""", "")
R("""True{{}} : Bool}}>>>>>>>>>>>>>>>

def MKDLT""", """True{{}} : Bool}}>>>>>>>>>>>>

def MKDLT""")
R(""", +tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>,
    +T2""", """,
    +T2""")
R("""(C, (f2, (o2, (tr2, (ms2, (log2, (T2, (t2, (n2, (base2, (e, (j, (aq2, (ae2, (na2, fu)))))))))))))))""", """(C, (f2, (o2, (T2, (t2, (n2, (base2, (e, (j, (aq2, (ae2, (na2, fu))))))))))))""")
for a in ["tr2, ms2, log2, ", "tr3, ms3, log3, "]:
    t = t.replace(a, "")
for a in ['"+tr2", "+ms2", "+log2", ', '"+tr3", "+ms3", "+log3", ']:
    t = t.replace(a, "")
R("""WDR = (f"RL36.WDR(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CFile{{n, base, sz, ip}}, x, v, {PS(V)}, inp, out, th, tr, ms, log)")""",
  """WDR = (f"L6.WDR_Y(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CFile{{n, base, sz, ip}}, x, v, ky, ps, inp, out, th, tr, ms, {LOG})")""")
R("""RL36.WIN_DONE(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CFile{{n, base, sz, ip}}, n, XF4.eof(sz, base, n), x, v, {PS(V)}, inp, out, th, tr, ms, log, {{==}}, {HL2}, hz)""",
  """L6.WIN_DONE_Y(f, o, fd, {MHA}, left, t, pad, Arr.AR.toArr(T), Tar.CFile{{n, base, sz, ip}}, n, XF4.eof(sz, base, n), x, v, ky, ps, inp, out, th, tr, ms, {LOG}, {{==}}, {HL2}, hz)""")
R("""WAR = f"RL36.WAR(T, f, o, fd, {MHA}, left, t, pad, Tar.CFile{{n, base, sz, ip}}, n, x, v, w, fds, D, inp, out, th, tr, ms, log)\"""",
  """WAR = f"L6.WAR_Y(T, f, o, fd, {MHA}, left, t, pad, Tar.CFile{{n, base, sz, ip}}, n, x, v, Ee, Lg, D, ky, ps, inp, out, th, tr, ms)\"""")
R("""RL36.WIN_ALL(T, f, o, fd, {MHA}, left, t, pad, Tar.CFile{{n, base, sz, ip}}, n, XF4.eof(sz, base, n), x, v, w, fds, i, md, t0, x0, u0, g0, data, D, inp, out, th, tr, ms, log, {{==}}, hf, hn, {HL2}, hz, hle)""",
  """L6.WIN_ALL_Y(T, f, o, fd, {MHA}, left, t, pad, Tar.CFile{{n, base, sz, ip}}, n, XF4.eof(sz, base, n), x, v, Ee, Lg, D, ky, ps, inp, out, th, tr, ms, {{==}}, {HL2}, hz, hle)""")
R("""ERT = f"XF4.ERT(T, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, {PS(V)}, inp, out, th, tr, ms, log, B)\"""",
  """ERT = f"LF7.ERT_FY(T, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, ky, ps, inp, out, th, tr, ms, {LOG}, B)\"""")
R("""XF4.EMPTY_FILE(T, hp, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, {PS(V)}, inp, out, th, tr, ms, log, {HL2}, hz, hr, he, B, {HFDW(V, 't')})""",
  """LF7.EMPTY_FILE_Y(T, hp, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, ky, ps, inp, out, th, tr, ms, {LOG}, {HL2}, hz, hr, he, B, {HFDW(V, 't')})""")
R("""ih(f2, o2, left, {TP}, {TTP}, {NP}, {BP_}, D, tr, ms, log, R,""", """ih(f2, o2, left, {TP}, {TTP}, {NP}, {BP_}, D, R,""")
R("""D=D2, tr="tr2", ms="ms2", log="log2")""", """D=D2)""")
R("""PRT = f"XF4.PRT(T, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, w, fds, D, inp, out, th, tr, ms, log, B)\"""",
  """PRT = f"LF7.PRT_FY(T, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, ky, ps, Ee, Lg, D, inp, out, th, tr, ms, B)\"""")
R("""XF4.PART_FILE(T, hp, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, D, inp, out, th, tr, ms, log, hf, hn, {HL2}, hz, hr, ha, he, B, {HFDW(VD2, 'n')})""",
  """LF7.PART_FILE_Y(T, hp, f, o, fd, {MH}, left, t, pad, n, base, sz, ip, x, v, ky, ps, Ee, Lg, D, inp, out, th, tr, ms, {HL2}, hz, hr, ha, he, B, {HFDW(VD2, 'n')})""")
R("""import ./rl6.bend as RL6
""", "")
R("""import ./rl44.bend as RL44
""", """import ./ls6.bend as L6
import ./lf7.bend as LF7
""")
# the generated file's header
i = t.index('P("""# GENERATED by proof/gen_xf10.py')
j = t.index("import Base", i)
t = t[:i] + '''P("""# GENERATED by proof/gen_lf8.py (python3 proof/gen_lf8.py > proof/lf8.bend)
# tar t of an archive FILE, layer 8: the member data loop over the file
# (CFile) under OqY, to the member's end: xf10's twin with ls8's Mw (ls6's
# mwl(ky, ps, Ee, Lg, D, ..): the log head xe_data(Ee, D) holds the data
# written so far; only D moves).
#   DL(k, ..): a look at WData{fd, mh, left, t, pad} over the window
#     toArr(T), CFile{n, base, sz, ip} with D written so far, the window
#     holding xf7 WJF(.., R ++ rest) of the file's bytes B with |R| == left
#     and D ++ R == DF, reaches the look at the next head WHead{t2 + pad}
#     over a window with WJF(.., rest), the log head xe_data(Ee, DF); the
#     machine reads the archive's bytes inp == B (hI), each refill whole
#     (xf3 FULLR); to_nat(sz) == |B| (hS), m8(B) == B (h8). Measure
#     nb(t < n) + 2 left < k, fuel lw(f, o) > 2 + 5k; it spends < 5k of lw.
#     base stays a multiple of 4 and hna holds (aq/ae/na in, aq2/ae2/na2 out).
#   Cases: left 0 (DONE, ls6 WIN_DONE_Y), all of it in the window (ALL,
#     WIN_ALL_Y + rl38 S_ALL), no room (EMP: lf7 EMPTY_FILE_Y, xf7 WJF_IN;
#     TLTF), part of it (PRT: lf7 PART_FILE_Y + S_PART + WJF_IN). At the
#     file's end (xf4 eof) the walk never refills (XE/XP: xf3 EOF_FILE,
#     rl38 S_EOF).
''' + t[j:]
R("""def k5(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+q:
      5n+k5(q)

def nb(b: Bool) -> Nat:
  match b:
    case True{}:
      0n
    case False{}:
      1n

""", "")
R("""import ./ls6.bend as L6
""", """import ./ls6.bend as L6
import ./ls8.bend as L8
""")
R('print("\\n".join(L))', """import re as _re
_o = "\\n".join(L)
_o = _re.sub(r"(?<![\\w.])(k5|nb)\\(", r"L8.\\1(", _o)
print(_o)""")
for bad in ["PS(", "w, fds", "RL36.mwd", "tr2", "log2", "OqM"]:
    if bad in t:
        print("left:", bad, file=sys.stderr)
sys.stdout.write(t)
