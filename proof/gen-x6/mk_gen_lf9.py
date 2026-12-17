# gen_ls9.py (stdin, CIn) -> gen_lf9.py (archive file, CFile): the member's
# tail over the file under OqY (lf8 DL, xf7 WJF)
import sys
t = open(sys.argv[1]).read()
def R(a, b, cnt=None):
    global t
    n = t.count(a)
    if n == 0:
        sys.exit("missing: " + a[:100])
    if cnt is not None and n != cnt:
        sys.exit(f"count {n} != {cnt}: " + a[:100])
    t = t.replace(a, b)
R("""# python3 proof/gen_ls9.py > proof/ls9.bend
# bridge-list, layer 9: a regular member's tail at run level under OqY, from
# the walk's QEntry (x_begin's request, after wrap) to the look at the next
# head: the entry logged, the fs layer (ls4 MEM48 on ce8's driver, GY_W),
# the first write (ls6 FIRST_Y) and the data loop (ls8 DL).""",
"""# python3 proof/gen_lf9.py > proof/lf9.bend
# tar t of an archive FILE, layer 9: ls9's twin over the file (CFile{n,
# base, sz, ip}, xf7 WJF, lf8 DL). Made from gen_ls9.py by x6's
# mk_gen_lf9.py.""")
R('SRC = "Tar.CIn{n, base, eof, ip}"', 'SRC = "Tar.CFile{n, base, sz, ip}"')
R('BIN = "RL43.bin(inp, base, n)"', 'BIN = "RL43.bin(B, base, n)"')
R("""def FIN(f2, o2, t2, T2, n2, b2, e2):""", """def FIN(f2, o2, t2, T2, n2, b2):""")
R("""Tar.CIn{{{n2}, {b2}, {e2}, ip}}""", """Tar.CFile{{{n2}, {b2}, sz, ip}}""")
R("""+qa: Nat, +eof: Bool, +ip: String, +ky: U32, +ps: M.Ps, "
        f"+inp: {LU}, +out""", """+qa: Nat, +sz: U64.U64, +ip: U32, +ky: U32, +ps: M.Ps, "
        f"+inp: {LU}, +B: {LU}, +out""")
R("""base, qa, eof, ip, ky, ps, inp, out, th, tr, ms, log, R, rest")""", """base, qa, sz, ip, ky, ps, inp, B, out, th, tr, ms, log, R, rest")""")
R("""'base2', 'eof2')""", """'base2')""")
R("""Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, Bool, eof2 => \"""", """Sigma<&1, &1, U64.U64, base2 => \"""")
R("""RL45.WJ(T2, t2, n2, base2, eof2, inp, rest)""", """XF7.WJF(T2, t2, n2, base2, sz, B, rest)""")
R("""{{Bool.or(eof2, U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}""", """{{Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{{}} : Bool}}""")
R("""na2 => {FU}>>>>>>>>>>>>>")""", """na2 => {FU}>>>>>>>>>>>>")""")
R("""+base2: U64.U64, +eof2: Bool,""", """+base2: U64.U64,""")
R("""(C, (f2, (o2, (T2, (t2, (n2, (base2, (eof2, (e, (j, (qa2, (eq2, (na2, fu)))))))))))))""", """(C, (f2, (o2, (T2, (t2, (n2, (base2, (e, (j, (qa2, (eq2, (na2, fu))))))))))))""")
R("""Tar.xe_of({MH}), log, inp, out, th, tr, ms, rest, R\")""", """Tar.xe_of({MH}), log, inp, sz, B, out, th, tr, ms, rest, R\")""")
R("""DLV = f"{F1}, {O1}, {LP}, {T1}, T, n, base, qa, eof, {WB}\"""", """DLV = f"{F1}, {O1}, {LP}, {T1}, T, n, base, {WB}\"""")
R("""L8.DLT(""", """LF8.DLT(""")
R("""                            case (+base2, r7):
                              match r7:
                                case (+eof2, r8):
                                  match r8:
                                    case (+e4, r9):
                                      match r9:
                                        case (j, r10):
                                          match r10:
                                            case (+qa2, r11):
                                              match r11:
                                                case (+eq2, r12):
                                                  match r12:
                                                    case (+na2, +fu):\"\"\")
I = " " * 54""", """                            case (+base2, r8):
                              match r8:
                                case (+e4, r9):
                                  match r9:
                                    case (j, r10):
                                      match r10:
                                        case (+qa2, r11):
                                          match r11:
                                            case (+eq2, r12):
                                              match r12:
                                                case (+na2, +fu):\"\"\")
I = " " * 50""")
R("""f2, o2, T2, t2, n2, base2, eof2, ea, j, qa2, eq2, na2,""", """f2, o2, T2, t2, n2, base2, ea, j, qa2, eq2, na2,""")
HO = """    +hI: {{Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{{}} : Bool}}, +h8: {{RL40.m8(inp) == inp : {LU}}},"""
HN = """    +hS: {{U64.to_nat(sz) == List.length(&2, U32, B) : Nat}}, +h8: {{RL40.m8(B) == B : {LU}}}, +hI: {{inp == B : {LU}}},"""
R(HO, HN, 2)
R("""MT48.d({PA}, hr, hl, hd, hI, h8, hc""", """MT48.d({PA}, hr, hl, hd, hS, h8, hI, hc""")
R("""    hW: RL45.WJ(T, {S0P}, n, base, eof, inp, {APP('R', 'rest')}), +hQ: {{U64.to_nat(base) == RL41.dd(qa) : Nat}}, +na: {{Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{{}} : Bool}},""",
  """    hW: XF7.WJF(T, {S0P}, n, base, sz, B, {APP('R', 'rest')}), +hQ: {{U64.to_nat(base) == RL41.dd(qa) : Nat}}, +na: {{Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, Tar.wcap())) == True{{}} : Bool}},""")
R("""                  match w4:
                    case (+hB, he):""", """                  match w4:
                    case (+hfw, w5):
                      match w5:
                        case (+hlf, +hbs):""")
# re-indent the body under the two extra match levels
i = t.index("""                        case (+hlf, +hbs):\n""") + len("""                        case (+hlf, +hbs):\n""")
j = t.index('""")', i)
body = t[i:j]
body = "\n".join(("    " + l if l.strip() else l) for l in body.split("\n"))
t = t[:i] + body + t[j:]
R("""L8.DL({KK}, {DLA}, {DLV}, {DR}, hI, h8, RL45.MKWJ(T, {T1}, n, base, eof, inp, {APP(DR, 'rest')}, hp, s2, htn2, hN, hB, he), hQ, na, hR2,""",
  """LF8.DL({KK}, {DLA}, {DLV}, {DR}, hS, h8, hI, XF7.MKWJF(T, {T1}, n, base, sz, B, {APP(DR, 'rest')}, hp, s2, htn2, hN, hfw, hlf, hbs), qa, hQ, na, hR2,""")
R("""import ./ls8.bend as L8
""", """import ./ls8.bend as L8
import ./lf8.bend as LF8
import ./xf4.bend as XF4
import ./xf7.bend as XF7
""")
R("""P(f\"\"\"# GENERATED by proof/gen_ls9.py (python3 proof/gen_ls9.py > proof/ls9.bend)
# tar t (run_list), part 9: a regular member's tail at run level under OqY
# (stdin), from the walk's QEntry to the look at the next head.""",
"""P(f\"\"\"# GENERATED by proof/gen_lf9.py (python3 proof/gen_lf9.py > proof/lf9.bend)
# tar t of an archive FILE, part 9: a regular member's tail at run level
# under OqY over the file (ls9's twin: CFile{{n, base, sz, ip}} windows,
# xf7 WJF of the file's bytes B == inp, lf8 DL), from the walk's QEntry to
# the look at the next head. ls9's text otherwise:""")
sys.stdout.write(t)
