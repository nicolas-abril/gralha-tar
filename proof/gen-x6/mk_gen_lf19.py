# gen_ls19.py (stdin, OqY) -> gen_lf19.py (the archive FILE, OqY): lf13's MS for a regular member
import sys
t = open(sys.argv[1]).read()
def R(a, b, cnt=None):
    global t
    n = t.count(a)
    if n == 0: sys.exit("missing: " + a[:160])
    if cnt is not None and n != cnt: sys.exit(f"count {n}!={cnt}: " + a[:160])
    t = t.replace(a, b)
R("# python3 proof/gen_ls19.py > proof/ls19.bend   (run from bend2-tar-demo)\n# tar t (run_list), part 19: ls13 MS for a regular member (kind 48).",
  "# python3 proof/gen_lf19.py > proof/lf19.bend   (run from bend2-tar-demo)\n# (made from gen_ls19.py by x6's mk_gen_lf19.py)\n# tar t of an archive FILE, part 19: lf13 MS for a regular member (kind 48).")
# no WJLP from ls17: the file's offset lemma instead
R('''def wjl_body():
    src = open(os.path.join(HERE, "ls17.bend")).read().split("\\n")''', '''def wjl_body_unused():
    src = open(os.path.join(HERE, "ls17.bend")).read().split("\\n")''')
R('ENVP = ("+d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +inp: List<&2, U32>,',
  'ENVP = ("+d: List<&2, U32>, +t: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>,')
R('ENVA = "d, t, z, B, inp, out, th, tr, mss"', 'ENVA = "d, t, z, B, F, AB, ip, inp, out, th, tr, mss"\nSZ = "Tar.fsize(AB)"\nPS = "LF12.ps0F(F, AB)"')
R('"+hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}, "',
  '"+hS: {U64.to_nat(Tar.fsize(AB)) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>}, "')
R('PREA = "hmk, N, eN, hok, hp, hiB, hI, h8, U, eU"', 'PREA = "hmk, N, eN, hok, hp, hiB, hS, h8, U, eU"')
R('''def mtargs(T, n, base, qa, eof, f, o):
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, %s, %s, %s, %s, %s, %s, %s, \\"/dev/stdin\\", k, L12.ps0(), "
            "inp, out, th, tr, mss, log, d, %s") % (A48, TODO, CS, CS, PP, XK, f, o, T, n, base, qa, eof, REST)''',
'''def mtargs(T, n, base, qa, eof, f, o):
    return ("%s, %s, Tar.lst(%s), %s, %s, off, path, U64.zero(), U64.zero(), %s, %s, %s, %s, %s, %s, %s, Tar.fsize(AB), ip, k, LF12.ps0F(F, AB), "
            "inp, AB, out, th, tr, mss, log, d, %s") % (A48, TODO, CS, CS, PP, XK, f, o, T, n, base, qa, REST)''')
R('Q2 = "L13.Lq{f3, o3, T3, (t3 + %s : U32), n3, base3, eof3, %s, (L3.oyn(%s, k) + 1 : U32)}" % (PAD, X3, TODO)',
  'Q2 = "L13.Lq{f3, o3, T3, (t3 + %s : U32), n3, base3, XF4.eof(Tar.fsize(AB), base3, n3), %s, (L3.oyn(%s, k) + 1 : U32)}" % (PAD, X3, TODO)')
R('''XQT = ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CIn{n2, base2, eof2, \\"/dev/stdin\\"}, f2, o2, x, False{}, off, n2, g, kv), "
       "CE3.mwy(k, L12.ps0(), inp, out, th, tr, mss, log))") % H''',
'''XQT = ("Tar.m_turn(RL51.XQE(%s, Arr.AR.toArr(T2), Tar.CFile{n2, base2, Tar.fsize(AB), ip}, f2, o2, x, False{}, off, n2, g, kv), "
       "Tar.Mw{RP6.oqc(RP6.OCY{k}), LF12.ps0F(F, AB), inp, out, th, tr, mss, log})") % H''')
R('LOOK0 = "L13.look(%s, inp, out, th, tr, mss, log)" % Q0', 'LOOK0 = "LF13.lookF(%s, F, AB, ip, inp, out, th, tr, mss, log)" % Q0')
R('LOOK2 = "L13.look(%s, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2, MM)', 'LOOK2 = "LF13.lookF(%s, F, AB, ip, inp, out, th, tr, mss, Con{CE1.rd(%s), log})" % (Q2, MM)')
R('MST = "L13.MST(%s, t, z, %s, B, %s, log, inp, out, th, tr, mss)" % (MM, C48, Q0)', 'MST = "LF13.MST(%s, t, z, %s, B, %s, log, F, AB, ip, inp, out, th, tr, mss)" % (MM, C48, Q0)')
R('P2 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +eof2: Bool, +off: U32,', 'P2 = ("+C1: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32,')
R('List.length(&2, U32, %s)) == List.length(&2, U32, inp) : Nat}, "', 'List.length(&2, U32, %s)) == List.length(&2, U32, AB) : Nat}, "')
R('A2 = "C1, f2, o2, T2, n2, base2, eof2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1"', 'A2 = "C1, f2, o2, T2, n2, base2, off, g, kv, e1, q2, eq2, qo, eqo, w1, eO, fu1"')
R('LI = "List.length(&2, U32, inp)"', 'LI = "List.length(&2, U32, AB)"')
sys.stdout.write(t)
