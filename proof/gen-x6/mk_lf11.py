import re, sys
s = open(sys.argv[1]).read()
hdr_end = s.index("import Base")
body = s[hdr_end:]
# drop END0.e / END0, FIN0/STT/STOPE/END.a reused from L11
def drop(name):
    global body
    m = re.search(r"\ndef %s\(.*?(?=\n# |\ndef |\Z)" % re.escape(name), body, re.S)
    assert m, name
    body = body[:m.start()] + body[m.end():]
for n in ["END0.e", "END0", "FIN0", "STT", "STOPE", "END.a"]:
    drop(n)
body = body.replace("Tar.CIn{n, base, eof, ip}", "Tar.CFile{n, base, sz, ip}")
body = body.replace("+eof: Bool, +ip: String", "+sz: U64.U64, +ip: U32")
body = re.sub(r"base, eof, ip, x", "base, sz, ip, x", body)
body = re.sub(r"END0\(f, o, T, n, base, sz, ip, x, ", "END0F(f, o, T, n, base, sz, ip, x, False{}, ", body)
body = re.sub(r"(?<![\w.])(FIN0|STT|STOPE|END\.a)\(", r"L11.\1(", body)
body = body.replace("import ./ls6.bend as L6\n", "import ./ls6.bend as L6\nimport ./ls11.bend as L11\nimport ./xf4.bend as XF4\n")
END0F = '''
# at WEnd over a file the walk ends: x_fin (xf26 END0F, copied)
def END0F.e(+f: Nat, +o: U64.U64, e: Bool, -a: Array<U32>, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(f, o, Tar.end_go(e, a, Tar.CFile{n, base, sz, ip}, f, o, x, v), x, v), mw) == Tar.m_turn(Tar.pl_go(f, o, Tar.AcGo{Tar.x_fin(x, "", f, o)}, x, v), mw) : Tar.Mt}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def END0F(f: Nat, +o: U64.U64, +T: Arr.D.BT, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: U32, +x: Tar.Xs, +v: Bool, -mw: Tar.Mw)
    -> {Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WEnd{}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), mw) == Tar.m_turn(Tar.x_fin(x, "", f, o), mw) : Tar.Mt}:
  match f:
    case 0n:
      END0F.e(0n, o, XF4.eof(sz, base, n), Arr.AR.toArr(T), n, base, sz, ip, x, v, mw)
    case 1n+q:
      END0F.e(1n+q, o, XF4.eof(sz, base, n), Arr.AR.toArr(T), n, base, sz, ip, x, v, mw)
'''
i = body.index("\n# the look at WEnd at fuel")
body = body[:i] + "\n" + END0F + body[i:]
out = '''# tar t of an archive FILE, part 11: ls11's end at run level under OqY
# over the file's windows CFile{n, base, sz, ip} (made by x6's mk_lf11.py):
# END0F (xf26's, copied), END / ENDT / ENDR.a / ENDR as ls11's; FIN0, STT,
# STOPE, END.a are ls11's.
''' + body
sys.stdout.write(out)
