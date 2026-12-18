# LFG / LFUELG: ls27 LF and ls28 LFUELF with the run's first fuel f =
# xinner(a) for any a (xinner never computed: 2^20 <= xinner(a) by rl29 XGE)
import re
import os as _os; P = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..') + '/'
def grab(t, name):
    i = t.index("def " + name + "("); j = t.find("\n\n", i); return t[i:(j if j >= 0 else len(t))].rstrip()
def pref(body, alias, names):
    def rep(m):
        n = m.group(1)
        return (alias + "." + n + "(") if n in names else m.group(0)
    return re.sub(r"(?<![A-Za-z0-9_.])([A-Za-z0-9_][A-Za-z0-9_.]*)\(", rep, body)
l27 = open(P + 'ls27.bend').read()
lf = pref(grab(l27, "LF"), "L27", set(re.findall(r"^def ([A-Za-z0-9_.]+)\(", l27, re.M)))
lf = lf.replace("def L27.LF(", "def LFG(", 1)
lf = lf.replace("+o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})", "+o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +a: U64.U64)", 1)
lf = lf.replace("RL29.lw(Tar.xinner(o), o)) == True{} : Bool}:", "RL29.lw(Tar.xinner(a), o)) == True{} : Bool}:", 1)
lf = lf.replace("+h8 = Nt.lt.le(U64.up(20n, 1n), 8n, XI, L27.E8(), RL29.XGE(o, 20n, {==}))", "+XA = Tar.xinner(a)\n  +h8 = Nt.lt.le(U64.up(20n, 1n), 8n, XA, L27.E8(), RL29.XGE(a, 20n, {==}))")
lf = lf.replace("+f4 = Nt.lt.add2(8n, XI, ", "+f4 = Nt.lt.add2(8n, XA, ")
lf = lf.replace("RL29.lw(XI, o)", "RL29.lw(XA, o)")
l28 = open(P + 'ls28.bend').read()
lu = pref(grab(l28, "LFUELF"), "L28", set(re.findall(r"^def ([A-Za-z0-9_.]+)\(", l28, re.M)))
lu = lu.replace("def L28.LFUELF(", "def LFUELG(", 1)
lu = lu.replace("+o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})", "+o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +a: U64.U64)", 1)
lu = lu.replace("RL29.lw(Tar.xinner(o), o)", "RL29.lw(Tar.xinner(a), o)").replace("L27.LF(ms, z, hms, T, hT, o, ho)", "LFG(ms, z, hms, T, hT, o, ho, a)")
print("# ls27 LF at the first fuel xinner(a) (any a; xinner is never computed)\n" + lf + "\n\n# ls28 LFUELF at the first fuel xinner(a)\n" + lu + "\n")
