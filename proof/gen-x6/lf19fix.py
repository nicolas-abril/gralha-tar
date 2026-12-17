# lf19/lf21: each "r: LF15.HLF(..)" parameter states its cost as HDRF does
# (4n+(3n+pc)), not Nat.add(4n, 3n+pc): a rigid mismatch sends HLF (which
# holds SJF) to a full compare, and the stock checker overflows there
import os, re
for f in ["lf19", "lf21"]:
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "%s.bend" % f)
    t = open(p).read(); n = 0
    def fix(m):
        global n
        l2 = re.sub(r"Nat\.add\(4n, 3n\+RP7\.pc\((Hd\.Mh\{[^}]*\})\)\)", r"4n+(3n+RP7.pc(\1))", m.group(0))
        n += l2 != m.group(0)
        return l2
    t = re.sub(r"r: LF15\.HLF\([^\n]*", fix, t)
    print("lf19fix:", f, n)
    open(p, "w").write(t)
