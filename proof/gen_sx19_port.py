# gen_sx19_port.py: the mechanical first pass that ports tar_safe_any's reader
# proofs (sxr*) to tar_safe's Bool reading-state invariant (sx18 rdb/xrb over the replay xr); sx19 was then fixed by hand (ABS/NQM, WRAPG hai, XBEGIN ai)
import re, sys
src, out = sys.argv[1:3]
s = open(src).read()
s = s.replace("List<&2, T.Hd>", "T.Xr")
s = re.sub(r'\bH\b', 'xr', s)
s = s.replace("X.rd(", "B.rdb(").replace("R.xr(", "B.xrb(")
for f in ["gok", "GQ", "fxk", "fxw", "fxs", "fxd", "nxa", "sa", "sb", "nxg"]:
    s = s.replace("X.%s(" % f, "X11.%s(" % f)
# gok lambdas: +u => E  ->  (Unit{}, +u => a => E)
def wrap(s):
    out = []
    i = 0
    pat = re.compile(r'\+(\w+) => ')
    while True:
        m = pat.search(s, i)
        if not m:
            out.append(s[i:]); break
        # skip lambdas that are already "+x => +y" chains of supplies (x => line => ...)
        out.append(s[i:m.start()])
        j = m.end()
        depth = 0
        k = j
        while k < len(s):
            c = s[k]
            if c in '([{<':
                depth += 1
            elif c in ')]}>':
                if depth == 0:
                    break
                depth -= 1
            elif c == ',' and depth == 0:
                break
            elif c == '\n' and depth == 0:
                break
            k += 1
        body = s[j:k]
        out.append("(Unit{}, +%s => ga => %s)" % (m.group(1), wrap(body)))
        i = k
    return ''.join(out)
s = wrap(s)
open(out, 'w').write(s)
