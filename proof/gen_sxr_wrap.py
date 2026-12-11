# Prints sxr1.WRAP (wrap keeps X.gok) for core.bend's St constructors.
# Run from bend2-tar-demo: python3 proof/gen_sxr_wrap.py core.bend; paste over
# sxr1's WRAP whenever St changes.
import re, sys
src = open(sys.argv[1]).read().split('\n')
i = src.index('type St is Type:')
cs = []
for l in src[i+1:]:
    if not l.startswith('  '):
        break
    l = l.strip()
    cs.append((l.split('{')[0], len(re.findall(r'(?:\{|, )(\w+): ', l))))
absurd = {'SXa', 'SXEnt', 'SWalk', 'SXSay', 'SLv'}
G = "X.gok(Tar.wrap(Tar.Go{q, %s}, src, f, o), H)"
out = ["def WRAP(g: Tar.Go, src: Tar.Src, f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, h: X.gok(g, H)) -> X.gok(Tar.wrap(g, src, f, o), H):",
       "  match g:", "    case Tar.Go{q, st}:", "      match st:"]
for n, k in cs:
    c = "Tar.%s{%s}" % (n, ", ".join("z%d" % j for j in range(1, k + 1)))
    out.append("        case %s:" % c)
    if n in absurd:
        out.append("          ABS(X.nh(q, Tar.VNo{}, H), %s, Tar.VNo{}, %s, h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(%s, e))" % (c, G % c, G % c))
    elif n == 'SXPut':
        out.append("          +v => {==}")
    else:
        out.append("          h")
print("\n".join(out))
