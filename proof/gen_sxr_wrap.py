# Prints sxr1.WRAPG (wrap keeps X.gok; the wrapped Go handed on as X.GQ)
# for core.bend's St constructors. Run from bend2-tar-demo:
# python3 proof/gen_sxr_wrap.py core.bend; paste over sxr1's WRAPG
# whenever St changes.
import re, sys
src = open(sys.argv[1]).read().split('\n')
i = src.index('type St is Type:')
cs = []
for l in src[i+1:]:
    if not l.startswith('  '):
        break
    l = l.strip()
    cs.append((l.split('{')[0], len(re.findall(r'(?:\{|, )(\w+): ', l))))
j = src.index('type Cx is Type:')
cx = []
for l in src[j+1:]:
    if not l.startswith('  '):
        break
    l = l.strip()
    cx.append((l.split('{')[0], len(re.findall(r'(?:\{|, )(\w+): ', l))))
absurd = {'SXa', 'SXEnt', 'SWalk', 'SXSay', 'SLv'}
G = "X.GQ(Tar.wrap(Tar.Go{q, %s}, src, f, o), H)"
out = ["def WRAPG(g: Tar.Go, src: Tar.Src, f: Nat, +o: U64.U64, +H: List<&2, T.Hd>, h: X.gok(g, H)) -> X.GQ(Tar.wrap(g, src, f, o), H):",
       "  match g:", "    case Tar.Go{q, st}:", "      match st:"]
for n, k in cs:
    c = "Tar.%s{%s}" % (n, ", ".join("z%d" % j for j in range(1, k + 1)))
    out.append("        case %s:" % c)
    if n in absurd:
        out.append("          ABS(X.nh(q, Tar.VNo{}, H), %s, Tar.VNo{}, %s, h(Tar.VNo{}), H2 => e => Arr.C1.Bool.clash.ft(%s, e))" % (c, G % c, G % c))
    elif n == 'SX':
        # wrap gives the deferred pass (CxFin) the walk's fuel f, o
        out.append("          match z4:")
        for cn, ck in [(c2, k2) for c2, k2 in cx]:
            c4 = "Tar.%s{%s}" % (cn, ", ".join("y%d" % j for j in range(1, ck + 1)))
            c5 = "Tar.SX{z1, z2, z3, %s}" % c4
            out.append("            case %s:" % c4)
            out.append("              (Tar.wrap(Tar.Go{q, %s}, src, f, o), ({==}, h))" % c5)
    elif n == 'SXPut':
        out.append("          (Tar.wrap(Tar.Go{q, %s}, src, f, o), ({==}, +v => {==}))" % c)
    else:
        out.append("          (Tar.wrap(Tar.Go{q, %s}, src, f, o), ({==}, h))" % c)
print("\n".join(out))
