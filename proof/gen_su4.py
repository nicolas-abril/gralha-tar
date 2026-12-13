# generates proof/su4.bend (see its header): python3 proof/gen_su4.py proof/su4_head.bend.in proof/su4.bend
# WRAP.b follows wrap's match: the Go, then its state over all of St's
# constructors (wrap's last case is a default), SLv's inner state too.
import sys, re
core = open("core.bend").read()
def ctors(tyname):
    body = core[core.index("type %s is Type:" % tyname):]
    body = body[:body.index("\n\n")]
    return [(m.group(1), [f.split(":")[0].strip() for f in re.split(r",\s*(?![^<]*>)", m.group(2)) if f.strip()])
            for m in re.finditer(r"^  (\w+)\{([^}]*)\}", body, re.M)]
ST = ctors("St"); CX = ctors("Cx")
out = []
P = out.append
def lit(c, vs):
    return "Tar.%s{%s}" % (c, ", ".join(vs))
P("def WRAP.b(g: Tar.Go, src: Tar.Src, f: Nat, +o: U64.U64, h: S2.gk(g)) -> S2.GP(Tar.wrap(g, src, f, o)):")
P("  match g:")
P("    case Tar.Go{q, st}:")
P("      match st:")
for c, fs in ST:
    vs = ["z%d" % i for i in range(len(fs))]
    P("        case %s:" % lit(c, vs))
    if c == "SXPut":
        P("          S3.DIE(\"tar: internal: a put expected\")")
    elif c == "SX":
        P("          match z3:")
        for c2, fs2 in CX:
            ws = ["y%d" % i for i in range(len(fs2))]
            P("            case %s:" % lit(c2, ws))
            P("              match h:")
            P("                case (hq, hs):")
            P("                  (Tar.wrap(Tar.Go{q, Tar.SX{z0, z1, z2, %s}}, src, f, o), ({==}, (hq, hs)))" % lit(c2, ws))
    elif c == "SLv":
        P("          match z3:")
        for c2, fs2 in ST:
            ws = ["y%d" % i for i in range(len(fs2))]
            P("            case %s:" % lit(c2, ws))
            P("              match h:")
            P("                case (hq, hs):")
            P("                  (Tar.wrap(Tar.Go{q, Tar.SLv{z0, z1, z2, %s}}, src, f, o), ({==}, (hq, hs)))" % lit(c2, ws))
    else:
        P("          match h:")
        P("            case (hq, hs):")
        P("              (Tar.wrap(Tar.Go{q, %s}, src, f, o), ({==}, (hq, hs)))" % lit(c, vs))
P("")
# the standard input's start, once in_go takes o (see su4_stdin.bend.in)
stdin = ""
if "def in_go(z: Bool, +short: Bool, a: Array<U32>, +got: U32, +o: U64.U64," in core:
    stdin = "\n" + open(sys.argv[1].replace("_head", "_stdin")).read()
else:
    sys.stderr.write("gen_su4: core.bend's in_go has no o parameter: INGO/INPEEK/INF left out (su5's STEP needs INF)\n")
open(sys.argv[2], "w").write(open(sys.argv[1]).read() + "\n" + "\n".join(out) + "\n" + open(sys.argv[1].replace("_head", "_tail")).read() + stdin)
