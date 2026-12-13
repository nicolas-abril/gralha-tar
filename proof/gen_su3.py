# generates proof/su3.bend (see its header): python3 proof/gen_su3.py proof/su3_head.bend.in proof/su3.bend
import sys, re
core = open("core.bend").read()
def ctors(tyname):
    body = core[core.index("type %s is Type:" % tyname):]
    body = body[:body.index("\n\n")]
    return [(m.group(1), [f.split(":")[0].strip() for f in re.split(r",\s*(?![^<]*>)", m.group(2)) if f.strip()])
            for m in re.finditer(r"^  (\w+)\{([^}]*)\}", body, re.M)]
out = []
P = out.append
P("def QS(q: Tar.Req, -b: Bool, +h: {Bool.and(S1.qok(q), b) == True{} : Bool}) -> QSP(q, b):")
P("  match q:")
for c, fs in ctors("Req"):
    if c == "QMknodAt":
        P("    case Tar.QMknodAt{d, name, +t, mode, maj, min}:")
        e = "Bool.not(M.nk_dev(Tar.m_nk(t)))"
    elif c == "QFMeta":
        P("    case Tar.QFMeta{fd, +own, uid, gid, mode, mtime, ns}:")
        e = "Bool.not(Tar.u_nz(own))"
    elif c == "QLMetaAt":
        P("    case Tar.QLMetaAt{d, name, +own, uid, gid, setmode, mode, mtime, ns}:")
        e = "Bool.not(Tar.u_nz(own))"
    else:
        P("    case Tar.%s{%s}:" % (c, ", ".join(fs)))
        P("      (Tar.%s{%s}, ({==}, ({==}, h)))" % (c, ", ".join(fs)))
        continue
    fs2 = [f for f in fs]
    P("      (Tar.%s{%s}, ({==}, (F1.andl(%s, b, h), ANDR(%s, b, h))))" % (c, ", ".join(fs2), e, e))
P("")
open(sys.argv[2], "w").write(open(sys.argv[1]).read() + "\n".join(out) + "\n" + open(sys.argv[1].replace("_head", "_tail")).read())
