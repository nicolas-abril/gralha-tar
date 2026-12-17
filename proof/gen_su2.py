# generates proof/su2.bend (see its header): python3 proof/gen_su2.py proof/su2_head.bend.in proof/su2.bend
import sys, re
core = open("core.bend").read()
def ctors(tyname):
    body = core[core.index("type %s is Type:" % tyname):]
    body = body[:body.index("\n\n")]
    return [(m.group(1), [f.split(":")[0].strip() for f in re.split(r",\s*(?![^<]*>)", m.group(2)) if f.strip()])
            for m in re.finditer(r"^  (\w+)\{([^}]*)\}", body, re.M)]
REQ = ctors("Req")
ST = ctors("St")
W = "ps, inp, out, th, tr, ms, log"
WT = "+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
out = []
P = out.append
def pat(c, fs, plus=()):
    return "Tar.%s{%s}" % (c, ", ".join(("+" + f if f in plus else f) for f in fs))
DATA = {"QSize": ["name"], "QPut": ["name"], "QAppend": ["name"]}
# FQ: fs_rq's translation of an unprivileged request is unprivileged
P("# fs_rq of an unprivileged request: no chown, no device mknod")
P("def FQ(q: Tar.Req, +hq: {S1.qok(q) == True{} : Bool}) -> FP(Tar.fs_rq(q)):")
P("  match q:")
for c, fs in REQ:
    if c == "QWrite":
        P("    case %s:" % pat(c, fs, ("fd", "start", "n")))
        P("      FQW(fd, Tar.rb_go(U32.to_nat(n), Tar.Rb{a, []}, start))")
    else:
        P("    case %s:" % pat(c, fs))
        P("      (Tar.fs_rq(%s), ({==}, %s))" % (pat(c, fs), "hq" if c in ("QMknodAt", "QFMeta", "QLMetaAt") else "{==}"))
P("")
P("# tar's other requests leave the trace as it is")
P("def MOTHER(q: Tar.Req, os: Tar.Oq, %s, +ht: {Ft.unpriv(tr) == True{} : Bool}) -> RP(Tar.m_other(q, os, %s)):" % (WT, W))
P("  match q:")
for c, fs in REQ:
    if c == "QSize":
        P("    case Tar.QSize{+name}:")
        P("      (Tar.m_other(Tar.QSize{name}, os, %s), ({==}, MSIZE(Tar.wfile(M.ps_w(ps), Hs.utf8(name)), os, %s, ht)))" % (W, W))
    elif c == "QFill":
        P("    case Tar.QFill{+name, +off, a, +start, +n}:")
        P("      (Tar.m_other(Tar.QFill{name, off, a, start, n}, os, %s), ({==}, MFILL(Tar.wfile(M.ps_w(ps), Hs.utf8(name)), off, a, start, n, os, %s, ht)))" % (W, W))
    elif c == "QOpenIn":
        P("    case Tar.QOpenIn{+name}:")
        P("      (Tar.m_other(Tar.QOpenIn{name}, os, %s), ({==}, MOPEN(M.openat(ps, M.DCwd{}, name, M.Fl{True{}, False{}, False{}, False{}, False{}, False{}}, 0), os, %s, ht)))" % (W, W))
    elif c in ("QPut", "QAppend"):
        P("    case %s:" % pat(c, fs, ("name",)))
        P("      MWR(String.eq(name, \"/dev/stdout\"), %s, Hs.utf8(name), Tar.rb_go(U32.to_nat(n), Tar.Rb{a, []}, start), os, %s, ht)" % ("True{}" if c == "QAppend" else "False{}", W))
    else:
        P("    case %s:" % pat(c, fs))
        P("      (Tar.m_other(%s, os, %s), ({==}, ht))" % (pat(c, fs), W))
P("")
P("# a fine state is fine whatever its answer")
P("def STK(st: Tar.St, -a: Tar.Ans, +h: {sok(st) == True{} : Bool}) -> SK(st, a):")
P("  match st:")
for c, fs in ST:
    vs = ["g%d" % i for i in range(len(fs))]
    P("    case Tar.%s{%s}:" % (c, ", ".join(vs)))
    if c == "SXWho":
        P("      Arr.C1.Bool.clash.ft(SK(Tar.SXWho{%s}, a), h)" % ", ".join(vs))
    else:
        P("      (Tar.%s{%s}, ({==}, h))" % (c, ", ".join(vs)))
P("")
open(sys.argv[2], "w").write(open(sys.argv[1]).read() + "\n".join(out) + "\n" + open(sys.argv[1].replace("_head", "_tail")).read())
