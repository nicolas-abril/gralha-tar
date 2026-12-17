# generates proof/su5.bend (see its header): python3 proof/gen_su5.py proof/su5_head.bend.in proof/su5.bend
# XAO follows x_ans's match (Xo, then the answer where x_ans asks for
# one); SOI so_in's; STEP step's: every St (stok False: a clash), and for a
# state that step answers only for one Ans constructor, every Ans.
import sys, re
core = open("core.bend").read()
def ctors(tyname):
    body = core[core.index("type %s is Type:" % tyname):]
    body = body[:body.index("\n\n")]
    return [(m.group(1), [f.split(":")[0].strip() for f in re.split(r",\s*(?![^<]*>)", m.group(2)) if f.strip()])
            for m in re.finditer(r"^  (\w+)\{([^}]*)\}", body, re.M)]
ST = ctors("St"); ANS = ctors("Ans"); XO = ctors("Xo")
out = []
P = out.append
def lit(c, vs):
    return "Tar.%s{%s}" % (c, ", ".join(v.lstrip("+") for v in vs))
def pat(c, vs):
    return "Tar.%s{%s}" % (c, ", ".join(vs))
def anyv(fs, p):
    return ["%s%d" % (p, i) for i in range(len(fs))]
# XAO
def leaf(F, L):
    return "S4.XSPEND(%s, kc, S3.OI(Tar.xs_root(x), S1.fok(%s), %s, hx))" % (F, F, L)
DEF = 'S4.XSPEND(Tar.FxQ{Tar.QSay{"tar: internal: an unexpected answer"}, Tar.XoSkip{}, mc, Tar.xs_bad(x)}, kc, S4.XBAD(x, hx))'
KV = ["+k", "+v"]
XAO = {
  "XoSay": ([], None, leaf("Tar.x_own(Tar.xs_root(x), mc, x)", "S1.XOWN(Tar.xs_root(x), mc, x)")),
  "XoClose": ([], None, leaf("Tar.x_go(mc, x)", "S1.XGO(mc, x)")),
  "XoOpenP": (["+again"], ("AKv", KV), leaf("Tar.x_open_p(Tar.is_ok(k), U32.is_eq(k, 1), again, v, mc, x)", "S1.XOPENP(Tar.is_ok(k), U32.is_eq(k, 1), again, v, mc, x)")),
  "XoMkdirP": ([], ("AKv", KV), leaf("Tar.x_mkdir_p(Tar.is_ok(k) || U32.is_eq(k, 2), v, mc, x)", "S1.XMKDP(Tar.is_ok(k) || U32.is_eq(k, 2), v, mc, x)")),
  "XoFinal": ([], ("AKv", KV), leaf("Tar.x_final_ex(Tar.is_ok(k), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(k, 2), v, mc, x)", "S1.XFEX(Tar.is_ok(k), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(k, 2), v, mc, x)")),
  "XoDirSt": (["+made"], ("AStat", ["+k", "+v", "ws"]), "+st = Tar.stt_of(ws)\n          " + leaf("Tar.x_dir_st(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)", "S1.XDIRST(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)")),
  "XoDir2": ([], ("AKv", KV), leaf("Tar.x_final_ans(Tar.is_ok(k), v, mc, x)", "S1.XFANS(Tar.is_ok(k), v, mc, x)")),
  "XoFinSt": ([], ("AStat", ["+k", "+v", "ws"]), "+st = Tar.stt_of(ws)\n          " + leaf("Tar.x_fin_st(Tar.is_ok(k) && Tar.mc_same(st, mc), mc, x)", "S1.XFINST(Tar.is_ok(k) && Tar.mc_same(st, mc), mc, x)")),
  "XoUnlink": (["+rmdir"], ("AKv", KV), leaf("Tar.x_unlinked(Tar.is_ok(k) || U32.is_eq(k, 1), rmdir, mc, x)", "S1.XUNL(Tar.is_ok(k) || U32.is_eq(k, 1), rmdir, mc, x)")),
  "XoMeta": ([], ("ANum", ["+e"]), leaf("Tar.x_meta_ans(Tar.is_ok(e), e, mc, x)", "S1.XMETA(Tar.is_ok(e), e, mc, x)")),
  "XoErr": (["line"], ("AStr", ["e", "s"]), "S4.XSPEND(Tar.FxQ{Tar.QSay{line ++ s}, Tar.XoSkip{}, mc, x}, kc, hx)"),
  "XoSkip": ([], None, "S4.XSPEND(Tar.FxSkip{x}, kc, hx)"),
  "XoLinkT": (["+todo", "+tfds", "+tlast"], ("AKv", KV), leaf("Tar.x_linkt(Tar.is_ok(k), v, todo, tfds, tlast, mc, x)", "S1.XLINKT(Tar.is_ok(k), v, todo, tfds, tlast, mc, x)")),
  "XoLink": (["+tfds"], ("AKv", KV), leaf("Tar.x_tclose(tfds, Tar.is_ok(k), v, mc, x)", "S1.XTCLOSE(tfds, Tar.is_ok(k), v, mc, x)")),
  "XoTClose": (["+tfds", "+ok", "+err"], None, leaf("Tar.x_tclose(tfds, ok, err, mc, x)", "S1.XTCLOSE(tfds, ok, err, mc, x)")),
  "XoUid": ([], ("AKv", KV), leaf("Tar.x_uid_ans(k, v, mc, x)", "S1.XUID(k, v, mc, x)")),
  "XoGid": ([], ("AKv", KV), leaf("Tar.x_gid_ans(k, v, mc, x)", "S1.XGID(k, v, mc, x)")),
}
assert set(XAO) == set(c for c, _ in XO), set(c for c, _ in XO) ^ set(XAO)
P("# an fs answer taken: x_spend of x_ans")
P("def XAO(+mc: Tar.Mc, xo: Tar.Xo, ans: Tar.Ans, +x: Tar.Xs, kc: Tar.Cx, +hx: {S1.xok(x) == True{} : Bool}) -> S2.GP(Tar.x_spend(Tar.x_ans(mc, xo, x, ans), kc)):")
P("  match xo:")
for c, fs in XO:
    vs, an, body = XAO[c]
    P("    case %s:" % pat(c, vs))
    if an is None:
        P("      " + body)
        continue
    P("      match ans:")
    for ac, afs in ANS:
        if ac == an[0]:
            P("        case %s:" % pat(ac, an[1]))
            P("          " + body)
        else:
            P("        case %s:" % pat(ac, anyv(afs, "a")))
            P("          " + DEF)
P("")
# SOI
P("# a print or message answered: the member's data skipped, or the put")
P("def SOI(st: Tar.St, src: Tar.Src, f: Nat, +o: U64.U64, +h: {S2.sok(st) == True{} : Bool}) -> S2.GP(Tar.so_in(st, src, f, o)):")
P("  match st:")
for c, fs in ST:
    if c == "SWalk":
        P("    case Tar.SWalk{p, a, +off, +size, n, x, v}:")
        P("      S4.PLW(f, o, Tar.WSkip{size, (off + 512 : U32), Ustar.padding(size)}, a, src, x, v, h)")
    else:
        P("    case %s:" % pat(c, anyv(fs, "z")))
        P("      S3.DIE(\"tar: internal: %s\")" % ("a put expected" if c == "SXSay" else "a walk state expected"))
P("")
# STEP
NA = 'S3.DIE("tar: internal: an answer the machine did not ask for")'
FINE = {
 "SXIn": (["gz", "x", "v"], [("AData", ["r"], "S4.INF(r, gz, x, v, h)")]),
 "SXOpen": (["gz", "x", "v"], [("AKv", ["+k", "+fd"], "S4.XOPD(U32.is_eq(k, 0), gz, x, v, fd, h)")]),
 "SXSize": (["gz", "x", "v", "+fd"], [("AStat", ["+k", "e", "ws"], "S4.XSZD(U32.is_eq(k, 0), gz, x, v, fd, Tar.stt_of(ws), h)")]),
 "SXFirst": (["gz", "x", "v", "+fd", "+size", "+k"], [("ARead", ["a", "+err", "+got"], "S4.RDF(Tar.rd_ok(err, got, k), Tar.x_first(Gzip.is_gzip(a), gz, x, v, fd, size, k), S4.XFST(Gzip.is_gzip(a), gz, x, v, fd, size, k, h))")]),
 "SOIn": (["inner", "src", "f", "o"], [("AGo", [], "SOI(inner, src, f, o, h)")]),
 "SLv": (["pre", "t", "post", "k"], [("AWords", ["ws"], "(Tar.step(Tar.SLv{pre, t, post, k}, Tar.AWords{ws}), ({==}, ({==}, h)))")]),
 "SOArr": (["w", "src", "f", "o", "x", "v"], [("ARead", ["a", "+err", "+got"], "SOR(Tar.src_wn(src), err, got, w, a, f, o, x, v, h)"), ("AWr", ["a", "+err"], "S4.XW(U32.is_eq(err, 0), err, w, a, src, f, o, x, v, h)")]),
 "SXEntW": (["r", "k"], [("AGo", [], "S3.XQ(r, k, h)")]),
 "SXMeta": (["fd", "w", "a", "src", "f", "o", "x", "v"], [("ANum", ["e"], "(Tar.step(Tar.SXMeta{fd, w, a, src, f, o, x, v}, Tar.ANum{e}), ({==}, ({==}, h)))")]),
 "SXClose": (["w", "a", "src", "f", "o", "x", "v"], [("ANum", ["e"], "S4.PLW(f, o, w, a, src, x, v, h)")]),
 "SXStop": (["x", "line", "f", "o"], [("ANum", ["e"], "S3.XFIN(x, line, f, o, h)")]),
 "SOIn2": (["w", "base", "keep", "want", "path", "f", "o", "x", "v"], [("AData", ["r"], "S4.INM(r, w, base, keep, want, path, f, o, x, v, h)")]),
 "SOFeed": (["w", "s", "start", "+k", "+fd", "f", "+o", "x", "v"], [("ARead", ["a", "+err", "+got"], "S4.RDF(Tar.rd_ok(err, got, k), Tar.pl_go(f, o, Tar.AcRd{w, Tar.gz_fed(a, start, k, s), fd}, x, v), S4.PLR(f, o, w, Tar.gz_fed(a, start, k, s), fd, x, v, h))")]),
 "SOFeedIn": (["w", "s", "off", "start", "k", "path", "f", "o", "x", "v"], [("AData", ["r"], "S4.FDI(r, w, s, off, start, k, path, f, o, x, v, h)")]),
 "SOYield": (["w", "s", "path", "f", "o", "x", "v"], [("ANum", ["k"], "S4.PLR(f, o, w, Tar.gz_go(s), path, x, v, h)")]),
 "SOWin": (["w", "a", "src", "+o", "x", "v"], [("ANum", ["k"], "S4.PLW(Tar.xinner(o), o, w, a, src, x, v, h)")]),
 "SORd": (["w", "q", "path", "+o", "x", "v"], [("ANum", ["k"], "S4.PLR(Tar.xinner(o), o, w, q, path, x, v, h)")]),
 "SXWho": (["gz", "v", "file"], [("AWho", ["+e", "g", "u"], "S4.XIN(gz, Tar.xs_new(U32.is_eq(e, 0)), v, file, h)")]),
}
ANY = {
 "SX": (["mc", "xo", "x", "k"], "XAO(mc, xo, ans, x, k, h)"),
 "SEnd": ([], "(Tar.step(Tar.SEnd{}, ans), ({==}, ({==}, {==})))"),
}
DIEALL = ["SWalk", "SXSay", "SXPut", "SXa", "SXEnt", "SDie"]
P("# a fine state and its answer: a fine Go")
P("def STEP(st: Tar.St, ans: Tar.Ans, +h: {S2.stok(st, ans) == True{} : Bool}) -> S2.GP(Tar.step(st, ans)):")
P("  match st:")
for c, fs in ST:
    if c in FINE:
        vs, cases = FINE[c]
        assert len(vs) == len(fs), c
        P("    case %s:" % pat(c, vs))
        P("      match ans:")
        got = dict((a, (avs, b)) for a, avs, b in cases)
        for ac, afs in ANS:
            if ac in got:
                avs, b = got[ac]
                P("        case %s:" % pat(ac, avs))
                P("          " + b)
            else:
                P("        case %s:" % pat(ac, anyv(afs, "a")))
                if c == "SXWho":
                    P("          Arr.C1.Bool.clash.ft(S2.GP(Tar.step(%s, %s)), h)" % (lit(c, vs), lit(ac, anyv(afs, "a"))))
                else:
                    P("          " + NA)
    elif c in ANY:
        vs, b = ANY[c]
        P("    case %s:" % pat(c, vs))
        P("      " + b)
    elif c in DIEALL:
        P("    case %s:" % pat(c, anyv(fs, "z")))
        P("      " + NA)
    else:
        vs = anyv(fs, "z")
        P("    case %s:" % pat(c, vs))
        P("      Arr.C1.Bool.clash.ft(S2.GP(Tar.step(%s, ans)), h)" % lit(c, vs))
P("")
open(sys.argv[2], "w").write(open(sys.argv[1]).read() + "\n" + "\n".join(out) + "\n" + open(sys.argv[1].replace("_head", "_tail")).read())
