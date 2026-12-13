# gen_sx16.py HEAD OUT: proof/sx16.bend = head (answer moves, owners) +
# XANS / XANSP: x_ans's cases on sx11's invariant, every Ans constructor
# enumerated where x_ans looks at the answer (its default does not reduce
# on a symbolic answer). Same match tree as gen_sx5.py (tar_safe_any).
# Run from bend2-tar-demo:
#   python3 proof/gen_sx16.py proof/sx16_head.bend.in proof/sx16.bend
import sys
head, out = sys.argv[1:3]
ANS = [("AGo", 0), ("AArgs", 1), ("AEnv", 1), ("ANum", 1), ("ASize", 1), ("AData", 1), ("AArr", 1), ("AKv", 2),
       ("AStat", 3), ("ANames", 2), ("AStr", 2), ("ARead", 3), ("AWr", 2), ("AWho", 3), ("AWords", 1)]
def pat(c, n, plus=False):
    vs = ", ".join(("+" if plus else "") + "a%d" % (i + 1) for i in range(n))
    return "Tar.%s{%s}" % (c, vs)
DP = {"ANum": ("Tar.ANum{+a1}", "Tar.VNum{a1}"), "AWho": ("Tar.AWho{+a1, a2, a3}", "Tar.VWho{a1}"), "AWr": ("Tar.AWr{a1, +a2}", "Tar.VWr{a2}")}
def dpat(c, n):
    return DP.get(c, (pat(c, n), "Tar.VNo{}"))
STK = "Tar.xs_stk(x)"
MOK = "X.mok(mc)"
REST = "Bool.and(X.xok(x), X.cxok(k))"
K48 = "U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48)"
# the state's facts come split (hn0: its names, ho, hk): no lets needed
def lets(nb):
    return []
HEADC = "Bool.and(%s, M.safe_c(Tar.mc_head(mc)))" % MOK
PH = ["+hm = F1.andl(%s, M.safe_c(Tar.mc_head(mc)), hn0)" % MOK, "+hh = F1.andr(%s, M.safe_c(Tar.mc_head(mc)), hn0)" % MOK]
QL = "Bool.and(M.all_safe(todo), M.safe_c(tlast))"
NBLT = "Bool.and(%s, %s)" % (MOK, QL)
PL = ["+hm = F1.andl(%s, %s, hn0)" % (MOK, QL), "+ht = F1.andl(M.all_safe(todo), M.safe_c(tlast), F1.andr(%s, %s, hn0))" % (MOK, QL),
      "+hl = F1.andr(M.all_safe(todo), M.safe_c(tlast), F1.andr(%s, %s, hn0))" % (MOK, QL)]

cases = []  # (xo pattern, nb, extra lets, body) or (xo, nb, rows)
cases.append(("Tar.XoSay{}", MOK, [], "XOWN(Tar.xs_root(x), mc, x, k, xr, ho, hk, hn0, t)"))
cases.append(("Tar.XoClose{}", MOK, [], "F.XGO(mc, x, k, xr, ho, hk, hn0, t)"))
cases.append(("Tar.XoSkip{}", "True{}", [], "F.FXSKIP(x, k, xr, ho, hk, t)"))
cases.append(("Tar.XoTClose{+tfds, +ok, +err}", MOK, [], "LINKA(ok, err, tfds, mc, x, k, xr, ho, hk, hn0, t)"))
def per_ans(xo, nb, ex, good, dflt):
    # good: (ctor, body) or (ctor, body, pattern, let, value)
    rows = []
    for c, n in ANS:
        if c == good[0]:
            if len(good) > 2:
                rows.append((good[2], ex + [good[3]], good[1], good[4]))
            else:
                rows.append((pat(c, n, True), ex, good[1], None))
        else:
            p, v = dpat(c, n)
            rows.append((p, [], dflt(v), None))
    cases.append((xo, nb, rows))
D0 = lambda v: "DFLT(mc, x, k, xr, ho, hk, t)"
DB = lambda b: (lambda v: "DFLTB(%s, mc, x, k, xr, ho, hk, t)" % b(v))
per_ans("Tar.XoOpenP{+again}", HEADC, PH, ("AKv", "OPENP(Tar.is_ok(a1), U32.is_eq(a1, 1), again, a2, mc, x, k, xr, ho, hk, hm, hh, t)"), D0)
per_ans("Tar.XoMkdirP{}", HEADC, PH, ("AKv", "MKDIRP(Tar.is_ok(a1) || U32.is_eq(a1, 2), a2, mc, x, k, xr, ho, hk, hm, hh, t)"), D0)
JRB = lambda v: "X11.jr(%s, %s, %s)" % (K48, v, STK)
per_ans("Tar.XoFinal{}", MOK, [], ("AKv", "FINAL_EX(Tar.is_ok(a1), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(a1, 2), a1, a2, mc, x, k, xr, {==}, ho, hk, hn0, t)"), DB(JRB))
per_ans("Tar.XoDir2{}", MOK, [], ("AKv", "FINAL_ANS(Tar.is_ok(a1), a1, a2, mc, x, k, xr, {==}, ho, hk, hn0, t)"), DB(JRB))
per_ans("Tar.XoDirSt{+made}", MOK, [], ("AStat", "DIR_ST(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x, k, xr, ho, hk, hn0, t)",
    "Tar.AStat{+a1, +a2, a3}", "+st = Tar.stt_of(a3)", "Tar.x_dir_st(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)"), D0)
per_ans("Tar.XoFinSt{}", MOK, [], ("AStat", "FIN_ST(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x, k, xr, ho, hk, hn0, t)",
    "Tar.AStat{+a1, +a2, a3}", "+st = Tar.stt_of(a3)", "Tar.x_fin_st(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x)"), D0)
per_ans("Tar.XoUnlink{+rmdir}", MOK, [], ("AKv", "UNLINKED(Tar.is_ok(a1) || U32.is_eq(a1, 1), rmdir, mc, x, k, xr, ho, hk, hn0, t)"), D0)
per_ans("Tar.XoMeta{}", MOK, [], ("ANum", "META_ANS(Tar.is_ok(a1), a1, mc, x, k, xr, ho, hk, t)"), D0)
per_ans("Tar.XoErr{+line}", "True{}", [], ("AStr", "(Unit{}, +v => a => (F.B3(True{}, X.xok(x), X.cxok(k), {==}, ho, hk), t))"), D0)
per_ans("Tar.XoLinkT{+todo, +tfds, +tlast}", NBLT, PL, ("AKv", "LINKT(Tar.is_ok(a1), a2, todo, tfds, tlast, mc, x, k, xr, ho, hk, hm, ht, hl, t)"),
    DB(lambda v: "Bool.and(X11.ntf(%s, tfds), X11.jf(%s, %s))" % (STK, v, STK)))
per_ans("Tar.XoLink{+tfds}", MOK, [], ("AKv", "LINKA(Tar.is_ok(a1), a2, tfds, mc, x, k, xr, ho, hk, hn0, t)"), DB(lambda v: "X11.ntf(%s, tfds)" % STK))
per_ans("Tar.XoUid{}", MOK, [], ("AKv", "XUID(a1, a2, mc, x, k, xr, ho, hk, hn0, t)"), D0)
per_ans("Tar.XoGid{}", MOK, [], ("AKv", "XGID(a1, a2, mc, x, k, xr, ho, hk, hn0, t)"), D0)

def strip(p):
    return p.replace("+", "")
SIG = """(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, ans: Tar.Ans, k: Tar.Cx, +xr: T.Xr,
    +hn0: {X11.nb(xo, mc) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool}, t: X11.tx(xo, mc, X.view(ans), Tar.xs_stk(x), xr))"""
o = []
def emit(packed):
    for cs in cases:
        if len(cs) == 4:
            xo, nb, ex, body = cs
            o.append("    case %s:" % xo)
            for l in lets(nb) + ex:
                o.append("      " + l)
            if packed:
                o.append("      (Tar.x_ans(mc, %s, x, ans), ({==}, %s))" % (strip(xo), body))
            else:
                o.append("      " + body)
        else:
            xo, nb, rows = cs
            o.append("    case %s:" % xo)
            o.append("      match ans:")
            for p, ex, body, val in rows:
                o.append("        case %s:" % p)
                for l in lets(nb) + ex:
                    o.append("          " + l)
                if packed:
                    v = val if val else "Tar.x_ans(mc, %s, x, %s)" % (strip(xo), strip(p))
                    o.append("          (%s, ({==}, %s))" % (v, body))
                else:
                    o.append("          " + body)
o.append("""
# x_ans: an fs-layer state's answer, its invariant given, gives a fine move
def XANS%s
    -> X11.fxk(Tar.x_ans(mc, xo, x, ans), k, xr):
  match xo:""" % SIG)
emit(False)
o.append("""
# the same, the move handed on as a value with its equation (Fx and Ans
# are not Data: a state's answer is used once)
def FXP(-r0: Tar.Fx, k: Tar.Cx, +xr: T.Xr) -> Type:
  Sigma<&1, &1, Tar.Fx, r => Sigma<&1, &1, {r0 == r : Tar.Fx}, _ => X11.fxk(r, k, xr)>>

def XANSP%s
    -> FXP(Tar.x_ans(mc, xo, x, ans), k, xr):
  match xo:""" % SIG)
emit(True)
open(out, "w").write(open(head).read() + "\n".join(o) + "\n")
