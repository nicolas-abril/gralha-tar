# gen_sx5.py HEAD TAIL OUT: proof/sx5.bend = head (x_go) + tail (answer
# moves, owners) + XANS: x_ans's cases, every Ans constructor enumerated
# where x_ans looks at the answer (its default does not reduce on a
# symbolic answer).
import sys
head, tail, out = sys.argv[1:4]
ANS = [("AGo", 0), ("AArgs", 1), ("AEnv", 1), ("ANum", 1), ("ASize", 1), ("AData", 1), ("AArr", 1), ("AKv", 2),
       ("AStat", 3), ("ANames", 2), ("AStr", 2), ("ARead", 3), ("AWr", 2), ("AWho", 3), ("AWords", 1)]
def pat(c, n, plus=False):
    vs = ", ".join(("+" if plus else "") + "a%d" % (i + 1) for i in range(n))
    return "Tar.%s{%s}" % (c, vs)
def pv(c, n):
    return pat(c, n)
R = "X.hx(x)"
def ap(A, Rr):
    return "List.append(&2, T.Hd, %s, %s)" % (A, Rr)
def sub(L):
    return "S.sub(H, %s)" % L
def andl(p, q, h):
    return "F1.andl(%s, %s, %s)" % (p, q, h)
def andr(p, q, h):
    return "F1.andr(%s, %s, %s)" % (p, q, h)
def hr_of(A, q):
    # sbx = Bool.and(sub(H, append(A, R)), q): xr(x, H)
    return "XRA(x, H, %s, %s, ho)" % (A, andl(sub(ap(A, R)), q, "hs"))
MOK = "X.mok(mc)"
HEAD = "M.safe_c(Tar.mc_head(mc))"
MH = "Bool.and(%s, %s)" % (MOK, HEAD)
def dflt(hr):
    return "DFLT(mc, x, k, H, %s, hk)" % hr

cases = []  # (xo pattern, None | [(ans, body)] | body)
def view(a):
    return "X.view(%s)" % a
# XoSay / XoClose / XoSkip / XoTClose: any answer
cases.append(("Tar.XoSay{}", "XOWN(Tar.xs_root(x), mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs"))))
cases.append(("Tar.XoClose{}", "XGO(mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs"))))
cases.append(("Tar.XoSkip{}", "XM.FXSKIP(x, k, H, %s, hk)" % hr_of("[]", "True{}")))
TF = "X.htf(tfds)"
cases.append(("Tar.XoTClose{+tfds, +ok, +err}", "XM.XTCLOSE(tfds, ok, err, mc, x, k, H, %s, ho, hk, %s)" % (andl(sub(ap(TF, R)), MOK, "hs"), andr(sub(ap(TF, R)), MOK, "hs"))))
# a default row's pattern (U32 fields copyable) and its answer's view, reduced
DP = {"ANum": ("Tar.ANum{+a1}", "Tar.VNum{a1}"), "AWho": ("Tar.AWho{+a1, a2, a3}", "Tar.VWho{a1}"), "AWr": ("Tar.AWr{a1, +a2}", "Tar.VWr{a2}")}
def dpat(c, n):
    return DP.get(c, (pat(c, n), "Tar.VNo{}"))
def per_ans(xo, good, A_of, q):
    rows = []
    for c, n in ANS:
        if c == good[0] and len(good) > 2:
            # (ans, body, pattern, let line, x_ans's value under it)
            rows.append((good[2], good[1], good[3], good[4]))
        elif c == good[0]:
            rows.append((pat(c, n, True), good[1]))
        else:
            p, v = dpat(c, n)
            rows.append((p, dflt(hr_of(A_of(v), q))))
    cases.append((xo, rows))
# XoOpenP
q = MH
per_ans("Tar.XoOpenP{+again}", ("AKv",
    "OPENP(Tar.is_ok(a1), U32.is_eq(a1, 1), again, a2, mc, x, k, H, %s, ho, hk, %s, %s)" % (
        andl(sub(ap("X.hk(True{}, Tar.VKv{a1, a2})", R)), q, "hs"),
        andl(MOK, HEAD, andr(sub(ap("X.hk(True{}, Tar.VKv{a1, a2})", R)), q, "hs")),
        andr(MOK, HEAD, andr(sub(ap("X.hk(True{}, Tar.VKv{a1, a2})", R)), q, "hs")))),
    lambda a: "[]", q)
# XoMkdirP
per_ans("Tar.XoMkdirP{}", ("AKv",
    "MKDIRP(Tar.is_ok(a1) || U32.is_eq(a1, 2), a2, mc, x, k, H, %s, hk, %s, %s)" % (
        hr_of("[]", q), andl(MOK, HEAD, andr(sub(ap("[]", R)), q, "hs")), andr(MOK, HEAD, andr(sub(ap("[]", R)), q, "hs")))),
    lambda a: "[]", q)
# XoFinal
K48 = "U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 48)"
per_ans("Tar.XoFinal{}", ("AKv",
    "FINAL_EX(Tar.is_ok(a1), U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 53) && U32.is_eq(a1, 2), a1, a2, mc, x, k, H, {==}, %s, ho, hk, %s)" % (
        andl(sub(ap("X.hreg(%s, Tar.VKv{a1, a2})" % K48, R)), MOK, "hs"), andr(sub(ap("X.hreg(%s, Tar.VKv{a1, a2})" % K48, R)), MOK, "hs"))),
    lambda a: "X.hreg(%s, %s)" % (K48, a), MOK)
# XoDir2 (a directory's mkdir after its old file's unlink)
per_ans("Tar.XoDir2{}", ("AKv",
    "FINAL_ANS(Tar.is_ok(a1), a1, a2, mc, x, k, H, {==}, %s, ho, hk, %s)" % (
        andl(sub(ap("X.hreg(%s, Tar.VKv{a1, a2})" % K48, R)), MOK, "hs"), andr(sub(ap("X.hreg(%s, Tar.VKv{a1, a2})" % K48, R)), MOK, "hs"))),
    lambda a: "X.hreg(%s, %s)" % (K48, a), MOK)
# XoDirSt / XoFinSt: a stat's words read once (st)
DIRV = "Tar.x_dir_st(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)"
per_ans("Tar.XoDirSt{+made}", ("AStat",
    "DIR_ST(made, Tar.is_ok(a1) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs")),
    "Tar.AStat{+a1, +a2, a3}", "+st = Tar.stt_of(a3)", DIRV),
    lambda a: "[]", MOK)
FINV = "Tar.x_fin_st(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x)"
per_ans("Tar.XoFinSt{}", ("AStat",
    "FIN_ST(Tar.is_ok(a1) && Tar.mc_same(st, mc), mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs")),
    "Tar.AStat{+a1, +a2, a3}", "+st = Tar.stt_of(a3)", FINV),
    lambda a: "[]", MOK)
# XoUnlink
per_ans("Tar.XoUnlink{+rmdir}", ("AKv",
    "UNLINKED(Tar.is_ok(a1) || U32.is_eq(a1, 1), rmdir, mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs"))),
    lambda a: "[]", MOK)
# XoMeta
per_ans("Tar.XoMeta{}", ("ANum",
    "META_ANS(Tar.is_ok(a1), a1, mc, x, k, H, %s, hk)" % hr_of("[]", MOK)),
    lambda a: "[]", MOK)
# XoErr
per_ans("Tar.XoErr{+line}", ("AStr",
    "(+v => XM.SBP(x, H, True{}, X.cxok(k), %s, {==}, hk))" % hr_of("[]", "True{}")),
    lambda a: "[]", "True{}")
# XoLinkT
QL = "Bool.and(%s, Bool.and(M.all_safe(todo), M.safe_c(tlast)))" % MOK
def linkt_hr(A):
    s1 = andl(sub(ap(A, ap(TF, R))), QL, "hs")
    return "XRA(x, H, %s, S.SUB_APP(%s, %s, H, %s), ho)" % (TF, A, ap(TF, R), s1)
KV = "X.hk(True{}, Tar.VKv{a1, a2})"
rest = andr(sub(ap(KV, ap(TF, R))), QL, "hs")
per_ans("Tar.XoLinkT{+todo, +tfds, +tlast}", ("AKv",
    "LINKT(Tar.is_ok(a1), a2, todo, tfds, tlast, mc, x, k, H, %s, ho, hk, %s, %s, %s)" % (
        andl(sub(ap(KV, ap(TF, R))), QL, "hs"),
        andl(MOK, "Bool.and(M.all_safe(todo), M.safe_c(tlast))", rest),
        andl("M.all_safe(todo)", "M.safe_c(tlast)", andr(MOK, "Bool.and(M.all_safe(todo), M.safe_c(tlast))", rest)),
        andr("M.all_safe(todo)", "M.safe_c(tlast)", andr(MOK, "Bool.and(M.all_safe(todo), M.safe_c(tlast))", rest)))),
    lambda a: "[]", "True{}")
# fix XoLinkT defaults
xo, rows = cases[-1]
rows = [(p, b if not b.startswith("DFLT") else dflt(linkt_hr("[]"))) for p, b in rows]
cases[-1] = (xo, rows)
# XoLink
per_ans("Tar.XoLink{+tfds}", ("AKv",
    "XM.XTCLOSE(tfds, Tar.is_ok(a1), a2, mc, x, k, H, %s, ho, hk, %s)" % (andl(sub(ap(TF, R)), MOK, "hs"), andr(sub(ap(TF, R)), MOK, "hs"))),
    lambda a: TF, MOK)
# XoUid / XoGid
per_ans("Tar.XoUid{}", ("AKv", "XUID(a1, a2, mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs"))), lambda a: "[]", MOK)
per_ans("Tar.XoGid{}", ("AKv", "XGID(a1, a2, mc, x, k, H, %s, hk, %s)" % (hr_of("[]", MOK), andr(sub(ap("[]", R)), MOK, "hs"))), lambda a: "[]", MOK)

o = []
o.append("""
# x_ans: an fs-layer state's answer, its invariant given (hs: its sbx
# with the answer as the trace reads it, ho, hk), gives a fine move
def XANS(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, ans: Tar.Ans, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hs: {X.sbx(xo, mc, X.view(ans), X.hx(x), H) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> X.fxk(Tar.x_ans(mc, xo, x, ans), k, H):
  match xo:""")
for xo, body in cases:
    o.append("    case %s:" % xo)
    if isinstance(body, str):
        o.append("      " + body)
    else:
        o.append("      match ans:")
        for row in body:
            o.append("        case %s:" % row[0])
            if len(row) > 2:
                o.append("          " + row[2])
            o.append("          " + row[1])
# XANSP: the same, the move handed on as a value with its equation (Fx
# and Ans are not Data: a state's answer is used once)
o.append("""
def FXP(-r0: Tar.Fx, k: Tar.Cx, +H: List<&2, T.Hd>) -> Type:
  Sigma<&1, &1, Tar.Fx, r => Sigma<&1, &1, {r0 == r : Tar.Fx}, _ => X.fxk(r, k, H)>>

def XANSP(+mc: Tar.Mc, xo: Tar.Xo, +x: Tar.Xs, ans: Tar.Ans, k: Tar.Cx, +H: List<&2, T.Hd>,
    +hs: {X.sbx(xo, mc, X.view(ans), X.hx(x), H) == True{} : Bool}, +ho: {X.xok(x) == True{} : Bool}, +hk: {X.cxok(k) == True{} : Bool})
    -> FXP(Tar.x_ans(mc, xo, x, ans), k, H):
  match xo:""")
def strip(p):
    return p.replace("+", "")
for xo, body in cases:
    o.append("    case %s:" % xo)
    if isinstance(body, str):
        o.append("      (Tar.x_ans(mc, %s, x, ans), ({==}, %s))" % (strip(xo), body))
    else:
        o.append("      match ans:")
        for row in body:
            p, b = row[0], row[1]
            o.append("        case %s:" % p)
            if len(row) > 2:
                o.append("          " + row[2])
                o.append("          (%s, ({==}, %s))" % (row[3], b))
            else:
                o.append("          (Tar.x_ans(mc, %s, x, %s), ({==}, %s))" % (strip(xo), strip(p), b))
open(out, "w").write(open(head).read() + open(tail).read() + "\n".join(o) + "\n")
