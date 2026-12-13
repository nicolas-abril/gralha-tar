# Writes proof/gzr5.bend (tar_gz_bad, layer 5: the fs layer never stops
# the model). gen_su1.py's lemma list with su1's root case split dropped:
# every fs move's request is one the model answers without ending the run.
# Run from bend2-tar-demo: python3 proof/gen_gzr5.py > proof/gzr5.bend
import sys
XS = "x"
def rm(body_false, ind="  "):
    return "\n".join(ind + l for l in body_false.split("\n"))
def T(call):
    return "{fnk(Tar.%s) == True{} : Bool}" % call
L = []
def lem(name, params, call, body, doc=None):
    if doc: L.append("# "+doc)
    if "match x:" not in body: params = params.replace("x: Tar.Xs", "+x: Tar.Xs")
    L.append("def %s(%s) -> %s:" % (name, params, T(call)))
    L.append(body)
    L.append("")
def ind(s, n):
    return "\n".join(" "*n + l for l in s.split("\n"))
E = "{==}"
lem("XFAIL", "+mc: Tar.Mc, x: Tar.Xs, +what: String, +e: U32", "x_fail(mc, x, what, e)", rm(E))
lem("XLMM", "m: Hd.Mh, +mc: Tar.Mc, x: Tar.Xs, +sm: U32", "x_lmeta_m(m, mc, x, sm)",
    "  match m:\n    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:\n" + rm(E, "      "),
    "the last component's metadata: own is b2u(root) = 0")
lem("XLM", "+mc: Tar.Mc, x: Tar.Xs, +sm: U32", "x_lmeta(mc, x, sm)", "  XLMM(Tar.mc_m(mc), mc, x, sm)")
lem("XNSKIP", "+mc: Tar.Mc, x: Tar.Xs", "x_nod_skip(mc, x)", rm(E))
lem("XNU", "fifo: Bool, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, x: Tar.Xs", "x_nod_u(fifo, mode, maj, min, mc, x)",
    "  match fifo:\n    case True{}:\n" + rm(E, "      ") + "\n    case False{}:\n      XNSKIP(mc, x)",
    "as non-root a FIFO's mknod (kind 4: not a device) or the skip")
lem("XNR", "root: Bool, +k: U32, +mode: U32, +maj: U32, +min: U32, +mc: Tar.Mc, x: Tar.Xs", "x_nod_r(root, k, mode, maj, min, mc, x)",
    "  match root:\n    case True{}:\n      {==}\n    case False{}:\n      XNU(U32.is_eq(k, 54), mode, maj, min, mc, x)")
lem("XNOD", "m: Hd.Mh, +mc: Tar.Mc, x: Tar.Xs", "x_nod(m, mc, x)",
    "  match m:\n    case Hd.Mh{path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min}:\n      XNR(Tar.xs_root(x), kind, mode, maj, min, mc, x)")
lem("XLG", "todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, x: Tar.Xs", "x_link_go(todo, tfds, tlast, mc, x)",
    "  match todo:\n    case Nil{}:\n" + rm(E, "      ") + "\n    case Con{h, t}:\n" + rm(E, "      "))
lem("XLS", "bad: Bool, +tc: List<&2, String>, +mc: Tar.Mc, x: Tar.Xs", "x_link_start(bad, tc, mc, x)",
    "  match bad:\n    case True{}:\n" + rm(E, "      ") + "\n    case False{}:\n      XLG(Tar.ini(tc), [], Tar.lst(tc), mc, x)")
lem("XSYM", "nul: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_sym(nul, mc, x)",
    "  match nul:\n    case True{}:\n" + rm(E, "      ") + "\n    case False{}:\n" + rm(E, "      "))
lem("XMAKE", "dir: Bool, sym: Bool, hl: Bool, nod: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_make(dir, sym, hl, nod, mc, x)",
    "\n".join([
    "  match dir, sym, hl, nod:",
    "    case True{}, s, h, n:", rm(E, "      "),
    "    case False{}, True{}, h, n:",
    "      XSYM(Tar.has_nul(Tar.mh_link(Tar.mc_m(mc))), mc, x)",
    "    case False{}, False{}, True{}, n:",
    "      XLS(Tar.has_dd(Tar.comps(Tar.mh_link(Tar.mc_m(mc)))) || Tar.lnil(Tar.comps(Tar.mh_link(Tar.mc_m(mc)))), Tar.comps(Tar.mh_link(Tar.mc_m(mc))), mc, x)",
    "    case False{}, False{}, False{}, True{}:",
    "      XNOD(Tar.mc_m(mc), mc, x)",
    "    case False{}, False{}, False{}, False{}:", rm(E, "      ")]))
K = "Tar.mh_kind(Tar.mc_m(mc))"
lem("XCREATE", "+mc: Tar.Mc, x: Tar.Xs", "x_create(mc, x)",
    "  XMAKE(U32.is_eq(%s, 53), U32.is_eq(%s, 50), U32.is_eq(%s, 49), U32.is_eq(%s, 54) || U32.is_eq(%s, 51) || U32.is_eq(%s, 52), mc, x)" % ((K,)*6))
lem("XSELF", "same: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_self(same, mc, x)",
    "  match same:\n    case True{}:\n" + rm(E, "      ") + "\n    case False{}:\n" + rm(E, "      "),
    "a hard link to its own name skipped, or the old name unlinked")
lem("XFINAL", "fin: Bool, dir: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_final(fin, dir, mc, x)",
    "\n".join(["  match fin, dir:",
    "    case True{}, d:", rm(E, "      "),
    "    case False{}, True{}:", rm(E, "      "),
    "    case False{}, False{}:", "      XSELF(U32.is_eq(Tar.mh_kind(Tar.mc_m(mc)), 49) && M.seq(Tar.comps(Tar.mh_link(Tar.mc_m(mc))), Tar.mc_comps(mc)), mc, x)"]))
lem("XGO", "mc: Tar.Mc, x: Tar.Xs", "x_go(mc, x)",
    "\n".join(["  match mc:",
    "    case Tar.Mc{+m, todo, +last, +comps, pops, +off, +fin, +raw, +dev, +ino}:",
    "      match todo, pops:",
    "        case td, 1n+p:", "          {==}",
    "        case Con{c, t}, 0n:", rm(E, "          "),
    "        case Nil{}, 0n:",
    "          XFINAL(fin, U32.is_eq(Tar.mh_kind(m), 53), Tar.Mc{m, [], last, comps, 0n, off, fin, raw, dev, ino}, x)"]),
    "the next move of a member: close, open, or make")
lem("XOGC", "none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, x: Tar.Xs", "x_og_c(none, hit, n, c, mc, x)",
    "\n".join(["  match none, hit:",
    "    case True{}, h:", "      XGO(mc, x)",
    "    case False{}, True{}:", "      XGO(Tar.mc_own(False{}, c, mc), x)",
    "    case False{}, False{}:", rm(E, "      ")]))
lem("XOG", "+mc: Tar.Mc, x: Tar.Xs", "x_og(mc, x)",
    "  XOGC(String.eq(Tar.mh_gname(Tar.mc_m(mc)), \"\"), String.eq(Tar.mh_gname(Tar.mc_m(mc)), Tar.ic_name(Tar.xs_cg(x))), Tar.mh_gname(Tar.mc_m(mc)), Tar.xs_cg(x), mc, x)")
lem("XOUC", "none: Bool, hit: Bool, +n: String, +c: Tar.Ic, +mc: Tar.Mc, x: Tar.Xs", "x_ou_c(none, hit, n, c, mc, x)",
    "\n".join(["  match none, hit:",
    "    case True{}, h:", "      XOG(mc, x)",
    "    case False{}, True{}:", "      XOG(Tar.mc_own(True{}, c, mc), x)",
    "    case False{}, False{}:", rm(E, "      ")]))
lem("XOU", "+mc: Tar.Mc, x: Tar.Xs", "x_ou(mc, x)",
    "  XOUC(String.eq(Tar.mh_uname(Tar.mc_m(mc)), \"\"), String.eq(Tar.mh_uname(Tar.mc_m(mc)), Tar.ic_name(Tar.xs_cu(x))), Tar.mh_uname(Tar.mc_m(mc)), Tar.xs_cu(x), mc, x)")
lem("XUID", "+k: U32, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_uid_ans(k, v, mc, x)",
    rm("XOG(Tar.mc_own(True{}, Tar.ic_new(Tar.mh_uname(Tar.mc_m(mc)), U32.is_eq(k, 1), v), mc), Tar.xs_set_cu(%s, Tar.ic_new(Tar.mh_uname(Tar.mc_m(mc)), U32.is_eq(k, 1), v)))" % XS))
lem("XGID", "+k: U32, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_gid_ans(k, v, mc, x)",
    rm("XGO(Tar.mc_own(False{}, Tar.ic_new(Tar.mh_gname(Tar.mc_m(mc)), U32.is_eq(k, 1), v), mc), Tar.xs_set_cg(%s, Tar.ic_new(Tar.mh_gname(Tar.mc_m(mc)), U32.is_eq(k, 1), v)))" % XS))
lem("XUDEV", "dev: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_udev(dev, mc, x)",
    "  match dev:\n    case True{}:\n      XNSKIP(mc, x)\n    case False{}:\n      XGO(mc, x)")
lem("XOWN", "rt: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_own(rt, mc, x)",
    "  match rt:\n    case True{}:\n      XOU(mc, x)\n    case False{}:\n      XUDEV(U32.is_eq(%s, 51) || U32.is_eq(%s, 52), mc, x)" % (K, K),
    "a member's start, whatever rt says (lookups ask nothing privileged)")
lem("XOPENP", "ok: Bool, noent: Bool, again: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_open_p(ok, noent, again, v, mc, x)",
    "\n".join(["  match ok, noent, again:",
    "    case True{}, n, a:", rm("XGO(Tar.mc_next(mc), Tar.xs_push(%s, Tar.mc_head(mc), v))" % XS, "      "),
    "    case False{}, True{}, False{}:", rm(E, "      "),
    "    case False{}, True{}, True{}:", "      XFAIL(mc, x, \"Cannot open \" ++ Tar.mc_head(mc), v)",
    "    case False{}, False{}, a:", "      XFAIL(mc, x, \"Cannot open \" ++ Tar.mc_head(mc), v)"]))
lem("XMADE", "dir: Bool, sym: Bool, reg: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_made(dir, sym, reg, v, mc, x)",
    "\n".join(["  match dir, sym, reg:",
    "    case True{}, s, r:", rm(E, "      "),
    "    case False{}, True{}, r:", "      XLM(mc, x, 0)",
    "    case False{}, False{}, True{}:", rm(E, "      "),
    "    case False{}, False{}, False{}:", "      XLM(mc, x, 1)"]))
lem("XFANS", "ok: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_final_ans(ok, v, mc, x)",
    "  match ok:\n    case True{}:\n      XMADE(U32.is_eq(%s, 53), U32.is_eq(%s, 50), U32.is_eq(%s, 48), v, mc, x)\n    case False{}:\n      XFAIL(mc, x, \"Cannot create\", v)" % (K, K, K))
lem("XFEX", "ok: Bool, ex: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_final_ex(ok, ex, v, mc, x)",
    "\n".join(["  match ok, ex:",
    "    case True{}, e:", "      XFANS(True{}, v, mc, x)",
    "    case False{}, True{}:", rm(E, "      "),
    "    case False{}, False{}:", "      XFANS(False{}, v, mc, x)"]),
    "a directory's mkdirat answered")
lem("XDIRST", "made: Bool, dir: Bool, +st: Tar.Stt, +mc: Tar.Mc, x: Tar.Xs", "x_dir_st(made, dir, st, mc, x)",
    "\n".join(["  match made, dir:",
    "    case m, True{}:", rm(E, "      "),
    "    case True{}, False{}:", rm(E, "      "),
    "    case False{}, False{}:", rm(E, "      ")]),
    "a directory's name looked at")
lem("XFINST", "same: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_fin_st(same, mc, x)",
    "  match same:\n    case True{}:\n      XLM(mc, x, 1)\n    case False{}:\n" + rm(E, "      "),
    "a deferred directory's name looked at, at the end")
lem("XUNL", "gone: Bool, rmdir: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_unlinked(gone, rmdir, mc, x)",
    "\n".join(["  match gone, rmdir:",
    "    case True{}, r:", "      XCREATE(mc, x)",
    "    case False{}, False{}:", rm(E, "      "),
    "    case False{}, True{}:", "      XCREATE(mc, x)"]))
lem("XTCLOSE", "tfds: List<&2, U32>, ok: Bool, +err: U32, +mc: Tar.Mc, x: Tar.Xs", "x_tclose(tfds, ok, err, mc, x)",
    "\n".join(["  match tfds, ok:",
    "    case Con{h, t}, o:", rm(E, "      "),
    "    case Nil{}, True{}:", rm(E, "      "),
    "    case Nil{}, False{}:", "      XFAIL(mc, x, \"Cannot hard link\", err)"]))
lem("XLINKT", "ok: Bool, +v: U32, +todo: List<&2, String>, +tfds: List<&2, U32>, +tlast: String, +mc: Tar.Mc, x: Tar.Xs", "x_linkt(ok, v, todo, tfds, tlast, mc, x)",
    "  match ok:\n    case True{}:\n      XLG(todo, v <> tfds, tlast, mc, x)\n    case False{}:\n      XTCLOSE(tfds, False{}, v, mc, x)")
lem("XMKDP", "ok: Bool, +v: U32, +mc: Tar.Mc, x: Tar.Xs", "x_mkdir_p(ok, v, mc, x)",
    "  match ok:\n    case True{}:\n" + rm(E, "      ") + "\n    case False{}:\n      XFAIL(mc, x, \"Cannot mkdir \" ++ Tar.mc_head(mc), v)")
lem("XMETA", "ok: Bool, +e: U32, +mc: Tar.Mc, x: Tar.Xs", "x_meta_ans(ok, e, mc, x)",
    "  match ok:\n    case True{}:\n" + rm(E, "      ") + "\n    case False{}:\n      XFAIL(mc, x, \"Cannot change metadata\", e)")
ANS = [("AGo", ""), ("AArgs", "a1"), ("AEnv", "a1"), ("ANum", "+e"), ("ASize", "a1"), ("AData", "a1"), ("AArr", "a1"),
       ("AKv", "+k, +v"), ("AStat", "a1, a2, a3"), ("ANames", "a1, a2"), ("AStr", "a1, a2"), ("ARead", "a1, a2, a3"),
       ("AWr", "a1, a2"), ("AWho", "a1, a2, a3"), ("AWords", "a1")]
def by_ans(want, body, ind):
    out = [ind+"match ans:"]
    for c, f in ANS:
        if c == want and c == "AStat": f = "+k, +v, ws"
        out.append(ind+"  case Tar.%s{%s}:" % (c, f))
        if c == want:
            out.append(ind+"    "+body)
        else:
            out.append(rm(E, ind+"    "))
    return "\n".join(out)
XA = [("Tar.XoOpenP{again}", "AKv", "XOPENP(Tar.is_ok(k), U32.is_eq(k, 1), again, v, mc, x)"),
      ("Tar.XoMkdirP{}", "AKv", "XMKDP(Tar.is_ok(k) || U32.is_eq(k, 2), v, mc, x)"),
      ("Tar.XoFinal{}", "AKv", "XFEX(Tar.is_ok(k), U32.is_eq(%s, 53) && U32.is_eq(k, 2), v, mc, x)" % K),
      ("Tar.XoUnlink{rmdir}", "AKv", "XUNL(Tar.is_ok(k) || U32.is_eq(k, 1), rmdir, mc, x)"),
      ("Tar.XoMeta{}", "ANum", "XMETA(Tar.is_ok(e), e, mc, x)"),
      ("Tar.XoErr{line}", "AStr", None),
      ("Tar.XoLinkT{todo, tfds, tlast}", "AKv", "XLINKT(Tar.is_ok(k), v, todo, tfds, tlast, mc, x)"),
      ("Tar.XoLink{tfds}", "AKv", "XTCLOSE(tfds, Tar.is_ok(k), v, mc, x)"),
      ("Tar.XoUid{}", "AKv", "XUID(k, v, mc, x)"),
      ("Tar.XoGid{}", "AKv", "XGID(k, v, mc, x)"),
      ("Tar.XoDirSt{made}", "AStat", "+st = Tar.stt_of(ws)\n          XDIRST(made, Tar.is_ok(k) && U32.is_eq(Tar.stt_t(st), 2), st, mc, x)"),
      ("Tar.XoDir2{}", "AKv", "XFANS(Tar.is_ok(k), v, mc, x)"),
      ("Tar.XoFinSt{}", "AStat", "XFINST(Tar.is_ok(k) && Tar.mc_same(Tar.stt_of(ws), mc), mc, x)")]
body = ["  match xo:",
    "    case Tar.XoSay{}:", "      XOWN(Tar.xs_root(x), mc, x)",
    "    case Tar.XoClose{}:", "      XGO(mc, x)",
    "    case Tar.XoSkip{}:", rm(E, "      "),
    "    case Tar.XoTClose{tfds, ok, err}:", "      XTCLOSE(tfds, ok, err, mc, x)"]
for xo, want, call in XA:
    body.append("    case %s:" % xo)
    if call is None:
        body.append("      match ans:")
        for c, f in ANS:
            body.append("        case Tar.%s{%s}:" % (c, f)); body.append(rm(E, "          "))
    else:
        body.append(by_ans(want, call, "      "))
lem("XANS", "+mc: Tar.Mc, xo: Tar.Xo, ans: Tar.Ans, x: Tar.Xs", "x_ans(mc, xo, x, ans)", "\n".join(body), "an fs answer taken")
lem("XPICK", "empty: Bool, unsafe: Bool, v: Bool, +mc: Tar.Mc, x: Tar.Xs", "x_pick(empty, unsafe, v, mc, x)",
    "\n".join(["  match empty, unsafe, v:",
    "    case True{}, u, w:", rm(E, "      "),
    "    case False{}, True{}, w:", rm(E, "      "),
    "    case False{}, False{}, True{}:", rm(E, "      "),
    "    case False{}, False{}, False{}:", "      XOWN(Tar.xs_root(x), mc, x)"]),
    "a member's start")
HEAD = '''# tar_gz_bad, layer 5: the fs layer never stops the model. Every move of
# core.bend's fs layer (an Fx) is a request the model answers and goes on
# with (fnk: one of tar x's requests, never QArgs, QEnv, QSize, QDie,
# QDone or QExit, which m_answer may end the run on), the member skipped,
# or its data taken.
# Generated by proof/gen_gzr5.py (gen_su1.py's lemma list, its root
# split dropped: here any Xs will do).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fsm.bend as M

# a request tar x makes that the model answers without ending the run
# (not QArgs, QEnv, QSize, QDie, QDone, QExit, nor tar c's)
def ns(q: Tar.Req) -> Bool:
  match q:
    case Tar.QThreads{}:
      True{}
    case Tar.QFillIn{n, off, a, s, k}:
      True{}
    case Tar.QSay{l}:
      True{}
    case Tar.QPrint{l}:
      True{}
    case Tar.QEntry{m}:
      True{}
    case Tar.QStatAt{d, n, f}:
      True{}
    case Tar.QErrText{e}:
      True{}
    case Tar.QLTime{t}:
      True{}
    case Tar.QWrite{fd, a, s, n}:
      True{}
    case Tar.QClose{fd}:
      True{}
    case Tar.QOpenAt{d, n, fl, md}:
      True{}
    case Tar.QMkdirAt{d, n, md}:
      True{}
    case Tar.QUnlinkAt{d, n, r}:
      True{}
    case Tar.QSymlinkAt{t, d, n}:
      True{}
    case Tar.QLinkAt{od, on, d, n}:
      True{}
    case Tar.QMknodAt{d, n, t, md, mj, mi}:
      True{}
    case Tar.QFMeta{fd, own, u, g, md, t, ns}:
      True{}
    case Tar.QLMetaAt{d, n, own, u, g, sm, md, t, ns}:
      True{}
    case Tar.QWho{}:
      True{}
    case Tar.QUserId{n}:
      True{}
    case Tar.QGroupId{n}:
      True{}
    case _:
      False{}

def fnk(r: Tar.Fx) -> Bool:
  match r:
    case Tar.FxQ{q, xo, mc, x}:
      ns(q)
    case Tar.FxSkip{x}:
      True{}
    case Tar.FxData{x, fd, m}:
      True{}

'''
print(HEAD + "\n".join(L), end="")
