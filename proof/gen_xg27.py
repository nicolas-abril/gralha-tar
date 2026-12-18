#!/usr/bin/env python3
# python3 proof/gen_xg27.py > proof/xg27.bend
# bridge-xgz 10, layer 27: DLZ, a member's data loop over the gzip source
# for tar t (OqY, ls6 mwl), as wk7's loop at the sink SkY (kb False). Also
# builds xg44 (tar x, the model SkM) for gen_xg44.py: build("M").
# The statements (DLZT, MKDLZT, DLZ) are the loop's old ones; DLZ repacks
# wk7's result component by component (a whole-result conversion overflows
# the checker's stack). xg27 also exports wk7's helpers that its importers
# call (LWB2, LWK, HJZ, DROPZ) under their old names.
import os, re, sys
here = os.path.dirname(os.path.abspath(__file__))

L = "List<&2, U32>"
MHF = ["path", "kind", "mode", "uid", "gid", "size", "mtime", "ns", "uname", "gname", "link", "maj", "min"]
MHT = {"path": "String", "kind": "U32", "mode": "U32", "uid": "U32", "gid": "U32", "size": "U64.U64", "mtime": "U64.U64",
       "ns": "U32", "uname": "String", "gname": "String", "link": "String", "maj": "U32", "min": "U32"}
MH = "RL34.mh(" + ", ".join(MHF) + ")"
BM = "Nat.add(Nat.add(Pk.lenn(z), Pk.lenn(D)), 2n)"
HEAD = [("fd", "U32")] + [(f, MHT[f]) for f in MHF] + [("pad", "U32"), ("ip", "U32"), ("x", "Tar.Xs"), ("v", "Bool")]
TML = [("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"), ("log", "List<&2, Fs.Xe>")]

def sig(ps): return ", ".join(f"+{n}: {t}" for n, t in ps)
def arg(ps): return ", ".join(n for n, _ in ps)
def LT(a, b, v="True"): return f"{{Nat.is_lt({a}, {b}) == {v}{{}} : Bool}}"
def EQ(a, b, t=L): return f"{{{a} == {b} : {t}}}"
def POT(c, f, o): return f"Nat.add(Nat.add({c}, {c}), RL29.lw({f}, {o}))"
def SRC(gs, n, eof): return f"Tar.CGz{{{gs}, {n}, {eof}, ip}}"
KB = ["False{}"]
def GQT(T, n, eof, gs, b, c): return f"XG3.GQ<{KB[0]}, z, D, Rr.GWin{{Arr.AR.toArr({T}), {n}, {eof}, {gs}}}, {b}, {c}>"
def DRP(b, t): return f"List.drop(&2, U32, D, Nat.add(U64.to_nat({b}), U32.to_nat({t})))"
def APP(a, b): return f"List.append(&2, U32, {a}, {b})"

class Y:  # tar t: OqY{ky}, the log head xe_data(Ee, W)
    FIX = [("kb", "Bool"), ("ky", "U32"), ("ps", "M.Ps"), ("Ee", "Fs.Xe"), ("Lg", "List<&2, Fs.Xe>"), ("inp", L), ("z", L), ("D", L), ("out", L),
           ("th", "U32"), ("tr", "List<&2, Ft.Ev>"), ("ms", "List<&2, Fs.Mut>"), ("rest", L), ("DF", L), ("A", "Nat")]
    PS = "ps"
    LOGS = False
    SK = "WK0.SkY{ky, ps, tr, ms, Ee, Lg}"
    SKLOGS = "tr, ms, Lg"
    GZX = ""
    def MW(W, tr="tr", ms="ms", log="log"): return f"L6.mwl(ky, ps, Ee, Lg, {W}, inp, out, th, tr, ms)"
    MWE = MW
    IMPORTS = ["./ls6.bend as L6"]
class M_:  # tar x: the model, rl36 mwd; fmc of DF at the next head
    FIX = [("kb", "Bool"), ("w", "Fs.World"), ("fds", "List<&2, M.Fd>"), ("i", "Nat"), ("md", "U32"), ("t0", "U64.U64"), ("x0", "U32"), ("u0", "U32"), ("g0", "U32"), ("data", L),
           ("inp", L), ("z", L), ("D", L), ("out", L), ("th", "U32"), ("rest", L), ("DF", L), ("A", "Nat")]
    PS = "M.Ps{w, fds}"
    LOGS = True
    SK = "WK0.SkM{fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hnd}"
    SKLOGS = "tr, ms, log"
    GZX = (", +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}, "
           "+hnd: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}")
    def MW(W, tr="tr", ms="ms", log="log"): return f"RL36.mwd(w, fds, U32.to_nat(fd), {W}, inp, out, th, {tr}, {ms}, {log})"
    def MWE(W, tr="tr2", ms="ms2", log="log2"):
        return (f"Tar.Mw{{Tar.OqM{{}}, RL6.fmc(M.pr_ps(M.write(M.Ps{{w, fds}}, U32.to_nat(fd), {W})), U32.to_nat(fd), "
                f"Tar.u_nz(Ustar.b2u(Tar.xs_root(x))), uid, gid, mode, mtime, ns), inp, out, th, {tr}, {ms}, {log}}}")
    IMPORTS = ["../../bend2-libs/ustar/ustar.bend as Ustar", "./rl6.bend as RL6", "./rl36.bend as RL36"]

def build(mode):
    K = Y if mode == "Y" else M_
    KB[0] = "kb"
    COMMON = HEAD + K.FIX
    CS, CA = sig(COMMON), arg(COMMON)
    ST = [("f", "Nat"), ("o", "U64.U64"), ("left", "U64.U64"), ("t", "U32"), ("T", "Arr.D.BT"), ("n", "U32"), ("eof", "Bool")]
    STS = sig(ST) + ", -gs: Rr.Gs, +b: U64.U64, +c: Nat, +W: " + L + (", " + sig(TML) if K.LOGS else "")
    STSL = STS.replace("-gs: Rr.Gs", "gs: Rr.Gs")
    STA = "f, o, left, t, T, n, eof, gs, b, c, W" + (", tr, ms, log" if K.LOGS else "")
    X0 = f"Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{{Tar.WData{{fd, {MH}, left, t, pad}}, Arr.AR.toArr(T), {SRC('gs', 'n', 'eof')}}}, x, v), {K.MW('W')})"
    XH = f"Tar.m_turn(Tar.pl_go(f2, o2, Tar.AcWin{{Tar.WHead{{(t2 + pad : U32)}}, Arr.AR.toArr(T2), {SRC('gs2', 'n2', 'eof2')}}}, x, v), {K.MWE('DF')})"
    LOGS2 = "  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>\n" if K.LOGS else ""
    HP = LT(POT("c", "f", "o"), "1n+Nat.add(L8.k5(k), " + POT("c2", "f2", "o2") + ")")
    GZP = ("+gzv: Gz.Gzip<z, D>, +hzz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}, "
           f"+hn: {{U32.is_eq(ip, Tar.in_fd()) == Bool.not({KB[0]}) : Bool}}, "
           f"+hF: {{XG6.fsrc({KB[0]}, {K.PS}, ip, inp) == Some{{z}} : Maybe<&2, List<&2, U32>>}}, "
           "+hI: {Nat.is_lt(List.length(&2, U32, D), U64.up(64n, 1n)) == True{} : Bool}, "
           f"+eA: {{A == Nat.add(Nat.add({BM}, {BM}), 1n+{BM}) : Nat}}" + K.GZX)
    LOOP = (f"+R: {L}, g: {GQT('T', 'n', 'eof', 'gs', 'b', 'c')}, +hS: {EQ(DRP('b', 't'), APP('R', 'rest'))}, "
            f"+htn: {LT('U32.to_nat(n)', 'U32.to_nat(t)', 'False')}, +qb: Nat, +eb: {EQ('U64.to_nat(b)', 'RL41.dd(qb)', 'Nat')}, "
            f"+hR: {EQ('List.length(&2, U32, R)', 'U64.to_nat(left)', 'Nat')}, +hWD: {EQ(APP('W', 'R'), 'DF')}, "
            f"+hk: {LT('Nat.add(L8.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left)))', 'k')}, "
            f"+hL: {LT('Nat.add(2n+L8.k5(k), A)', POT('c', 'f', 'o'))}")
    LOOPA = "R, g, hS, htn, qb, eb, hR, hWD, hk, hL"
    o = []
    P = o.append
    if mode == "Y":
        P(f"""# GENERATED by proof/gen_xg27.py (python3 proof/gen_xg27.py > proof/xg27.bend)
# bridge-xgz 10, layer 27: DLZ, a member's data loop over the gzip source
# for tar t (OqY, ls6's mwl: the log head xe_data(Ee, W) holds the data
# written so far W): ls8 DL's twin over CGz, proved once in wk7 (any sink,
# any reader) and read here at the sink SkY{{ky, ps, tr, ms, Ee, Lg}} and
# reader GQ<kb> (kb False: the gzip'd stdin; True: a gzip'd archive file,
# lz32's). Exported: DLZT / MKDLZT (the
# loop's result: C steps (xg4 SE) to the look at the next head WHead{{t2 +
# pad}} with GQ at (T2, n2, eof2, gs2, b2, c2), drop(D, b2 + t2) == rest,
# t2 <= n2, 4 | b2, the log head xe_data(Ee, DF), the potential down by at
# most 5k), DLZ, and wk7's LWB2 / LWK / HJZ / DROPZ.""")
    else:
        P(f"""# GENERATED by proof/gen_xg44.py (python3 proof/gen_xg44.py > proof/xg44.bend)
# bridge-xgx 2, layer 44: DLX, a regular member's data loop over the gzip
# source for tar x (OqM, rl36 mwd(w, fds, fd, W, .., tr, ms, log): the data
# written so far W, the logs moving): rl46 DL's twin over CGz, proved once
# in wk7 (any sink, any reader) and read here at the sink SkM{{fd, w, fds,
# i, md, t0, x0, u0, g0, data, hf, hnd}} and the reader GQ<kb> (kb False:
# the gzip'd stdin; True: a gzip'd archive file, xg45 at kb True). Exported: DLZT / MKDLZT (the loop's result: C steps (xg4
# SE) to the look at the next head WHead{{t2 + pad}} with GQ at (T2, n2,
# eof2, gs2, b2, c2), drop(D, b2 + t2) == rest, t2 <= n2, 4 | b2, fmc of
# pr_ps(write(Ps{{w, fds}}, fd, DF)) and the logs tr2 / ms2 / log2 at the
# end, the potential down by at most 5k) and DLZ.""")
    imps = ["Base", "../core.bend as Tar", "../fs.bend as Fs", "../fsm.bend as M", "../fst.bend as Ft",
            "./rl29.bend as RL29", "./rl34.bend as RL34", "./rl41.bend as RL41"] + K.IMPORTS + [
            "./ls8.bend as L8", "./xg3.bend as XG3", "./xg4.bend as XG4", "./xg6.bend as XG6",
            "./wk0.bend as WK0", "./wk7.bend as WK7"]
    if mode == "Y":
        imps += ["./sk1.bend as SK1", "./rl37.bend as RL37", "./rl43.bend as RL43"]
    imps += ["../../bend2-libs/gzip-frame/SPEC.bend as Gz", "../../bend2-libs/gzip-frame/reader.bend as Rr",
             "../../bend2-libs/proof-kit/array.bend as Arr", "../../bend2-libs/proof-kit/packed.bend as Pk",
             "../../bend2-libs/u64/u64.bend as U64"]
    P("\n".join("import " + i for i in imps) + "\n")
    if mode == "Y":
        # wk7's helpers under xg27's names (its importers call them)
        w7 = open(os.path.join(here, "wk7.bend")).read()
        P("# wk7's helpers, as xg27 exported them\n")
        for nm in ["LWB2", "LWK", "HJZ", "DROPZ"]:
            i = w7.index("\ndef " + nm + "(") + 1
            j = w7.index(":\n", i)
            while w7[j - 1] in " ": j = w7.index(":\n", j + 1)
            head = w7[i:j]
            # the parameter names: top-level commas of the parameter list
            p0 = head.index("(") + 1
            depth, cur, names = 0, "", []
            k = p0
            while True:
                ch = head[k]
                if ch in "(<{[": depth += 1
                if ch in ")>}]":
                    if depth == 0: names.append(cur); break
                    depth -= 1
                if ch == "," and depth == 0:
                    names.append(cur); cur = ""
                else:
                    cur += ch
                k += 1
            ns_ = [re.match(r"\s*[+-]?([A-Za-z0-9_]+)\s*:", a).group(1) for a in names]
            P(f"{head}:\n  WK7.{nm}({', '.join(ns_)})\n")
    P(f"""# The loop's result
# -----------------

def DLZT(+k: Nat, {CS}, {STS}) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 =>
  Sigma<&1, &1, U32, n2 => Sigma<&1, &1, Bool, eof2 => Sigma<&1, &1, Rr.Gs, gs2 => Sigma<&1, &1, U64.U64, b2 => Sigma<&1, &1, Nat, c2 =>
{LOGS2}  Sigma<&1, &1, XG4.SE(C, {X0}, {XH}), _ =>
  Sigma<&1, &1, {GQT("T2", "n2", "eof2", "gs2", "b2", "c2")}, _ =>
  Sigma<&1, &1, {EQ(DRP("b2", "t2"), "rest")}, _ =>
  Sigma<&1, &1, {LT("U32.to_nat(n2)", "U32.to_nat(t2)", "False")}, _ =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {EQ("U64.to_nat(b2)", "RL41.dd(q)", "Nat")}>, _ =>
  {HP}>>>>>>>>>>>>>>>{">>>" if K.LOGS else ""}

def MKDLZT(+k: Nat, {CS}, {STS}, +C: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +eof2: Bool, gs2: Rr.Gs, +b2: U64.U64, +c2: Nat,{" +tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>," if K.LOGS else ""}
    se: XG4.SE(C, {X0}, {XH}), g2: {GQT("T2", "n2", "eof2", "gs2", "b2", "c2")},
    +hS: {EQ(DRP("b2", "t2"), "rest")}, +htn: {LT("U32.to_nat(n2)", "U32.to_nat(t2)", "False")}, +q: Nat, +eq: {EQ("U64.to_nat(b2)", "RL41.dd(q)", "Nat")},
    +hp: {HP}) -> DLZT(k, {CA}, {STA}):
  (C, (f2, (o2, (T2, (t2, (n2, (eof2, (gs2, (b2, (c2, {"(tr2, (ms2, (log2, " if K.LOGS else ""}(se, (g2, (hS, (htn, ((q, eq), hp{")" * (18 if K.LOGS else 15)}
""")
    # the instance: wk7's DLZ at the sink, repacked
    W7 = f"WK7.DLZT(k, {arg(HEAD)}, {K.SK}, {KB[0]}, inp, z, D, out, th, rest, DF, A, f, o, left, t, T, n, eof, gs, b, c, W, {K.SKLOGS})"
    FL = ["C", "f2", "o2", "T2", "t2", "n2", "eof2", "gs2", "b2", "c2", "tr2", "ms2", "log2", "se", "g2", "hS", "htn", "qq", "hp"]
    LIN = {"gs2", "se", "g2", "qq"}
    body, ind, cur = "", 2, "r"
    for n_, fld in enumerate(FL[:-1]):
        nxt = f"q{n_ + 1}"
        last = n_ == len(FL) - 2
        b2 = FL[-1] if last else nxt
        pre = "" if fld in LIN else "+"
        pre2 = "+" if last else ""
        body += " " * ind + f"match {cur}:\n" + " " * (ind + 2) + f"case ({pre}{fld}, {pre2}{b2}):\n"
        ind += 4
        cur = nxt
    body += " " * ind + "match qq:\n" + " " * (ind + 2) + "case (+q, +eq):\n"
    ind += 4
    MKA = "C, f2, o2, T2, t2, n2, eof2, gs2, b2, c2, " + ("tr2, ms2, log2, " if K.LOGS else "") + "se, g2, hS, htn, q, eq, hp"
    body += " " * ind + f"MKDLZT(k, {CA}, {STA}, {MKA})\n"
    GZXA = ", hf, hnd" if K.LOGS else ""
    HFK, HFA = "", "hF"
    if K.LOGS:  # the model's sink: wk7's source fact at sps(SkM, fd, []), by kb's cases
        HFS = "+kb: Bool, +fd: U32, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +data: List<&2, U32>" + K.GZX + ", +ip: U32, +inp: List<&2, U32>, +z: List<&2, U32>"
        HFK = (f"# the source fact at the sink's file system, by kb's cases (at a free kb the\n"
               f"# conversion overflows the stock checker's stack)\n"
               f"def HFK({HFS}, +hF: {{XG6.fsrc(kb, M.Ps{{w, fds}}, ip, inp) == Some{{z}} : Maybe<&2, List<&2, U32>>}})\n"
               f"    -> {{XG6.fsrc(kb, WK0.sps({K.SK}, fd, []), ip, inp) == Some{{z}} : Maybe<&2, List<&2, U32>>}}:\n"
               f"  match kb:\n    case False{{}}:\n      hF\n    case True{{}}:\n      hF\n\n")
        HFA = "HFK(kb, fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hnd, ip, inp, z, hF)"
    P(f"""# The loop: wk7's at the sink
# ---------------------------

def DLZ.a(+k: Nat, {CS}{K.GZX}, {STS}, r: {W7}) -> DLZT(k, {CA}, {STA}):
{body}
{HFK}# Exported: the member's data loop over the gzip source
def DLZ(+k: Nat, {CS}, {GZP}, {STSL}, {LOOP}) -> DLZT(k, {CA}, {STA}):
  DLZ.a(k, {CA}{GZXA}, {STA},
    WK7.DLZ(k, {arg(HEAD)}, {K.SK}, {KB[0]}, inp, z, D, out, th, rest, DF, A, gzv, hzz, hn, {HFA}, hI, eA, {{==}}, f, o, left, t, T, n, eof, gs, b, c, W, {K.SKLOGS}, {LOOPA}))
""")
    return "\n".join(o)

if __name__ == "__main__":
    sys.stdout.write(build("Y"))
