# gen_cg8k.py: the keb emission chains' twins for tar cz's gzip scan step (bridge-gzo 32).
#   python3 gen_cg8k.py 4 > cg8k4.bend   (keb2 + keb4: KCKPX .. KLNKPX)
#   python3 gen_cg8k.py 5 > cg8k5.bend   (keb6 + cg8k5.bend.in: KXKPX, KXFPX, KEM2PX, KEMBX, LPIX)
#   python3 gen_cg8k.py 6 > cg8k6.bend   (keb9 + keb10 + cg8k6.bend.in: .. KEBX)
#   python3 gen_cg8k.py 7 > cg8k7.bend   (keb12 + cg8k7.bend.in: .. KELBX)
# Read from the keb TEXT (keb*.bend): every def whose goal mentions KEB0.PO is twinned
# (name + "X"); the goal KEB0.PO(w, roots0, C, D, L, g, gn, io) becomes G8K3.GXJ(w, roots0,
# C, L, g, gn, io, gout, T0, w0, Bz, U, B40, B64) (the image frame and the image move's G ->
# LXFP); D is fixed to D0 = to_nat(cfg_depth C) (a D parameter stays, unused, as Dz); the
# parameters gout T0 w0 Bz U B40 B64 eU hgz hbx hob are added (those not there) and passed
# on. Leaves: keb2 KCKP's (KE1.KFILL, KEB1.KFILLB) pair -> G8K1.KFILLX with hej :=
# G8K3.GEJ(.., gq) (the image's G at the fill); every other PO leaf (deaths, CE15.LEAF
# requests, KEB8.LERR) -> G8K3.POGX(.., leaf, {==}); KEB7.LPI -> G8K5.LPIX.
import re, sys
D0 = "U32.to_nat(Tar.cfg_depth(C))"
SNK = f"CE4.snk({D0}, acc, pp)"
OPEN, CLOSE = "([{", ")]}"
def close_of(t, i):
    d = 0; j = i
    while True:
        c = t[j]
        if c == '"':
            j = t.index('"', j + 1)
        elif c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
            if d == 0:
                return j
        j += 1
def split_top(s):
    out, d, cur, j = [], 0, 0, 0
    while j < len(s):
        c = s[j]
        if c == '"':
            j = s.index('"', j + 1)
        elif c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
        elif c == ',' and d == 0:
            out.append(s[cur:j].strip()); cur = j + 1
        j += 1
    out.append(s[cur:].strip())
    return out
IDC = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.")
def find_calls(t, name):
    res, i = [], 0
    while True:
        i = t.find(name + "(", i)
        if i < 0:
            return res
        if i == 0 or t[i - 1] not in IDC:
            res.append(i)
        i += 1
def rewrite_calls(t, name, fn):
    for i in reversed(find_calls(t, name)):
        o = i + len(name)
        c = close_of(t, o)
        t = t[:i] + fn(split_top(t[o + 1:c])) + t[c + 1:]
    return t
def call_parts(x):
    o = x.index("(")
    assert close_of(x, o) == len(x) - 1, x[-80:]
    return x[:o], split_top(x[o + 1:-1])
def nbw(x):
    f, a = call_parts(x)
    return f + "(" + ", ".join(a[:-1] + [f"CG3.nb({a[-1]})"]) + ")"
def chunks(t):
    i = t.index("\ndef ") + 1
    head, rest = t[:i], t[i:]
    parts = re.split(r"(?m)^(?=def )", rest)
    return head, [p for p in parts if p]
def def_name(ch):
    return re.match(r"def ([A-Za-z0-9_.]+)\(", ch).group(1)
def sig(ch):
    o = ch.index("(")
    c = close_of(ch, o)
    k = ch.index("->", c) + 3
    m = re.search(r":\n", ch[k:])
    rc = k + m.start()
    return o, c, k, rc
def params(P):
    ps = []
    for x in split_top(P):
        if re.match(r"[+-]?\w+\s*:", x) or not ps:
            ps.append(x)
        else:
            ps[-1] += ", " + x
    return ps
def pnames(P):
    return [re.match(r"[+-]?(\w+)\s*:", x).group(1) for x in params(P) if x]

IO = "fds, inp, out, th, tr, mu, log"
GXA = "gout, T0, w0, Bz, U, B40, B64"
def gxj(a):
    assert len(a) == 14, a
    w, r0, c, d, l, g, gn = a[:7]
    return f"G8K3.GXJ({w}, {r0}, {c}, {l}, {g}, {gn}, {', '.join(a[7:])}, {GXA})"
def extras(bxn, sink):
    return [("gout", "+gout: List<&2, U32>"), ("T0", "+T0: Arr.D.BT"), ("w0", "+w0: Nat"), ("Bz", "+Bz: Tar.Bx"),
         ("U", "+U: Nat"), ("B40", "+B40: Nat"), ("B64", "+B64: Nat"), ("eU", "+eU: {U64.up(32n, 1n) == U : Nat}"),
         ("hgz", f"+hgz: {{Tar.cfg_gz(Tar.bx_cfg({bxn})) == True{{}} : Bool}}"), ("hbx", f"hbx: CG3F.BXR(CG3.nb({bxn}), Bz, L)"),
         ("hob", f"hob: CG3G2.FW({D0}, T0, w0, L, {sink})")]
HOBT = f"CG5.TRG(Words.Sink, ob, {SNK}, eob, s => CG3G2.FW({D0}, T0, w0, L, s), hob)"
hobk = {}
CUR = {"io": IO, "hd": "hd"}
def pog(g, leaf, gn=None, hd=None):
    return (f"G8K3.POGX(w, roots0, C, L, {g}, {gn or nbw(g)}, {CUR['io']}, {GXA}, {hd or CUR['hd']}, h2, hBL, {leaf}, {{==}})")

def twin_def(ch, extras_of, renames, orig, leafs):
    name = def_name(ch)
    if name == "LPI":
        o, c, k, rc = sig(ch)
        P = re.sub(r"(?<![\w.])ob(?![\w:])", SNK, ch[o + 1:c].replace("ob: Words.Sink", "+acc: List<&2, U32>, +pp: U32"))
        rest = re.sub(r"(?<![\w.])ob(?![\w])", SNK, ch[c:])
        ch = ch[:o + 1] + P + rest
    o, c, k, rc = sig(ch)
    P = ch[o + 1:c]
    have = pnames(P)
    bxn = "bx" if "bx" in have else "bx2"
    assert bxn in have and "C" in have and "L" in have, name
    if "acc" in have and "pp" in have:
        sink = SNK; hobk[name] = "snk"
    else:
        assert "ob" in have, name
        sink = "ob"; hobk[name] = "ob"
    CUR["io"] = IO if "mu" in have else IO.replace("mu", "ms")
    CUR["hd"] = "hd" if "hd" in have else "hd0"
    EX = extras(bxn, sink)
    add = [n for n, _ in EX if n not in have]
    extras_of[name] = add
    P = P.rstrip() + ",\n    " + ", ".join(t for n, t in EX if n in add)
    P = re.sub(r"\+D: Nat\b", "+Dz: Nat", P)
    R = ch[k:rc]
    Bz = ch[rc:]
    out = f"def {name}X(" + P + ") " + ch[c + 1:k].strip() + " " + R + Bz
    out = re.sub(r"(?<![\w.])D(?![\w])", D0, out)
    out = rewrite_calls(out, "KEB0.PO", gxj)
    for f in leafs:
        out = f(out)
    def ren(a, new, callee):
        ex = list(extras_of[callee])
        if callee == "LPI":
            assert a[18] == SNK, a[18]
            a = a[:18] + ["acc", "pp"] + a[19:]
        if hobk[name] == "ob" and hobk[callee] == "snk":
            ex = [HOBT if x == "hob" else x for x in ex]
        return f"{new}({', '.join(a + ex)})"
    for old, new, callee in renames:
        out = rewrite_calls(out, old, lambda a, new=new, callee=callee: ren(a, new, callee))
    for n in orig[1]:
        out = re.sub(r"(?<![\w.])" + re.escape(n) + r"\(", orig[0] + "." + n + "(", out)
    return out

def twin_file(t, mod, extras_of, renames, leafs, skip=()):
    head, cs = chunks(t)
    tw, other = [], []
    for ch in cs:
        o, c, k, rc = sig(ch)
        (tw if "KEB0.PO(" in ch[k:rc] else other).append(def_name(ch))
    loc = [(n, n + "X", n) for n in tw if n not in skip]
    body = []
    for ch in cs:
        n = def_name(ch)
        if n in tw and n not in skip:
            body.append(twin_def(ch, extras_of, loc + renames, (mod, other), leafs))
    return "\n".join(body), tw, other

# keb2's leaves
def die_leaves(t):
    t = t.replace("case False{}, r:", "case False{}, +r:")
    out, i = [], 0
    while True:
        j = t.find("(Unit{}, (", i)
        if j < 0:
            out.append(t[i:]); return "".join(out)
        e = close_of(t, j)
        tup = t[j:e + 1]
        a = split_top(tup[1:-1])
        assert a[0] == "Unit{}", a
        b = split_top(a[1][1:-1])
        g = b[0]
        out.append(t[i:j]); out.append(pog(g, tup))
        i = e + 1
def kfill_leaf(t):
    cs = [i for i in find_calls(t, "SOK") if "KE1.KFILL(" in t[i:close_of(t, i + 3)]]
    if not cs:
        return t
    assert len(cs) == 1
    i = cs[0]
    e = close_of(t, i + 3)
    s = split_top(t[i + 4:e])
    assert len(s) == 9, len(s)
    hs = s[7]
    lam = s[8]
    j = lam.index("(KE1.KFILL(")
    pair = split_top(lam[j + 1:close_of(lam, j)])
    f, a = call_parts(pair[0])
    assert f == "KE1.KFILL" and len(a) == 42, len(a)
    f2, b = call_parts(pair[1])
    assert f2 == "KEB1.KFILLB" and len(b) == 26, len(b)
    bxn = a[11]
    assert bxn.startswith("CG3.nb(") and bxn.endswith(")"), bxn
    bxt = bxn[len("CG3.nb("):-1]
    sc, fuel = a[10], a[29]
    H, fd, sz, ph = a[24:28]
    hmv, hW = b[20], b[21]
    assert hmv == "hmv" and hW == "hW", (hmv, hW)
    eu4 = "Equal.trans(Nat, Arr.C4.Nat.up(32n, 1n), U64.up(32n, 1n), U, G8K3.UPC(32n, 1n), eU)"
    gej = f"G8K3.GEJ({H}, {fd}, {sz}, {ph}, {sc}, {fuel}, {SNK}, {bxn}, w, roots0, U, B40, B64, {IO}, {{==}}, gq)"
    x = (f"fg => gq => G8K1.KFILLX(w, roots0, C, L, T0, w0, Bz, U, {eu4}, {', '.join(a[5:10])}, {sc}, {bxt}, hgz, fds, inp, gout, out, th, tr, mu, log, "
         f"{', '.join(a[19:30])}, {a[30]}, {a[31]}, {a[32]}, {', '.join(a[33:39])}, {hmv}, {hW}, {hs}, {a[40]}, {a[41]}, hbx, hob, {gej})")
    return t[:i] + x + t[e + 1:]

def leaf_tuples(t):
    out, i = [], 0
    while True:
        j = t.find("(CE15.LEAF(", i)
        if j < 0:
            out.append(t[i:]); return "".join(out)
        e = close_of(t, j)
        tup = t[j:e + 1]
        a = split_top(tup[1:-1])
        g = split_top(a[1][1:-1])[0]
        out.append(t[i:j]); out.append(pog(g, tup))
        i = e + 1
def lerr_leaves(t):
    def f(a):
        call = f"KEB8.LERR({', '.join(a)})"
        g = f"Tar.sc_err({a[0]}, {a[1]}, {a[2]}, {a[3]}, {a[4]}, CE4.snk({D0}, {a[5]}, {a[6]}), {a[7]})"
        return pog(g, call)
    return rewrite_calls(t, "KEB8.LERR", f)
def req_leaves(t, pre="((fds, ({==}, (o, kx))), (", hd=None):
    out, i = [], 0
    while True:
        j = t.find(pre, i)
        if j < 0:
            out.append(t[i:]); return "".join(out)
        e = close_of(t, j)
        tup = t[j:e + 1]
        a = split_top(tup[1:-1])
        g = split_top(a[1][1:-1])[0]
        assert g.endswith(", bx}}"), g
        gn = g[:-len(", bx}}")] + ", CG3.nb(bx)}}"
        out.append(t[i:j]); out.append(pog(g, tup, gn, hd))
        i = e + 1

HEAD = """# tar_entries, create half, gzip (bridge-gzo 32), step 8k{n}: {what}
# (Generated by gen_cg8k.py {n} from the keb text; see gen_cg8k.py's header.)
import Base
"""
IMPS = """import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
"""
def file_imports(t):
    return re.findall(r"(?m)^import (\S+ as \S+)$", t)
def build(n, what, srcs, extra_imps, tail=""):
    imps = []
    for s in srcs:
        for i in file_imports(open(s).read()):
            if i not in imps:
                imps.append(i)
    for i in extra_imps:
        if i not in imps:
            imps.append(i)
    base = set(re.findall(r"(?m)^import (\S+ as \S+)$", IMPS))
    out = HEAD.format(n=n, what=what) + IMPS + "".join(f"import {i}\n" for i in imps if i not in base and i != "Base")
    return out

def twins_of(which, extras_of):
    keb2 = twin_file(open("keb2.bend").read(), "KEB2", extras_of, [], [die_leaves, kfill_leaf])
    keb4 = twin_file(open("keb4.bend").read(), "KEB4", extras_of, [("KEB2.KEMITP", "KEMITPX", "KEMITP")], [])
    if which == "4":
        return keb2[0] + "\n" + keb4[0]
    r4 = [(f"KEB4.{n}", f"G8K4.{n}X", n) for n in keb4[1]]
    keb6 = twin_file(open("keb6.bend").read(), "KEB6", extras_of, r4, [])
    keb7 = twin_file(open("keb7.bend").read(), "KEB7", extras_of, [("KEB6.KXFP", "KXFPX", "KXFP")], [req_leaves])
    if which == "5":
        return keb6[0] + "\n" + keb7[0]
    r7 = [("KEB7.LPI", "G8K5.LPIX", "LPI")]
    keb9 = twin_file(open("keb9.bend").read(), "KEB9", extras_of, r7, [])
    if which == "7a":
        return keb9[0]
    r9 = [(f"KEB9.{n}", f"G8K7A.{n}X", n) for n in keb9[1]]
    keb10 = twin_file(open("keb10.bend").read(), "KEB10", extras_of, r7 + r9, [])
    if which == "7b":
        return keb10[0]
    r10 = [(f"KEB10.{n}", f"G8K7B.{n}X", n) for n in keb10[1]]
    keb12 = twin_file(open("keb12.bend").read(), "KEB12", extras_of, r10, [leaf_tuples, lerr_leaves])
    if which == "7c":
        return keb12[0]

if __name__ == "__main__" and sys.argv[1] in ("4", "5", "7a", "7b", "7c"):
    which = sys.argv[1]
    extras_of = {}
    body = twins_of(which, extras_of)
    if which == "4":
        hdr = build(4, "keb2's KCKP / KEMITP and keb4's K*P twins (the member's checks and fill, per kind)", ["keb2.bend", "keb4.bend"],
                    ["./cg3f.bend as CG3F", "./cg3g2.bend as CG3G2", "./cg8k1.bend as G8K1", "./cg8k3.bend as G8K3", "./keb2.bend as KEB2", "./keb4.bend as KEB4"])
    elif which == "5":
        hdr = build(5, "keb6's KXKP / KXFP and keb7's KEM2P / KEMB / LPI twins (the emission from a found Pm)", ["keb6.bend", "keb7.bend"],
                    ["./cg3f.bend as CG3F", "./cg3g2.bend as CG3G2", "./cg5.bend as CG5", "./cg8k3.bend as G8K3", "./cg8k4.bend as G8K4", "./keb6.bend as KEB6", "./keb7.bend as KEB7"])
    elif which == "7a":
        hdr = build("7a", "keb9's PLTEP / PLKEP / PLEP twins (pm_link of a non-directory)", ["keb9.bend"],
                    ["./cg3f.bend as CG3F", "./cg3g2.bend as CG3G2", "./cg8k3.bend as G8K3", "./cg8k5.bend as G8K5"])
    elif which == "7b":
        hdr = build("7b", "keb10's twins (the device / link / fstat / readdir hits)", ["keb10.bend"],
                    ["./cg3f.bend as CG3F", "./cg3g2.bend as CG3G2", "./cg8k3.bend as G8K3", "./cg8k5.bend as G8K5", "./cg8k7a.bend as G8K7A"])
    elif which == "7c":
        hdr = build("7c", "keb12's twins (the stat / fstat / link / readdir answers)", ["keb12.bend"],
                    ["./cg3f.bend as CG3F", "./cg3g2.bend as CG3G2", "./cg8k3.bend as G8K3", "./cg8k7b.bend as G8K7B"])
    sys.stdout.write(hdr + "\n" + body)

# ---- step 8k6: KBX (keb7 KB's twin: the image's G from C19.STEP at the scan point), SPLB, KEBX
def kelb_params():
    t = open("keb12.bend").read()
    i = t.index("\ndef KELB(") + 1
    ch = t[i:]
    o, c, k, rc = sig(ch)
    return ch[o + 1:c].strip()
def kelb_names():
    return ", ".join(pnames(kelb_params()))
MWV = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}"
IOP = ("+fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, "
       "+gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +Bz: Tar.Bx")
HWT = "+hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}"
def unit_cases(t, start, stop):
    i = t.index(start); j = t.index(stop, i)
    return t[i:j]

def valdef(name, ty, callee):
    KN = kelb_names()
    lam = " => ".join(KN.split(", ") + ["T0", "w0", "Bz"])
    return f"""
# {callee} as a value of its closed type (for gzo 33)
def {name}() -> G8K2.{ty}():
  {lam} =>
    {callee}({KN}, T0, w0, Bz)
"""
def gen6():
    t = open("keb7.bend").read()
    kb = t[t.index("\ndef KB(") + 1:t.index("\n# KEB: ")]
    ucase = unit_cases(kb, "        case Tar.AGo{}:", "    case Tar.KGroup")
    ktail = kb[kb.index("    case Tar.KGo{}:"):].rstrip() + "\n"
    KP = kelb_params()
    KN = kelb_names()
    ST = lambda k, a: f"Tar.SScan{{{k}, Tar.Sc{{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}}, fuel, {SNK}, CG3.nb(bx)}}"
    step = lambda k, a: (f"C19.STEP({ST(k, a)}, {a}, {MWV}, w, roots0, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, jc)")
    SC = "Tar.Sc{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9}"
    gx = lambda k, a: (f"G8K0.GX(w, roots0, C, {D0}, L, Tar.sk_step({k}, {a}, {SC}, fuel, {SNK}, bx), Tar.sk_step({k}, {a}, {SC}, fuel, {SNK}, CG3.nb(bx)), "
                       f"fds, inp, out, th, tr, mu, log, gout, T0, w0, Bz, U)")
    EXS = "gout, T0, w0, Bz, U, B40, B64, eU, hgz, hbx, hob"
    out = []
    out.append(f"""# KEB's body per (k, a) (keb7 KB's twin): the image's G at the move from C19.STEP on jc
def KBX(k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, +acc: List<&2, U32>, +pp: U32, +bx: Tar.Bx, {KP},
    {IOP},
    fsi: CG8B.FSI(CG3.cs(Tar.SScan{{k, sc, fuel, {SNK}, bx}}), {D0}, T0, w0, L, Bz, U),
    j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds),
    jc: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{{k, sc, fuel, {SNK}, bx}}), a, {MWV}),
    o: CE9.OSCN(w, roots0, C, {D0}, L, sc, {SNK}, CG3.nb(bx), out), kx: CE9.KXS(w, roots0, fds, Tar.sc_tot(sc), k),
    +hgz: {{Tar.cfg_gz(Tar.bx_cfg(bx)) == True{{}} : Bool}}, {HWT})
    -> G8K2.KERBX(w, roots0, C, L, k, a, sc, fuel, {SNK}, bx, fds, inp, out, th, tr, mu, log, gout, T0, w0, Bz, U):
  match k:
    case Tar.KUser{{+pm}}:
      match a:
        case Tar.AStr{{+err, +s}}:
          match sc:
            case {SC.replace("s0", "+s0").replace(" s", " +s")}:
              match fsi:
                case (hob, fs1):
                  match fs1:
                    case (hbx, +hsk):
                      match j:
                        case (em, ea):
                          gq = {step("Tar.KUser{pm}", "Tar.AStr{err, s}")}
                          CE15.NMEM(w, roots0, U, B40, B64, {SC}, CG3.nb(bx), fds, pm, em, {gx("Tar.KUser{pm}", "Tar.AStr{err, s}")}, nu => ng => fg =>
                            G8K5.LPIX(Tar.nm_find(Tar.sc_users(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_uid(pm)), Tar.nm_find(Tar.sc_groups(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_gid(pm)),
                              w, roots0, C, L, hd0, h2, hBL, hg, hout, hchk, hverb, N, eN, pm, Tar.sc_add_user({SC}, Tar.pm_uid(pm), s), fuel, acc, pp, bx, fds, inp, out, th, tr, mu, log, o, kx,
                              C7.NMF(Tar.sc_users(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_uid(pm), Fs.users(w), (CE15.AS(err, s, 0, M.acct_name(Fs.users(w), Tar.pm_uid(pm)), ea), nu)),
                              C7.NMF(Tar.sc_groups(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_gid(pm), Fs.groups(w), ng), hW, {EXS})(fg)(gq))
""")
    out.append(ucase)
    out.append(f"""    case Tar.KGroup{{+pm, +un}}:
      match a:
        case Tar.AStr{{+err, +s}}:
          match sc:
            case {SC.replace("s0", "+s0").replace(" s", " +s")}:
              match fsi:
                case (hob, fs1):
                  match fs1:
                    case (hbx, +hsk):
                      match j:
                        case (em, j2):
                          match j2:
                            case (eun, ea):
                              gq = {step("Tar.KGroup{pm, un}", "Tar.AStr{err, s}")}
                              fg => G8K5.KEMBX(w, roots0, C, L, hd0, h2, hBL, hg, hout, hchk, hverb, N, eN, fuel, {SNK}, fds, inp, out, th, tr, mu, log, pm, un, s, Tar.sc_add_group({SC}, Tar.pm_gid(pm), s), bx,
                                eun, CE15.AS(err, s, 0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm)), ea), o, kx, hW, {EXS})(fg)(gq)
""")
    out.append(ucase)
    out.append(ktail)
    out.append(f"""
# the image's O split: its sink is CE4.snk (keb12 SPL's way)
def SPLB({KP}, {IOP},
    k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx,
    j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds),
    jc: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{{k, sc, fuel, ob, bx}}), a, {MWV}),
    o: CE9.OSCN(w, roots0, C, {D0}, L, sc, ob, CG3.nb(bx), out), kx: CE9.KXS(w, roots0, fds, Tar.sc_tot(sc), k),
    +hgz: {{Tar.cfg_gz(Tar.bx_cfg(bx)) == True{{}} : Bool}}, fsi: CG8B.FSI(CG3.cs(Tar.SScan{{k, sc, fuel, ob, bx}}), {D0}, T0, w0, L, Bz, U), {HWT})
    -> G8K2.KERBX(w, roots0, C, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, mu, log, gout, T0, w0, Bz, U):
  match o:
    case (+ms0, o1):
      match o1:
        case (+xs0, o2):
          match o2:
            case (+acc, o3):
              match o3:
                case (+pp, o4):
                  match o4:
                    case (tie, o5):
                      match o5:
                        case (bxk, o6):
                          match o6:
                            case (+eob, o7):
                              match o7:
                                case (+hP, o8):
                                  match o8:
                                    case (+hl0, o9):
                                      match o9:
                                        case (+hba, +hoa):
                                          %Equal.sym(Words.Sink, ob, {SNK}, eob) : G8K2.KERBX(w, roots0, C, L, k, a, sc, fuel, _, bx, fds, inp, out, th, tr, mu, log, gout, T0, w0, Bz, U)
                                          KBX(k, a, sc, fuel, acc, pp, bx, {KN}, fds, inp, out, th, tr, mu, log, gout, T0, w0, Bz,
                                            CG5.TRG(Words.Sink, ob, {SNK}, eob, z => CG8B.FSI(CG3.cs(Tar.SScan{{k, sc, fuel, z, bx}}), {D0}, T0, w0, L, Bz, U), fsi), j,
                                            CG5.TRG(Words.Sink, ob, {SNK}, eob, z => C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{{k, sc, fuel, z, bx}}), a, {MWV}), jc),
                                            (ms0, (xs0, (acc, (pp, (tie, (bxk, ({{==}}, (hP, (hl0, (hba, hoa)))))))))), kx, hgz, hW)

# KEBX: tar cz's KUser / KGroup scan step, gzip on (KEB's twin; its type is G8K2.KEBXS())
def KEBX({KP}, +T0: Arr.D.BT, +w0: Nat, +Bz: Tar.Bx) -> G8K2.KEBXT(w, roots0, C, L, U, B40, B64, T0, w0, Bz):
  +hW = KE5.LH(U32.to_nat(L), 266241n, {D0}, h2, hBL, {{==}})
  k => a => sc => fuel => ob => bx => fds => inp => out => th => tr => mu => log => gout => hak => j => jc => o => kx => hgz => fsi =>
    SPLB({KN}, fds, inp, out, th, tr, mu, log, gout, T0, w0, Bz, k, a, sc, fuel, ob, bx, j, jc, o, kx, hgz, fsi, hW)
""")
    return "".join(out)
if __name__ == "__main__" and sys.argv[1] == "6":
    hdr = build(6, "keb7 KB's twin and KEBX (tar cz's KUser / KGroup step, gzip on)", [],
                ["./ce4.bend as CE4", "./ce9.bend as CE9", "./ce15.bend as CE15", "./cr7.bend as C7", "./cr8.bend as C8", "./cg3.bend as CG3", "./cr19.bend as C19", "./cg5.bend as CG5", "./cg8b.bend as CG8B", "./cg8k0.bend as G8K0", "./cg8k2.bend as G8K2", "./cg8k5.bend as G8K5", "./ke5.bend as KE5"])
    sys.stdout.write(hdr + "\n" + gen6() + valdef("KEBXV", "KEBXS", "KEBX"))

# ---- step 8k7: KELMX (keb12 KELMP's twin), SPLL, KELBX: the image's G from C19.STEP, the answer's
# list (AStat's ws, ANames' names) copied first (DUPW / DUPN), the copies tied by equalities
LDUP = """
# a list's two copies
def LDPW(ws: List<U32>) -> Type:
  Sigma<&1, &1, List<U32>, x => Sigma<&1, &1, List<U32>, y => Pair({x == ws : List<U32>}, {y == ws : List<U32>})>>

def DUPWC(+h: U32, -t: List<U32>, r: LDPW(t)) -> LDPW(Con{h, t}):
  match r:
    case (x, r1):
      match r1:
        case (y, r2):
          match r2:
            case (+e1, +e2):
              (Con{h, x}, (Con{h, y}, (Equal.cong(List<U32>, List<U32>, z => Con{h, z}, x, t, e1), Equal.cong(List<U32>, List<U32>, z => Con{h, z}, y, t, e2))))

def DUPW(ws: List<U32>) -> LDPW(ws):
  match ws:
    case Nil{}:
      (Nil{}, (Nil{}, ({==}, {==})))
    case Con{+h, t}:
      DUPWC(h, t, DUPW(t))

def LDPN(ns: List<String>) -> Type:
  Sigma<&1, &1, List<String>, x => Sigma<&1, &1, List<String>, y => Pair({x == ns : List<String>}, {y == ns : List<String>})>>

def DUPNC(+h: String, -t: List<String>, r: LDPN(t)) -> LDPN(Con{h, t}):
  match r:
    case (x, r1):
      match r1:
        case (y, r2):
          match r2:
            case (+e1, +e2):
              (Con{h, x}, (Con{h, y}, (Equal.cong(List<String>, List<String>, z => Con{h, z}, x, t, e1), Equal.cong(List<String>, List<String>, z => Con{h, z}, y, t, e2))))

def DUPN(ns: List<String>) -> LDPN(ns):
  match ns:
    case Nil{}:
      (Nil{}, (Nil{}, ({==}, {==})))
    case Con{+h, t}:
      DUPNC(h, t, DUPN(t))

# an answer's two copies
def ADP(-a0: Tar.Ans) -> Type:
  Sigma<&1, &1, Tar.Ans, x => Sigma<&1, &1, Tar.Ans, y => Pair({x == a0 : Tar.Ans}, {y == a0 : Tar.Ans})>>

def ADWC(+k2: U32, +v: U32, -ws: List<U32>, r: LDPW(ws)) -> ADP(Tar.AStat{k2, v, ws}):
  match r:
    case (x, r1):
      match r1:
        case (y, r2):
          match r2:
            case (+e1, +e2):
              (Tar.AStat{k2, v, x}, (Tar.AStat{k2, v, y}, (Equal.cong(List<U32>, Tar.Ans, z => Tar.AStat{k2, v, z}, x, ws, e1), Equal.cong(List<U32>, Tar.Ans, z => Tar.AStat{k2, v, z}, y, ws, e2))))

def ADW(+k2: U32, +v: U32, ws: List<U32>) -> ADP(Tar.AStat{k2, v, ws}):
  ADWC(k2, v, ws, DUPW(ws))

def ADNC(+e: U32, -ns: List<String>, r: LDPN(ns)) -> ADP(Tar.ANames{e, ns}):
  match r:
    case (x, r1):
      match r1:
        case (y, r2):
          match r2:
            case (+e1, +e2):
              (Tar.ANames{e, x}, (Tar.ANames{e, y}, (Equal.cong(List<String>, Tar.Ans, z => Tar.ANames{e, z}, x, ns, e1), Equal.cong(List<String>, Tar.Ans, z => Tar.ANames{e, z}, y, ns, e2))))

def ADN(+e: U32, ns: List<String>) -> ADP(Tar.ANames{e, ns}):
  ADNC(e, ns, DUPN(ns))
"""
def gen7():
    EXO = {}
    twins_of("7c", EXO)
    KP = kelb_params()
    KN = kelb_names()
    t = open("/tmp/zz_kelmp.txt").read() if False else open("keb12.bend").read()
    km = t[t.index("\ndef KELMP(") + 1:t.index("\n# ce15's KEL as a def")]
    SCD = "Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}"
    IOS = "+fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +Bz: Tar.Bx"
    MW = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}"
    SCP = ("+roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, "
           "+warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64")
    SCN = "roots, frames, open, links, users, groups, warned, odev, oino, tot"
    EXS = "gout, T0, w0, Bz, U, B40, B64, eU, hgz, hbx, hob"
    out = [LDUP]
    leaves = {}
    for name, kpat in (("OKSTATP", "Tar.KStat{d, name, path}"), ("OKFSTATP", "Tar.KFstat{fd, path}"), ("OKREADDP", "Tar.KReadD{st, fd, path}"), ("OKLINKP", "Tar.KLink{st, path}")):
        i = find_calls(km, name)
        assert len(i) == 1
        e = close_of(km, i[0] + len(name))
        call = km[i[0]:e + 1]
        f, a = call_parts(call)
        ai = [x.startswith("Tar.A") for x in a].index(True)
        aj = a.index("j")
        kparams = {"OKSTATP": "+d: U32, +name: String, +path: String", "OKFSTATP": "+fd: U32, +path: String",
                   "OKREADDP": "+st: Tar.Stt, +fd: U32, +path: String", "OKLINKP": "+st: Tar.Stt, +path: String"}[name]
        hn = name[:-1] + "H"
        a2 = list(a); a2[ai] = "a2"
        a2[aj] = f"CG5.TRG(Tar.Ans, a0, a2, Equal.sym(Tar.Ans, a2, a0, e2), z => C8.JK(w, roots0, U, B40, B64, {kpat}, z, {SCD}, CG3.nb(bx), fds), j)"
        stp = f"Tar.SScan{{{kpat}, {SCD}, fuel, {SNK}, CG3.nb(bx)}}"
        gxt = lambda z: (f"G8K0.GX(w, roots0, C, {D0}, L, Tar.sk_step({kpat}, {z}, {SCD}, fuel, {SNK}, bx), Tar.sk_step({kpat}, {z}, {SCD}, fuel, {SNK}, CG3.nb(bx)), "
                         f"fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz, U)")
        out.append(f"""
# {name}'s twin at the copies: the image's G from C19.STEP on jc
def {hn}({KP}, {IOS}, {SCP}, +bx: Tar.Bx, +fuel: Nat, +acc: List<&2, U32>, +pp: U32, {kparams},
    -a0: Tar.Ans, dp: ADP(a0),
    j: C8.JK(w, roots0, U, B40, B64, {kpat}, a0, {SCD}, CG3.nb(bx), fds),
    jc: C8.J(w, roots0, U, B40, B64, {stp}, a0, {MW}),
    o: CE9.OSCN(w, roots0, C, {D0}, L, {SCD}, {SNK}, CG3.nb(bx), out),
    +hgz: {{Tar.cfg_gz(Tar.bx_cfg(bx)) == True{{}} : Bool}}, hbx: CG3F.BXR(CG3.nb(bx), Bz, L), hob: CG3G2.FW({D0}, T0, w0, L, {SNK}), {HWT})
    -> {gxt("a0")}:
  match dp:
    case (a1, dp1):
      match dp1:
        case (a2, dp2):
          match dp2:
            case (+e1, +e2):
              %e2 : {gxt("_")}
              gq = C19.STEP({stp}, a1, {MW}, w, roots0, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd,
                CG5.TRG(Tar.Ans, a0, a1, Equal.sym(Tar.Ans, a1, a0, e1), z => C8.J(w, roots0, U, B40, B64, {stp}, z, {MW}), jc))
              fg => G8K7C.{name}X({', '.join(a2)}, {', '.join(EXO[name])})(fg)(
                CG5.TRG(Tar.Ans, a1, a2, Equal.trans(Tar.Ans, a1, a0, a2, e1, Equal.sym(Tar.Ans, a2, a0, e2)), z => C8.G(w, roots0, U, B40, B64, Tar.step({stp}, z), {MW}), gq))
""")
        dup = {"OKSTATP": "ADW(k2, v, ws)", "OKFSTATP": "ADW(k2, v, ws)", "OKREADDP": "ADN(e, ns)", "OKLINKP": "(Tar.AStr{e, s}, (Tar.AStr{e, s}, ({==}, {==})))"}[name]
        kargs = ", ".join(re.findall(r"[+-]?(\w+):", kparams))
        leaves[name] = (call, a[ai], f"{hn}({KN}, fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz, {SCN}, bx, fuel, acc, pp, {kargs}, {a[ai]}, {dup}, j, jc, o, hgz, hbx, hob, hW)")
    # KELMX: KELMP's text, its goal and leaves replaced
    o_, c_, k_, rc_ = sig(km)
    body = km[rc_ + 2:]
    body = body.replace("case Tar.AStr{+e, s}:", "case Tar.AStr{+e, +s}:")
    for name, (call, aexp, new) in leaves.items():
        i = body.index(call)
        ls = body.rfind("\n", 0, i) + 1
        ind = body[ls:i]
        rep = (f"match fsi:\n{ind}  case (hob, fs1):\n{ind}    match fs1:\n{ind}      case (hbx, +hsk):\n{ind}        {new}")
        body = body[:i] + rep + body[i + len(call):]
    out.append(f"""
# KELMP's twin: the dispatch per (k, a)
def KELMX({KP}, k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, +acc: List<&2, U32>, +pp: U32, +bx: Tar.Bx, {IOS},
    fsi: CG8B.FSI(CG3.cs(Tar.SScan{{k, sc, fuel, {SNK}, bx}}), {D0}, T0, w0, L, Bz, U),
    j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds),
    jc: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{{k, sc, fuel, {SNK}, bx}}), a, {MW}),
    o: CE9.OSCN(w, roots0, C, {D0}, L, sc, {SNK}, CG3.nb(bx), out),
    +hgz: {{Tar.cfg_gz(Tar.bx_cfg(bx)) == True{{}} : Bool}}, {HWT})
    -> G8K2.KELRBX(w, roots0, C, L, k, a, sc, fuel, {SNK}, bx, fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz, U):
""" + body.rstrip() + "\n")
    out.append(f"""
# the image's O split: its sink is CE4.snk (keb12 SPL's way)
def SPLL({KP}, {IOS},
    k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx,
    j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds),
    jc: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{{k, sc, fuel, ob, bx}}), a, {MW}),
    o: CE9.OSCN(w, roots0, C, {D0}, L, sc, ob, CG3.nb(bx), out),
    +hgz: {{Tar.cfg_gz(Tar.bx_cfg(bx)) == True{{}} : Bool}}, fsi: CG8B.FSI(CG3.cs(Tar.SScan{{k, sc, fuel, ob, bx}}), {D0}, T0, w0, L, Bz, U), {HWT})
    -> G8K2.KELRBX(w, roots0, C, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz, U):
  match o:
    case (+ms0, o1):
      match o1:
        case (+xs0, o2):
          match o2:
            case (+acc, o3):
              match o3:
                case (+pp, o4):
                  match o4:
                    case (tie, o5):
                      match o5:
                        case (bxk, o6):
                          match o6:
                            case (+eob, o7):
                              match o7:
                                case (+hP, o8):
                                  match o8:
                                    case (+hl0, o9):
                                      match o9:
                                        case (+hba, +hoa):
                                          %Equal.sym(Words.Sink, ob, {SNK}, eob) : G8K2.KELRBX(w, roots0, C, L, k, a, sc, fuel, _, bx, fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz, U)
                                          KELMX({KN}, k, a, sc, fuel, acc, pp, bx, fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz,
                                            CG5.TRG(Words.Sink, ob, {SNK}, eob, z => CG8B.FSI(CG3.cs(Tar.SScan{{k, sc, fuel, z, bx}}), {D0}, T0, w0, L, Bz, U), fsi), j,
                                            CG5.TRG(Words.Sink, ob, {SNK}, eob, z => C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{{k, sc, fuel, z, bx}}), a, {MW}), jc),
                                            (ms0, (xs0, (acc, (pp, (tie, (bxk, ({{==}}, (hP, (hl0, (hba, hoa)))))))))), hgz, hW)

# KELBX: tar cz's KStat / KFstat / KReadD / KLink scan step, gzip on (KELB's twin; its type is G8K2.KELBXS())
def KELBX({KP}, +T0: Arr.D.BT, +w0: Nat, +Bz: Tar.Bx) -> G8K2.KELBXT(w, roots0, C, L, U, B40, B64, T0, w0, Bz):
  +hW = KE5.LH(U32.to_nat(L), 266241n, {D0}, h2, hBL, {{==}})
  k => a => sc => fuel => ob => bx => fds => inp => out => th => tr => ms => log => gout => hak => j => jc => o => hgz => fsi =>
    SPLL({KN}, fds, inp, out, th, tr, ms, log, gout, T0, w0, Bz, k, a, sc, fuel, ob, bx, j, jc, o, hgz, fsi, hW)
""")
    return "".join(out)
if __name__ == "__main__" and sys.argv[1] == "7":
    hdr = build(7, "keb12 KELMP's twin and KELBX (tar cz's stat / fstat / readdir / link step, gzip on)", [],
                ["./ce4.bend as CE4", "./ce9.bend as CE9", "./cr8.bend as C8", "./cg3.bend as CG3", "./cg3f.bend as CG3F", "./cg3g2.bend as CG3G2", "./cr19.bend as C19",
                 "./cg5.bend as CG5", "./cg8b.bend as CG8B", "./cg8k0.bend as G8K0", "./cg8k2.bend as G8K2", "./cg8k7c.bend as G8K7C", "./ke5.bend as KE5"])
    sys.stdout.write(hdr + "\n" + gen7() + valdef("KELBXV", "KELBXS", "KELBX"))
