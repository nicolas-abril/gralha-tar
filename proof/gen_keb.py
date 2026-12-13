# gen_keb.py: twins of the generated ke files for bridge-emit 6's KEB/KELB (tar cz lockstep).
#   python3 gen_keb.py 4 > keb4.bend    (from gen_ke4.py)
#   python3 gen_keb.py 6 > keb6.bend    (from gen_ke6.py)
# A twin takes the gzip run's Bx `bx` (the plain image at CG3.nb(bx)): O's hypotheses ec/eL/ksc
# move to CG3.nb(bx); every goal CE9.OM(.., m_turn(X, Mw{..})) becomes KEB0.PO(.., X, X at nb, ..)
# (O at the image and CG3S.RB of the two moves); the head bound hW (L + 266241 < 2^32) is threaded.
import re, subprocess, sys
MW = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}"
AM = "fds, inp, out, th, tr, mu, log"
HW = "+hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}"
OMR = re.compile(r"CE9\.OM\(w, roots0, C, D, L, Tar\.m_turn\((.*?), " + re.escape(MW) + r"\)\)")
def po(m):
    X = m.group(1)
    assert X.endswith(", bx)"), X[-60:]
    Xn = X[:-len(", bx)")] + ", CG3.nb(bx))"
    return f"KEB0.PO(w, roots0, C, D, L, {X}, {Xn}, {AM})"
def twin(t, names, mod_old, mod_new):
    t = t.replace("+ec: {Tar.bx_cfg(bx) == C : Tar.Cfg}", "+ec: {Tar.bx_cfg(CG3.nb(bx)) == C : Tar.Cfg}")
    t = t.replace("+eL: {Tar.bx_limit(bx) == L : U32}", "+eL: {Tar.bx_limit(CG3.nb(bx)) == L : U32}")
    t = re.sub(r"([}\)]), bx, fds, inp, out, th, tr, mu, log\)", r"\1, CG3.nb(bx), fds, inp, out, th, tr, mu, log)", t)
    t = OMR.sub(po, t)
    for n in names:
        t = re.sub(r"(?<![.\w])" + n + r"\(", n + "P(", t)
    return t
def imports(t, extra):
    i = t.index("\nimport Base\n") + len("\nimport Base\n")
    return t[:i] + "".join(f"import {e}\n" for e in extra) + t[i:]

# ---- twins of the generated ke9 / ke10 / ke12 (bridge-emit 7): KELB ----
#   python3 gen_keb.py 9 > keb9.bend   (from gen_ke9.py)
#   python3 gen_keb.py 10 > keb10.bend (from gen_ke10.py)
#   python3 gen_keb.py 12 > keb12.bend (from gen_ke12.py; + KELB)
# A def whose goal is CE9.OM (or CE15.KELR) is twinned (name + "P"): its hypotheses
# move to CG3.nb(bx), the goal becomes KEB0.PO (KEB0.KELRB), the sink `ob` becomes
# the packed CE4.snk(D0, acc, pp) of Data acc, pp (so a move can be written twice:
# the image's O and the RB witness), fuel is Data, hW is threaded. Leaves: CE15.LEAF
# -> (LEAF at the image, RN by computation); CE15.L.sc_err -> KEB8.LERR; CE15.PGOK
# (+ ke7 KEM) -> KEB7.LPI (pm_go is pm_ids of the caches). Other defs: the originals.
D0 = "U32.to_nat(Tar.cfg_depth(C))"
SNK = f"CE4.snk({D0}, acc, pp)"
HW2 = "+hW: {Nat.is_lt(Nat.add(U32.to_nat(L), 266241n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}"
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
def nbx(x):
    f, a = call_parts(x)
    assert a[-1] == "bx", x[-80:]
    return f + "(" + ", ".join(a[:-1] + ["CG3.nb(bx)"]) + ")"
def po7(a):
    w, r0, c, d, l, mt = a
    f, ma = call_parts(mt)
    assert f == "Tar.m_turn" and len(ma) == 2, mt[:80]
    x, mw = ma
    assert mw.startswith("Tar.Mw{") and mw.endswith("}"), mw
    ws = split_top(mw[len("Tar.Mw{"):-1])
    assert ws[0] == "Tar.OqM{}" and ws[1].startswith("M.Ps{w, ") and len(ws) == 8, mw
    F = ws[1][len("M.Ps{w, "):-1]
    return f"KEB0.PO({w}, {r0}, {c}, {d}, {l}, {x}, {nbx(x)}, {F}, {', '.join(ws[2:])})"
def leaf(a):
    x = a[0]
    return (f"(CE15.LEAF({nbx(x)}, {', '.join(a[1:])}), ({x}, ({{==}}, (False{{}}, ({{==}}, ({{==}}, {{==}}))))))")
def lerr(a):
    # path, what, err, sc, fuel, ob, bx, w, roots0, C, D, L, hd, h2, hBL, hg, hout, 7 io, o
    assert len(a) == 25 and a[5] == "ob" and a[6] == "bx" and a[10] == D0, a
    return f"KEB8.LERR({', '.join(a[:5])}, acc, pp, bx, {', '.join(a[7:10])}, {', '.join(a[11:])})"
def lpi(a):
    # pm, sc, fuel, ob, bx, w, roots0, C, D, L, hd, h2, hBL, hg, hout, 7 io, o, kx, nu, ng, ke
    assert len(a) == 27 and a[3] == "ob" and a[4] == "bx", a
    pm, sc = a[0], a[1]
    ke = a[26]
    assert ke.startswith("e => KE7.KEM("), ke[:40]
    _, ka = call_parts(ke[len("e => "):])
    hy = ka[4:13]
    io = a[15:22]
    return (f"KEB7.LPI(Tar.nm_find(Tar.sc_users({sc}), Tar.pm_uid({pm})), Tar.nm_find(Tar.sc_groups({sc}), Tar.pm_gid({pm})), "
            f"w, roots0, C, L, {', '.join(hy)}, {pm}, {sc}, fuel, ob, bx, {', '.join(io)}, {a[22]}, {a[23]}, "
            f"C7.NMF(Tar.sc_users({sc}), Tar.pm_uid({pm}), Fs.users(w), {a[24]}), C7.NMF(Tar.sc_groups({sc}), Tar.pm_gid({pm}), Fs.groups(w), {a[25]}), hW)")
def twin_call(newname):
    def f(a):
        a2 = []
        for x in a:
            a2 += ["acc", "pp"] if x == "ob" else [x]
        assert "ob" in a, a
        return f"{newname}({', '.join(a2 + ['hW'])})"
    return f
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
    assert ch[c + 1:c + 9].lstrip().startswith("->"), ch[c:c + 40]
    k = ch.index("->", c) + 3
    rc = close_of(ch, k if ch[k] == "{" else ch.index("(", k))
    assert ch[rc + 1] == ":", ch[rc:rc + 10]
    return o, c, k, rc
def is_twin(ch):
    o, c, k, rc = sig(ch)
    r = ch[k:rc + 1]
    return r.startswith("CE9.OM(") or r.startswith("CE15.KELR(")
def twin_names(t):
    _, cs = chunks(t)
    return [def_name(ch) for ch in cs if is_twin(ch)], [def_name(ch) for ch in cs if not is_twin(ch)]
def twin_def(ch, local, others, xmod, orig):
    o, c, k, rc = sig(ch)
    name = def_name(ch)
    P = ch[o + 1:c]
    P = re.sub(r"[-+]?\bfuel: Nat", "+fuel: Nat", P)
    P = re.sub(r"\bob: Words\.Sink", "+acc: List<&2, U32>, +pp: U32", P)
    P = re.sub(r"\bbx\b(?!:)", "CG3.nb(bx)", P)
    P = P + ",\n    " + HW2
    R = ch[k:rc + 1]
    if R.startswith("CE9.OM("):
        R = rewrite_calls(R, "CE9.OM", po7)
    else:
        R = "KEB0.KELRB(" + R[len("CE15.KELR("):]
    B = ch[rc + 1:]
    B = rewrite_calls(B, "CE9.OM", po7)
    B = rewrite_calls(B, "CE15.LEAF", leaf)
    B = rewrite_calls(B, "CE15.L.sc_err", lerr)
    B = rewrite_calls(B, "CE15.PGOK", lpi)
    for n in local:
        B = rewrite_calls(B, n, twin_call(n + "P"))
    for old, new in xmod:
        B = rewrite_calls(B, old, twin_call(new))
    for n in others:
        B = re.sub(r"(?<![\w.])" + re.escape(n) + r"\(", orig + "." + n + "(", B)
    out = f"def {name}P(" + P + ") " + ch[c + 1:k].strip() + " " + R + B
    out = re.sub(r"\bob\b", SNK, out)
    return out
def twin_file(t, orig, extra, xmod, drop=()):
    local, others = twin_names(t)
    head, cs = chunks(t)
    body = []
    for ch in cs:
        n = def_name(ch)
        if n in drop:
            continue
        if n in local:
            body.append(twin_def(ch, [x for x in local if x not in drop], others, xmod, orig))
    have = set(re.findall(r"(?m)^import (\S+) as", head))
    head = imports(head, [e for e in extra if e.split(" as ")[0] not in have])
    return head + "\n".join(body)
def gen(n):
    return subprocess.run(["python3", f"gen_ke{n}.py"], capture_output=True, text=True, check=True).stdout

def kelb(t):
    # SPL: O's sink made the packed CE4.snk(D0, acc, pp) (acc, pp Data), then KELMP; KELB: KEL12's params exactly
    _, cs = chunks(t)
    ch = [c for c in cs if def_name(c) == "KEL12"][0]
    o, c, k, rc = sig(ch)
    P = ch[o + 1:c]
    PA = ", ".join(re.findall(r"\+(\w+):", P))
    KP = "k, a, sc, fuel, acc, pp, bx, fds, inp, out, th, tr, ms, log, hak, j"
    IO = "+fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
    return f"""
# O's sink is the packed one: the move's sink made CE4.snk(D0, acc, pp) (acc, pp Data)
def SPL({P},
    k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx, {IO},
    +hak: {{C8.sk_ok(k, a) == True{{}} : Bool}}, j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds), o: CE9.OSCN(w, roots0, C, {D0}, L, sc, ob, CG3.nb(bx), out),
    {HW2})
    -> KEB0.KELRB(w, roots0, C, {D0}, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, ms, log):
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
                                          %Equal.sym(Words.Sink, ob, {SNK}, eob) : KEB0.KELRB(w, roots0, C, {D0}, L, k, a, sc, fuel, _, bx, fds, inp, out, th, tr, ms, log)
                                          KELMP({PA}, {KP},
                                            (ms0, (xs0, (acc, (pp, (tie, (bxk, ({{==}}, (hP, (hl0, (hba, hoa)))))))))), hW)

# KELB: KEL12 at tar cz's lockstep (the pm_link sites: the image's O and RB)
def KELB({P}) -> KEB0.KELBT(w, roots0, C, {D0}, L, U, B40, B64):
  +hW = KE5.LH(U32.to_nat(L), 266241n, {D0}, h2, hBL, {{==}})
  k => a => sc => fuel => ob => bx => fds => inp => out => th => tr => ms => log => hak => j => o =>
    SPL({PA}, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, ms, log, hak, j, o, hW)
"""
COMMON = ["../../bend2-libs/proof-kit/array.bend as Arr", "./ce4.bend as CE4", "./cg3.bend as CG3", "./keb0.bend as KEB0"]
def x9():
    l, _ = twin_names(gen(9))
    return [("KE9." + n, "KEB9." + n + "P") for n in l]
def x10():
    l, _ = twin_names(gen(10))
    return [("KE10." + n, "KEB10." + n + "P") for n in l]
which = sys.argv[1]
if which == "4":
    t = subprocess.run(["python3", "gen_ke4.py"], capture_output=True, text=True, check=True).stdout
    t = twin(t, [], "", "")
    t = t.replace("KE2.KEMIT(", "KEB2.KEMITP(")
    for k in ["KREG", "KDIR", "KSYM", "KFIFO", "KCHR", "KBLK", "KLNK"]:
        t = t.replace(f"def {k}(", f"def {k}P(")
    t = t.replace(")\n    -> KEB0.PO", f",\n    {HW})\n    -> KEB0.PO")
    t = t.replace("    dds, ksc)\n", "    dds, ksc, hW)\n").replace("    Inl{{==}}, ksc)\n", "    Inl{{==}}, ksc, hW)\n")
    t = imports(t, ["../../bend2-libs/proof-kit/array.bend as Arr", "./cg3.bend as CG3", "./keb0.bend as KEB0", "./keb2.bend as KEB2"])
    t = t.replace("generated by gen_ke4.py", "generated by gen_keb.py 4 from gen_ke4.py; bridge-emit 6: the tar cz lockstep twin, KEB0.PO goals")
elif which == "6":
    t = subprocess.run(["python3", "gen_ke6.py"], capture_output=True, text=True, check=True).stdout
    t = twin(t, ["KXK", "KXF"], "", "")
    for k in ["KREG", "KDIR", "KSYM", "KFIFO", "KCHR", "KBLK", "KLNK"]:
        t = t.replace(f"KE4.{k}(", f"KEB4.{k}P(")
    t = t.replace("hoa, ksc)\n", "hoa, ksc, hW)\n")
    t = t.replace(" : List<&2, U32>})\n    -> (@ksc", f" : List<&2, U32>}},\n    {HW})\n    -> (@ksc")
    t = t.replace("hba, hoa)\n", "hba, hoa, hW)\n")
    t = imports(t, ["./cg3.bend as CG3", "./keb0.bend as KEB0", "./keb4.bend as KEB4"])
    t = t.replace("generated by gen_ke6.py", "generated by gen_keb.py 6 from gen_ke6.py; bridge-emit 6: the tar cz lockstep twin, KEB0.PO goals")
if which in ("4", "6"):
    t = t.replace("-fuel: Nat", "+fuel: Nat")  # the lockstep relation keeps the move
    sys.stdout.write(t)
elif which == "9":
    t = twin_file(gen(9), "KE9", COMMON + ["./ke9.bend as KE9", "./keb7.bend as KEB7"], [])
    t = t.replace("generated by gen_ke9.py", "generated by gen_keb.py 9 from gen_ke9.py; bridge-emit 7: the tar cz lockstep twin, KEB0.PO goals")
    sys.stdout.write(t)
elif which == "10":
    t = twin_file(gen(10), "KE10", COMMON + ["./ke10.bend as KE10", "./keb7.bend as KEB7", "./keb9.bend as KEB9"], x9())
    t = t.replace("generated by gen_ke10.py", "generated by gen_keb.py 10 from gen_ke10.py; bridge-emit 7: the tar cz lockstep twin, KEB0.PO goals")
    sys.stdout.write(t)
elif which == "12":
    t = twin_file(gen(12), "KE12", COMMON + ["./ke5.bend as KE5", "./keb8.bend as KEB8", "./keb10.bend as KEB10"], x10(), drop=("KEL12",))
    t = t.replace("generated by gen_ke12.py", "generated by gen_keb.py 12 from gen_ke12.py; bridge-emit 7: the tar cz lockstep twin, KEB0.PO goals")
    sys.stdout.write(t)
    sys.stdout.write(kelb(gen(12)))
