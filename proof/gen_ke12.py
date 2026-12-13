#!/usr/bin/env python3
# python3 proof/gen_ke12.py > proof/ke12.bend
# bridge-emit 5: KEL, the pm_link sites' step keeps O (ce15 KEL / KELR).
# Twins of cr18's KSTAT / NK and cr17's KFSTAT(2) / KLINK(2) / KREADD(2) with
# ce9's OM as the goal, read from cr18.bend / cr17.bend: the member sites go
# to ke10 (OKH_FIFO/CHR/BLK, OKFSTAT3, OKLINK3, OKREADD3); the non-member
# leaves are ce15's own: a regular file / directory / symlink hit (and the
# empty root, the cwd a directory) moves on to its open or readlink (LEAF),
# a missed root's failed stat reports it (L.sc_err), a free node is no hit.
# KELM opens (k, a) as KELR does; KEL12 is KEL as a def (Data hyps only).
import re, os

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = {f: open(os.path.join(HERE, f + ".bend")).read() for f in ["cr17", "cr18"]}

D0 = "U32.to_nat(Tar.cfg_depth(C))"
SC = "Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}"
SCP = ("+roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, "
       "+groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64")
SCA = "roots, frames, open, links, users, groups, warned, odev, oino, tot"
MT = "Fs.Meta{mode, mt, ns, uid, gid}"
MW = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}"
IO = "+fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
IOA = "fds, inp, out, th, tr, ms, log"
LH = f"""+C: Tar.Cfg, +L: U32, +hd0: {{Nat.is_lt({D0}, 32n) == True{{}} : Bool}}, +h2: {{Nat.is_lt(2n+{D0}, 32n) == True{{}} : Bool}}, +hBL: {{Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd({D0})) == True{{}} : Bool}},
    +hg: {{Tar.cfg_gz(C) == False{{}} : Bool}}, +hout: {{Tar.cfg_out(C) == "/dev/stdout" : String}}"""
LHA = "C, L, hd0, h2, hBL, hg, hout"
HY = LH + f""", +hchk: {{Tar.cfg_chk(C) == True{{}} : Bool}}, +hverb: {{Tar.cfg_verbose(C) == False{{}} : Bool}},
    +N: Nat, +eN: {{1n+Lk.Bd(14n) == N : Nat}}, +hr: {{M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{{}} : Bool}}, +hids: {{M.ids_ok(w) == True{{}} : Bool}}"""
HYX = "C, L, hd0, h2, hBL, hg, hout, hchk, hverb, N, eN, hr, hids"
HNO = "+hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}"
OSCN = f"o: CE9.OSCN(w, roots0, C, {D0}, L, {SC}, ob, bx, out)"
# a leaf's context: what ce15's LEAF / L.sc_err take
LCP = f"+w: Fs.World, +roots0: List<&2, String>, {LH},\n    {SCP}, +bx: Tar.Bx, fuel: Nat, ob: Words.Sink, {IO}"
LCA = f"w, roots0, {LHA}, {SCA}, bx, fuel, ob, {IOA}"


def om(g):
    return f"CE9.OM(w, roots0, C, {D0}, L, Tar.m_turn({g}, {MW}))"


def balanced(s, i):
    d = 0
    for j in range(i, len(s)):
        if s[j] == '(':
            d += 1
        elif s[j] == ')':
            d -= 1
            if d == 0:
                return j + 1
    raise ValueError


def split_args(s):
    out, d, cur = [], 0, ""
    for ch in s:
        if ch in "({<":
            d += 1
        elif ch in ")}>":
            d -= 1
        if ch == "," and d == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def get_def(f, name):
    s = SRC[f]
    a = s.index(f"\ndef {name}(") + 1
    b = s.find("\ndef ", a + 1)
    c = s.find("\n# ", a + 1)
    if c >= 0 and (b < 0 or c < b):
        b = c
    return s[a:b if b >= 0 else len(s)].rstrip() + "\n"


def had_hno(f, name):
    t = get_def(f, name)
    return "+hno:" in t[:t.index("\n    -> C8.G(")]


def extras_args(f, name):
    return ", " + HYX + ("" if had_hno(f, name) else ", hno") + ", o"


def to_om(text):
    out = ""
    k = 0
    while True:
        j = text.find("C8.G(", k)
        if j < 0:
            return out + text[k:]
        e = balanced(text, j + 4)
        args = split_args(text[j + 5:e - 1])
        assert args[:5] == ["w", "roots0", "U", "B40", "B64"], args[:5]
        out += text[k:j] + om_raw(args[5], args[6])
        k = e


def om_raw(g, mw):
    return f"CE9.OM(w, roots0, C, {D0}, L, Tar.m_turn({g}, {mw}))"


def lin_to_plus(text):
    return text.replace("inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>",
                        "+inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>")


def replace_call(t, head, fn):
    # replace every call head(..) (head unqualified-or-qualified exactly) by fn(args)
    out, k = "", 0
    pat = re.compile(r"(?<![\w.])" + re.escape(head) + r"\(")
    while True:
        m = pat.search(t, k)
        if not m:
            return out + t[k:]
        j = m.start()
        e = balanced(t, m.end() - 1)
        args = split_args(t[m.end():e - 1])
        out += t[k:j] + fn(args)
        k = e


def twin(f, name, new, calls):
    # calls: {old_head: new_head_with_extras_fn}
    t = get_def(f, name)
    t = t.replace(f"def {name}(", f"def {new}(", 1)
    # the source's pattern names that the added hypotheses would shadow
    sig = t[:t.index("\n    -> C8.G(")]
    for v in ["h2", "hd0", "hBL", "hg", "hout", "hchk", "hverb", "N", "eN", "hr", "hids", "C", "L", "o"]:
        if re.search(r"[(,]\s*\+?" + v + r"\s*:", sig) is None:
            t = re.sub(r"(?<![\w.])" + v + r"(?![\w{])", v + "x", t) if re.search(r"(?<![\w.])" + v + r"(?![\w{])", t[len(sig):]) else t
    t = lin_to_plus(t)
    j = t.index("\n    -> C8.G(")
    extra = ", " + HY + ("" if "+hno:" in t[:j] else ", " + HNO) + ", " + OSCN
    t = t[:j - 1] + extra + t[j - 1:]
    t = to_om(t)
    for old, fn in calls.items():
        t = replace_call(t, old, fn)
    return t


def callx(newh, f, oldname):
    return lambda args: f"{newh}(" + ", ".join(args) + extras_args(f, oldname) + ")"


out = []
P = out.append
P("""# tar_entries, create half, KEmit part 12 (bridge-emit 5; generated by gen_ke12.py from
# cr18.bend / cr17.bend): KEL, the pm_link sites' step keeps O. Twins of cr18's KSTAT / NK and
# cr17's KFSTAT(2) / KLINK(2) / KREADD(2) with ce9's OM as the goal: a member goes to ke10's
# sites (OKH_FIFO/CHR/BLK, OKFSTAT3, OKLINK3, OKREADD3: pm_link -> pm_go with the member's KXP
# -> PGOK with ke7 KEM as the emission); the other answers are ce15's leaves (a regular file,
# directory or symlink hit and the empty root move on to their open / readlink: LEAF; a missed
# root's failed stat: L.sc_err; a free node is no hit: PK). KELM opens (k, a) as ce15 KELR does
# and JK as cr18 / cr17 do; KEL12 is ce15's KEL as a def taking Data hypotheses only.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cr17.bend as C17
import ./cr18.bend as C18
import ./ce9.bend as CE9
import ./ce15.bend as CE15
import ./ke10.bend as KE10
""")

# the non-member hits: the node's open / readlink next, a scan move (LEAF)
for K, N, X, XT in [("REG", "NReg", "data", "List<&2, U32>"), ("DIR", "NDir", "ks", "List<&2, Fs.Kid>"), ("SYM", "NSym", "tg", "String")]:
    node = f"Fs.{N}{{{MT}, {X}}}"
    STEP = "Tar.sk_step(Tar.KStat{d, name, p}, Tar.st_ans(M.st_node(%s, i, M.nlink(Fs.nodes(w), i))), " + SC + ", fuel, ob, bx)"
    P(f"""
# a {N} hit: its {'open' if K != 'SYM' else 'readlink'} next, a scan move with O's facts
def OKH_{K}(m: Fs.Meta, +{X}: {XT}, {LCP},
    +d: U32, +name: String, +p: String, +i: Nat, +hn: {{M.nget(Fs.nodes(w), i) == Fs.{N}{{m, {X}}} : Fs.Node}}, {OSCN})
    -> {om(f"Tar.sk_step(Tar.KStat{{d, name, p}}, C8.sti(w, i), {SC}, fuel, ob, bx)")}:
  match m:
    case Fs.Meta{{+mode, +mt, +ns, +uid, +gid}}:
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), {node}, hn) : {om(STEP % "_")}
      CE15.LEAF({STEP % node}, w, roots0, C, {D0}, L, hd0, h2, hBL, hg, hout, {IOA}, ({{==}}, (o, f => Unit{{}})))
""")

ANS = [("AGo", 0), ("AArgs", 1), ("AEnv", 1), ("ANum", 1), ("ASize", 1), ("AData", 1), ("AArr", 1), ("AKv", 2), ("AStat", 3),
       ("ANames", 2), ("AStr", 2), ("ARead", 3), ("AWr", 2), ("AWho", 3), ("AWords", 1)]
SK = [("KGo", 0), ("KStat", 3), ("KOpenF", 1), ("KFstat", 2), ("KOpenD", 2), ("KReadD", 3), ("KLink", 2), ("KErr", 1), ("KUser", 1),
      ("KGroup", 2), ("KEmit", 4)]


def con(c, n, pre="z"):
    return f"Tar.{c}{{" + ", ".join(f"{pre}{i}" for i in range(n)) + "}"


# a missed root: the stat failed, the error reported
MISS = [f"""
# a missed root's stat failed: the error reported (L.sc_err)
def OKMISS2(c: Bool, {LCP},
    +d: U32, +name: String, +path: String, +v: U32, ws: List<U32>, +hc: {{Bool.not(c) == True{{}} : Bool}}, {OSCN})
    -> {om(f"Tar.sk_stat(c, d, name, path, v, ws, {SC}, fuel, ob, bx)")}:
  match c:
    case True{{}}:
      Arr.C1.Bool.clash.ft({om(f"Tar.sk_stat(True{{}}, d, name, path, v, ws, {SC}, fuel, ob, bx)")}, hc)
    case False{{}}:
      CE15.L.sc_err(path, "Cannot stat", v, {SC}, fuel, ob, bx, w, roots0, C, {D0}, L, hd0, h2, hBL, hg, hout, {IOA}, o)

def OKMISS(a: Tar.Ans, {LCP},
    +d: U32, +name: String, +path: String, +hb: {{C8.astat_bad(a) == True{{}} : Bool}}, {OSCN})
    -> {om(f"Tar.sk_step(Tar.KStat{{d, name, path}}, a, {SC}, fuel, ob, bx)")}:
  match a:"""]
for c, n in ANS:
    if c == "AStat":
        MISS.append(f"""
    case Tar.AStat{{+k2, +v, ws}}:
      OKMISS2(U32.is_eq(k2, 0), {LCA}, d, name, path, v, ws, hb, o)""")
    else:
        MISS.append(f"""
    case {con(c, n)}:
      Arr.C1.Bool.clash.ft({om(f"Tar.sk_step(Tar.KStat{{d, name, path}}, {con(c, n)}, {SC}, fuel, ob, bx)")}, hb)""")
P("".join(MISS) + "\n")

# cr18 NK / KSTAT twins
def kh(K, X):
    return lambda args: f"OKH_{K}(m, {X}, {LCA}, d, name, p, i, hn, o)"


P("\n" + twin("cr18", "NK", "ONK", {
    "C13.KH_REG": kh("REG", "data"), "C13.KH_DIR": kh("DIR", "ks"), "C13.KH_SYM": kh("SYM", "tg"),
    "C17.KH_FIFO": callx("KE10.OKH_FIFO", "cr17", "KH_FIFO"), "C17.KH_CHR": callx("KE10.OKH_CHR", "cr17", "KH_CHR"),
    "C17.KH_BLK": callx("KE10.OKH_BLK", "cr17", "KH_BLK")}))
P("\n" + twin("cr18", "KSTAT", "OKSTAT", {
    "NK": callx("ONK", "cr18", "NK"),
    "C13.KMISS": lambda args: f"OKMISS(a, {LCA}, d, name, path, hb, o)",
    "C14.KEMPTY": lambda args: (f"OKH_DIR(M.meta_of(M.nget(Fs.nodes(w), Fs.cwd(w))), M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), {LCA}, "
                                f"4294967295, \"\", path, Fs.cwd(w), C18.DIRE(M.nget(Fs.nodes(w), Fs.cwd(w)), hcd), o)")}))
# cr17's wrappers
for top, mid, site in [("KFSTAT", "KFSTAT2", "KFSTAT3"), ("KLINK", "KLINK2", "KLINK3"), ("KREADD", "KREADD2", "KREADD3")]:
    P("\n" + twin("cr17", mid, "O" + mid, {site: callx("KE10.O" + site, "cr17", site)}))
    P("\n" + twin("cr17", top, "O" + top, {mid: callx("O" + mid, "cr17", mid)}))

# KELM: (k, a) opened as KELR
QH = f"""+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {{U64.up(32n, 1n) == U : Nat}}, +eB: {{U64.up(64n, 1n) == B64 : Nat}}, +e40: {{U64.up(40n, 1n) == B40 : Nat}},
    +hsm: {{Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{{}} : Bool}}, +hnl: {{Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{{}} : Bool}}, +hnlen: {{Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{{}} : Bool}},
    +hsz: {{Sm.sz_ok(Fs.nodes(w), B64) == True{{}} : Bool}}, {HNO}, +hcd: {{M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{{}} : Bool}},
    {HY}"""
QHA = f"w, roots0, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, {HYX}"
CK = "w, roots0, U, B40, B64, eU, eB"
SCM = "Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}"
CALL = {
    "KStat": ("Tar.KStat{+d, +name, +path}", "AStat", "Tar.AStat{+k2, +v, ws}",
              f"OKSTAT({CK}, e40, hsm, hnl, hnlen, hsz, hno, hcd, {SCA}, bx, fds, fuel, ob, inp, out, th, tr, ms, log, d, name, path, Tar.AStat{{k2, v, ws}}, j{extras_args('cr18', 'KSTAT')})"),
    "KFstat": ("Tar.KFstat{+fd, +path}", "AStat", "Tar.AStat{+k2, +v, ws}",
               f"OKFSTAT({CK}, hnl, hnlen, hsz, {SCA}, bx, fds, fuel, ob, inp, out, th, tr, ms, log, fd, path, Tar.AStat{{k2, v, ws}}, j{extras_args('cr17', 'KFSTAT')})"),
    "KReadD": ("Tar.KReadD{+st, +fd, +path}", "ANames", "Tar.ANames{+e, ns}",
               f"OKREADD({CK}, hnl, hnlen, hsz, {SCA}, bx, fds, fuel, ob, inp, out, th, tr, ms, log, hno, e40, st, fd, path, Tar.ANames{{e, ns}}, j{extras_args('cr17', 'KREADD')})"),
    "KLink": ("Tar.KLink{+st, +path}", "AStr", "Tar.AStr{+e, s}",
              f"OKLINK({CK}, hnl, hnlen, hsz, {SCA}, bx, fds, fuel, ob, inp, out, th, tr, ms, log, path, st, Tar.AStr{{e, s}}, j{extras_args('cr17', 'KLINK')})"),
}
KR = f"CE15.KELR(w, roots0, C, {D0}, L, k, a, sc, fuel, ob, bx, {IOA})"
B = [f"""
# KEL's step per (k, a): the four pm_link sites (KELR's cases), Unit elsewhere
def KELM({QH},
    k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, {IO},
    +hak: {{C8.sk_ok(k, a) == True{{}} : Bool}}, j: C8.JK(w, roots0, U, B40, B64, k, a, sc, bx, fds), o: CE9.OSCN(w, roots0, C, {D0}, L, sc, ob, bx, out))
    -> {KR}:
  match k:"""]
for c, n in SK:
    if c in CALL:
        pat, ac, apat, call = CALL[c]
        B.append(f"""
    case {pat}:
      match a:""")
        for c2, n2 in ANS:
            if c2 == ac:
                B.append(f"""
        case {apat}:
          match sc:
            case {SCM}:
              {call}""")
            else:
                B.append(f"""
        case {con(c2, n2, 'y')}:
          Unit{{}}""")
    else:
        B.append(f"""
    case {con(c, n, 'x')}:
      Unit{{}}""")
P("".join(B) + "\n")

P(f"""
# ce15's KEL as a def: the pm_link sites' step keeps O (Data hypotheses only)
def KEL12({QH})
    -> CE15.KEL(w, roots0, C, {D0}, L, U, B40, B64):
  k => a => sc => fuel => ob => bx => fds => inp => out => th => tr => ms => log => hak => j => o =>
    KELM({QHA}, k, a, sc, fuel, ob, bx, {IOA}, hak, j, o)
""")

txt = "".join(out)
for h in ["HNF", "HIB", "NL_AT0", "HC0", "HCA", "HBA", "LTF", "NOK"]:
    txt = re.sub(rf"(?<![\w.]){h}\(", f"C17.{h}(", txt)
txt = re.sub(r"(?<![\w.])DIRE\(", "C18.DIRE(", txt)
print(txt, end="")
