#!/usr/bin/env python3
# python3 proof/gen_ke10.py > proof/ke10.bend
# bridge-emit 3: the pm_link sites keep O. Built from cr17's member sites
# (KH_FIFO, KH_CHR, KH_BLK, KFSTAT3, KLINK3, KREADD3), read from cr17.bend
# itself: the goal C8.G(.., g, mw) becomes CE9.OM(.., m_turn(g, mw)), and the
# final C16.PL call (cr16's J step) becomes ke9's PLE with the member's own
# facts (k0, kpm, kdd, KBK, meta_ok, the owner names' str_ok) and O's OSCN;
# KREADD3's C15.PGO becomes PLD (the directory: pm_link of kind 53 is pm_go).
import re, os

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = open(os.path.join(HERE, "cr17.bend")).read()

D0 = "U32.to_nat(Tar.cfg_depth(C))"
SC = "Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}"
MT = "Fs.Meta{mode, mt, ns, uid, gid}"
HY = f"""+C: Tar.Cfg, +L: U32, +hd0: {{Nat.is_lt({D0}, 32n) == True{{}} : Bool}}, +h2: {{Nat.is_lt(2n+{D0}, 32n) == True{{}} : Bool}}, +hBL: {{Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd({D0})) == True{{}} : Bool}},
    +hg: {{Tar.cfg_gz(C) == False{{}} : Bool}}, +hout: {{Tar.cfg_out(C) == "/dev/stdout" : String}}, +hchk: {{Tar.cfg_chk(C) == True{{}} : Bool}}, +hverb: {{Tar.cfg_verbose(C) == False{{}} : Bool}},
    +N: Nat, +eN: {{1n+Lk.Bd(14n) == N : Nat}}, +hr: {{M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{{}} : Bool}}, +hids: {{M.ids_ok(w) == True{{}} : Bool}}"""
HYA = "hd0, h2, hBL, hg, hout, hchk, hverb, N, eN"
HNO = "+hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}"
OSCN = f"o: CE9.OSCN(w, roots0, C, {D0}, L, {SC}, ob, bx, out)"


def balanced(s, i):
    # s[i] == '(' ; return index after the matching ')'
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


def get_def(name):
    a = SRC.index(f"\ndef {name}(") + 1
    b = SRC.find("\ndef ", a + 1)
    return SRC[a:b if b >= 0 else len(SRC)].rstrip() + "\n"


def to_om(text):
    # C8.G(w, roots0, U, B40, B64, g, mw) -> CE9.OM(w, roots0, C, D0, L, Tar.m_turn(g, mw))
    out = ""
    k = 0
    while True:
        j = text.find("C8.G(", k)
        if j < 0:
            return out + text[k:]
        e = balanced(text, j + 4)
        args = split_args(text[j + 5:e - 1])
        assert args[:5] == ["w", "roots0", "U", "B40", "B64"], args[:5]
        out += text[k:j] + f"CE9.OM(w, roots0, C, {D0}, L, Tar.m_turn({args[5]}, {args[6]}))"
        k = e


PLN = ("w roots0 U B40 B64 eU eB roots frames open links users groups warned odev oino tot bx fds fuel ob inp out th tr ms log "
       "t mode uid gid sz mt ns ma mi i nl path link kind fd k p mfs xs hl B fds1 cw hB fr c1 c2 nu ng et erf eod ecn hc bh bk dz op "
       "hp0 hp hlk hsz he hnU hiB hk").split()


def ple(args, own):
    a = dict(zip(PLN, args))
    assert len(args) == len(PLN), (len(args), len(PLN))
    seq = ["w", "roots0", "C", "L", "U", "B64", "eU", "eB", HYA, "hno", "hr"] + \
        [a[x] for x in "roots frames open links users groups warned odev oino tot bx fuel ob fds inp out th tr ms log".split()] + \
        [a[x] for x in "t mode uid gid sz mt ns ma mi i nl path link kind fd".split()] + \
        [a[x] for x in "k p B40 mfs xs hl cw c1 c2 nu ng et erf he hnU hiB hp0".split()] + own + ["o", a["hk"]]
    return "KE9.PLE(" + ", ".join(seq) + ")"


def lin_to_plus(text):
    return text.replace("inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>",
                        "+inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>")


def site(name, new, own_fn):
    t = get_def(name)
    t = t.replace(f"def {name}(", f"def {new}(", 1)
    t = lin_to_plus(t)
    # extra params before the return arrow
    j = t.index("\n    -> C8.G(")
    extra = ", " + HY + (", " + HNO if "+hno:" not in t[:j] else "") + ", " + OSCN
    t = t[:j - 1] + extra + t[j - 1:]
    t = to_om(t)
    # the final J step
    j = t.rindex("C16.PL(")
    e = balanced(t, j + 6)
    args = split_args(t[j + 7:e - 1])
    t = t[:j] + ple(args, own_fn(dict(zip(PLN, args)))) + t[e:]
    return t


def nodeok(node):
    # node_ok(node) from hno and hn
    return (f"Equal.trans(Bool, M.node_ok({node}, Fs.nodes(w)), M.node_ok(M.nget(Fs.nodes(w), i), Fs.nodes(w)), True{{}}, "
            f"Equal.sym(Bool, M.node_ok(M.nget(Fs.nodes(w), i), Fs.nodes(w)), M.node_ok({node}, Fs.nodes(w)), Equal.cong(Fs.Node, Bool, z => M.node_ok(z, Fs.nodes(w)), M.nget(Fs.nodes(w), i), {node}, hn)), "
            f"KE8.NOK(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w), i, hno))")


IDS = ["ANS(Fs.users(w), uid, F1.andl(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), hids))",
       "ANS(Fs.groups(w), gid, F1.andr(M.accts_ok(Fs.users(w)), M.accts_ok(Fs.groups(w)), hids))"]


def own_plain(a):
    node = {"Fs.EFifo": f"Fs.NFifo{{{MT}}}"}
    k = a["k"]
    if k.startswith("Fs.EFifo"):
        n = f"Fs.NFifo{{{MT}}}"
        hmo = nodeok(n)
    else:
        m = re.match(r"Fs\.EDev\{Fs\.Meta\{mode, mt, ns, uid, gid\}, (\w+\{\}), x, y\}", k)
        n = f"Fs.NDev{{{MT}, {m.group(1)}, x, y}}"
        hmo = nodeok(n)
    return [k, "{==}", "{==}", "Unit{}", "Unit{}", hmo] + IDS


def own_sym(a):
    n = f"Fs.NSym{{{MT}, tg}}"
    ok = nodeok(n)
    hmo = f"F1.andl(M.meta_ok({MT}), Bool.and(Bool.not(String.is_empty(tg)), M.str_ok(tg)), {ok})"
    kbk = f"F1.andr(Bool.not(String.is_empty(tg)), M.str_ok(tg), F1.andr(M.meta_ok({MT}), Bool.and(Bool.not(String.is_empty(tg)), M.str_ok(tg)), {ok}))"
    return [a["k"], "{==}", "{==}", "Unit{}", kbk, hmo] + IDS


def own_reg(a):
    n = f"Fs.NReg{{{MT}, data}}"
    ok = nodeok(n)
    hmo = f"F1.andl(M.meta_ok({MT}), M.data_ok(data), {ok})"
    dok = f"DBO(data, F1.andr(M.meta_ok({MT}), M.data_ok(data), {ok}))"
    eln = (f"Equal.sym(Nat, U64.to_nat(U64.from_nat(List.length(&2, U32, data))), Pk.lenn(data), "
           f"C23.SZL(w, i, {MT}, data, B64, eB, hn, hsz))")
    pd = f"Inr{{(i, ({MT}, (C23.HFX(fds1, i, fd, U, eU, hU1, hfd), hn)))}}"
    return [a["k"], "{==}", "{==}", pd, f"({dok}, {eln})", hmo] + IDS


out = []
P = out.append
P(f"""# tar_entries, create half, KEmit part 10 (bridge-emit 3; generated by gen_ke10.py from
# cr17.bend): the pm_link sites keep O. cr17's member sites with the goal ce9's OM (m_turn of
# the step) and, in place of cr16's J step C16.PL, ke9's PLE with the member's own facts: k0
# its model kind, kpm and kdd by computation (a regular file's data through its new descriptor:
# C23.HFX), KBK (a symlink's target, a file's bytes from node_ok, its length from small's sz_ok),
# meta_ok from nodes_ok (ke8 NOK), the owner names' str_ok from ids_ok (ANS). OKREADD3: a
# directory, pm_link of kind 53 is pm_go of its Pm (PLD: KXPB with the model's EDir entry).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./cr4.bend as C4
import ./cr6.bend as C6
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cr9.bend as C9
import ./cr16.bend as C16
import ./cr17.bend as C17
import ./cr23.bend as C23
import ./rl1.bend as R1
import ./rl2.bend as R2
import ./fsm1.bend as F1
import ./ce9.bend as CE9
import ./ce12.bend as CE12
import ./ce15.bend as CE15
import ./ke7.bend as KE7
import ./ke8.bend as KE8
import ./ke9.bend as KE9

# an account's name is a byte string ("" when the id has none)
def ANS(us: List<&2, Fs.Acct>, +u: U32, +h: {{M.accts_ok(us) == True{{}} : Bool}}) -> {{M.str_ok(M.acct_name(us, u)) == True{{}} : Bool}}:
  match us:
    case Nil{{}}:
      {{==}}
    case Con{{a, +t}}:
      match a:
        case Fs.Acct{{+n, +j}}:
          +hh = F1.andl(Bool.and(Bool.not(String.is_empty(n)), M.str_ok(n)), Bool.and(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t)), h)
          +ht = F1.andr(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t), F1.andr(Bool.and(Bool.not(String.is_empty(n)), M.str_ok(n)), Bool.and(Maybe.is_none(&2, U32, M.acct_id(t, n)), M.accts_ok(t)), h))
          ANSP(U32.is_eq(j, u), n, M.acct_name(t, u), F1.andr(Bool.not(String.is_empty(n)), M.str_ok(n), hh), ANS(t, u, ht))

# data_ok is bytes_ok
def DBO(d: List<&2, U32>, +h: {{M.data_ok(d) == True{{}} : Bool}}) -> {{BL.bytes_ok(d) == True{{}} : Bool}}:
  match d:
    case Nil{{}}:
      {{==}}
    case Con{{+x, +t}}:
      +h1 = F1.andl(U32.is_lt(x, 256), M.data_ok(t), h)
      %Equal.sym(Bool, U32.is_lt(x, 256), True{{}}, h1) : {{Bool.and(_, BL.bytes_ok(t)) == True{{}} : Bool}}
      DBO(t, F1.andr(U32.is_lt(x, 256), M.data_ok(t), h))
""")
# ANSP must precede ANS: insert it before
anspd = """# a pick of two byte strings is one
def ANSP(b: Bool, +x: String, +y: String, +hx: {M.str_ok(x) == True{} : Bool}, +hy: {M.str_ok(y) == True{} : Bool}) -> {M.str_ok(Bool.pick(String, b, x, y)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

"""
out[0] = out[0].replace("# an account's name is", anspd + "# an account's name is")

for nm, new, fn in [("KH_FIFO", "OKH_FIFO", own_plain), ("KH_CHR", "OKH_CHR", own_plain), ("KH_BLK", "OKH_BLK", own_plain),
                    ("KLINK3", "OKLINK3", own_sym), ("KFSTAT3", "OKFSTAT3", own_reg)]:
    P("\n" + site(nm, new, fn))

# the directory: pm_link of kind 53 is pm_go of the model's EDir entry (PLD)
STD = f"Tar.Stt{{2, mode, uid, gid, U64.from_nat(0n), mt, ns, U64.U64{{0, 1}}, U64.from_nat(i), U32.from_nat(M.nlink(Fs.nodes(w), i)), 0, 0}}"
PMD = f"Tar.Pm{{{STD}, String.append(path, \"/\"), \"\", 53, Tar.no_fd()}}"
SC2 = "Tar.Sc{roots, Tar.Fr{fd, String.append(path, \"/\"), names} <> frames, open, links, users, groups, warned, odev, oino, tot}"
MWD = "Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}"
HYD = HY.replace("+hr:", "+hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}, +hr:")
P(f"""
# a directory's member: pm_go of its Pm at the pushed frame keeps O (the
# model's EDir entry next: KXPB with k0 = EDir{{M}}; nu/ng/et/erf from CMT)
def PLD(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B64: Nat, +eU: {{U64.up(32n, 1n) == U : Nat}}, +eB: {{U64.up(64n, 1n) == B64 : Nat}}, {HYD},
    +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +bx: Tar.Bx, fuel: Nat, ob: Words.Sink, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +mode: U32, +mt: U64.U64, +ns: U32, +uid: U32, +gid: U32, +i: Nat, +ks: List<&2, Fs.Kid>, +path: String, +fd: U32, +names: List<&2, String>,
    +B40: Nat, +mfs2: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +fds1: List<&2, M.Fd>,
    ct: C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds1),
    cw: C7.CW(w, roots0, B40, roots, mfs2, M.Va{{M.xe(w, path, Fs.EDir{{{MT}}}, {MT}) <> xs, hl}}),
    +hn: {{M.nget(Fs.nodes(w), i) == Fs.NDir{{{MT}, ks}} : Fs.Node}}, {OSCN})
    -> CE9.OM(w, roots0, C, {D0}, L, Tar.m_turn(Tar.pm_go({PMD}, {SC2}, fuel, ob, bx), {MWD})):
  match ct:
    case (+c1, ct_0):
      match ct_0:
        case (+c2, ct_1):
          match ct_1:
            case (nu, ct_2):
              match ct_2:
                case (ng, ct_3):
                  match ct_3:
                    case (+et, ct_4):
                      match ct_4:
                        case (+erf, ct_5):
                          match ct_5:
                            case (+eod, +ecn):
                              ext = KE9.SUFC(w, roots0, B40, roots, mfs2, M.xe(w, path, Fs.EDir{{{MT}}}, {MT}) <> xs, hl, cw)
                              +hmo = F1.andl(M.meta_ok({MT}), M.kids_ok(ks, Fs.nodes(w)), {nodeok(f"Fs.NDir{{{MT}, ks}}")})
                              kx = KE9.KXPB(w, roots0, hno, hr, fds, tot, xs, path, Fs.EDir{{{MT}}}, Fs.EDir{{{MT}}}, {MT}, 2, U64.from_nat(0n), U64.U64{{0, 1}}, U64.from_nat(i), U32.from_nat(M.nlink(Fs.nodes(w), i)), 0, 0, Tar.no_fd(), {PMD}, {{==}}, Unit{{}}, Unit{{}}, hmo, {IDS[0]}, {IDS[1]}, {{==}}, et, erf, ext)
                              CE15.PGOK({PMD}, {SC2}, fuel, ob, bx, w, roots0, C, {D0}, L, hd0, h2, hBL, hg, hout, fds, inp, out, th, tr, ms, log, o, kx, nu, ng,
                                e => KE7.KEM(w, roots0, C, L, {HYA}, Tar.pm_go({PMD}, {SC2}, fuel, ob, bx), fuel, ob, fds, inp, out, th, tr, ms, log, e))
""")


def site_dir():
    t = get_def("KREADD3")
    t = t.replace("def KREADD3(", "def OKREADD3(", 1)
    t = lin_to_plus(t)
    j = t.index("\n    -> C8.G(")
    assert "+hno:" in t[:j]
    t = t[:j - 1] + ", " + HY + ", " + OSCN + t[j - 1:]
    t = to_om(t)
    j = t.rindex("C15.PGO(")
    e = balanced(t, j + 7)
    call = ("PLD(w, roots0, U, B64, eU, eB, C, L, " + HYA + ", hno, hr, hids, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fuel, ob, "
            "M.fadd(fds1, M.FdOpen{i, False{}, 0n}), inp, out, th, tr, ms, log, mode, mt, ns, uid, gid, i, ks, path, fd, Hs.sort(Tar.strs(M.knames(ks))), B40, "
            "C4.Mf{String.append(path, \"/\"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> mfs, xs, hl, fds1, ct, cw2, hn, o)")
    return t[:j] + call + t[e:]


P("\n" + site_dir())

# cr17's local helpers referenced unqualified
txt = "".join(out)
for h in ["HNF", "HIB", "NL_AT0", "HC0", "HCA", "HBA", "LTF", "NOK"]:
    txt = re.sub(rf"(?<![\w.]){h}\(", f"C17.{h}(", txt)
txt = txt.replace("KE8.C17.NOK(", "KE8.NOK(")
print(txt, end="")
