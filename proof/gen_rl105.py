# python3 proof/gen_rl105.py > proof/rl105.bend  (bridge-real 27)
# The hard link member (kind 49) in BOTH branches for rl79's run with the
# frame: rl78 FK54U's and rl82 FK54R / FK54 / MSF54's text with the link's
# fs layers (rl103 FSL49U, rl104 FSL49R, both at rl100 Fk49), and PRS49 from
# fsm6 ENT_LINK / ENT_LINK_M (world addkid / unchanged: the frame stays).
import os, re
here = os.path.dirname(os.path.abspath(__file__))

def defs(fn, names):
    src = open(os.path.join(here, fn)).read().split('\n')
    out = []
    for nm in names:
        s = next(i for i, l in enumerate(src) if l.startswith('def %s(' % nm))
        e = next((i for i in range(s + 1, len(src)) if src[i].startswith('def ') or src[i].startswith('# ')), len(src))
        b = src[s:e]
        while b and b[-1].strip() == '':
            b.pop()
        out.append('\n'.join(b))
    return '\n\n'.join(out)

U_TXT = defs('rl78.bend', ['FK54U.o', 'FK54U.w', 'FK54U.i', 'FK54U'])
R_TXT = defs('rl82.bend', ['FK54R.o', 'FK54R.w', 'FK54R.i', 'FK54R', 'FK54.k', 'FK54', 'MSF54'])

FK0 = 'RL13.pf2(U, RL13.pf(Tar.ini(Tar.comps(path)), (6n + 0n : Nat)))'
FKR = 'Nat.add(2n, Nat.add(2n, %s))' % FK0
FK = 'RL100.Fk49(U, path, link)'
HCN = '+hcn: {M.cname_ok(M.slast(Tar.comps(path))) == True{} : Bool}'
HTC = '+htc: {M.cname_ok(M.slast(Tar.comps(link))) == True{} : Bool}'

def common(t):
    t = t.replace('Hd.Mh{path, 54,', 'Hd.Mh{path, 49,')
    t = t.replace(FKR, FK).replace(FK0, FK)
    assert '6n + 0n' not in t
    t = t.replace(HCN, HCN + ', ' + HTC)
    t = t.replace('hcc, hcn,', 'hcc, hcn, htc,')
    t = t.replace('Tar.meta_kind(54)', 'Tar.meta_kind(49)').replace('U32.is_eq(54, Ustar.bad_kind())', 'U32.is_eq(49, Ustar.bad_kind())')
    t = t.replace('RL77.MSZ(path, 54,', 'RL77.MSZ(path, 49,')
    t = t.replace('FK54', 'FK49').replace('MSF54', 'MSF49')
    assert ', 54,' not in t and '(54)' not in t, [l for l in t.split('\n') if '54' in l][:3]
    return t

U_TXT = common(U_TXT).replace('RL72.FSL54U(', 'RL103.FSL49U(')
R_TXT = common(R_TXT).replace('RL81.FSL54R(', 'RL104.FSL49R(')
# the non-root branch: rl103's bound is Fk49 already
m = re.search(r'x => ps => rx => hx => fb => FSPW\(.*?\n\s+RL78\.FK49U\((.*?)\)\(x, ps, rx, hx, fb\)\)', R_TXT, re.S)
assert m
R_TXT = R_TXT.replace(m.group(0), 'FK49U(%s)' % m.group(1))
assert 'FSPW' not in R_TXT and 'KUR' not in R_TXT

H = 'Hd.Mh{path, 49, mode, uid, gid, U64.zero(), mtime, ns, uname, gname, link, maj, min}'
E = 'CE1.rd(CE1.Mm{%s, []})' % H
PE = 'Ustar.srev(M.drop_sl(Ustar.srev(path, "")), "")'
CS = 'Tar.comps(path)'
NS = 'Fs.nodes(w)'
HF = '+path: String, +mode: U32, +uid: U32, +gid: U32, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32'
HA = 'path, mode, uid, gid, mtime, ns, uname, gname, link, maj, min'
GT = '{RL79.fr(F6.xw(M.x_ent(%s, M.Xs{M.Ps{w, fds}, dfs}))) == RL79.fr(w) : RL79.Fr}' % E
B0 = HF + ', ' + HCN + ', ' + HTC + ', +w: Fs.World, +fds: List<&2, M.Fd>, +dfs: List<&2, M.Df>'
A0 = HA + ', hcn, htc, w, fds, dfs'
TQ = (',\n    +hp: {M.clean(%s) == Some{%s} : Maybe<&2, List<&2, String>>}, +td: Nat, +htd: {F16.tres(M.sinit(%s), %s, Fs.cwd(w)) == Some{td} : Maybe<&2, Nat>},\n'
  '    +dm: Fs.Meta, +dks: List<&2, Fs.Kid>, +hdn: {M.nget(%s, td) == Fs.NDir{dm, dks} : Fs.Node}, +hk: {M.kfind(dks, M.slast(%s)) == None{} : Maybe<&2, Nat>}') % (PE, CS, CS, NS, NS, CS)
TQA = A0 + ', hp, td, htd, dm, dks, hdn, hk'
TG = ',\n    +tcs: List<&2, String>, +hto: {M.clean(link) == Some{tcs} : Maybe<&2, List<&2, String>>}, +hne: {M.seq(tcs, %s) == False{} : Bool}' % CS
TGA = TQA + ', tcs, hto, hne'
TD = (',\n    +tdl: Nat, +httd: {F16.tres(M.sinit(tcs), %s, Fs.cwd(w)) == Some{tdl} : Maybe<&2, Nat>}, +tmt: Fs.Meta, +tks: List<&2, Fs.Kid>, +htn: {M.nget(%s, tdl) == Fs.NDir{tmt, tks} : Fs.Node}') % (NS, NS)
TDA = TGA + ', tdl, httd, tmt, tks, htn'
CPB = lambda l, d, h: 'F11.CPB_CP(M.sinit(%s), %s, Fs.cwd(w), %s, F16.TRES_CPB(M.sinit(%s), %s, Fs.cwd(w), %s, %s))' % (l, NS, d, l, NS, d, h)
HTC2 = 'Equal.trans(Bool, M.cname_ok(M.slast(tcs)), M.cname_ok(M.slast(Tar.comps(link))), True{}, Equal.cong(List<&2, String>, Bool, z => M.cname_ok(M.slast(z)), tcs, Tar.comps(link), Equal.sym(List<&2, String>, Tar.comps(link), tcs, RL16.CLEAN_CS(link, tcs, hto))), htc)'
XE = 'M.x_ent(%s, M.Xs{M.Ps{w, fds}, dfs})' % E
KJ = 'M.kfind(M.kids_of(M.nget(%s, tdl)), M.slast(tcs))' % NS

P = []
# g: the target's lookup
s = 'def PRS49.g(' + B0 + TQ + TG + TD + ',\n    mj: Maybe<&2, Nat>, +ej: {M.kfind(tks, M.slast(tcs)) == mj : Maybe<&2, Nat>}, +hg2: {F39.tm_tg(mj, M.is_root(w), %s) == True{} : Bool})\n    -> %s:\n' % (NS, GT)
s += '  match mj:\n    case None{}:\n'
s += '      hx = F6.ENT_LINK_M(%s, link, uname, gname, w, fds, dfs, %s, td, dm, dks, tcs, tdl, tmt, tks, hp, %s, hdn, hk, hcn, hto, hne, htn, ej, %s, %s)\n' % (PE, CS, CPB(CS, 'td', 'htd'), HTC2, CPB('tcs', 'tdl', 'httd'))
s += '      Equal.cong(Fs.World, RL79.Fr, y => RL79.fr(y), F6.xw(%s), w, RL79.XRW(%s, w, dfs, hx))\n' % (XE, XE)
s += '    case Some{+j}:\n'
s += '      +A = Bool.not(M.is_dir(M.nget(%s, j)))\n      +B = Bool.not(M.is_free(M.nget(%s, j)))\n' % (NS, NS)
s += '      hx = F6.ENT_LINK(%s, link, uname, gname, w, fds, dfs, %s, td, dm, dks, tcs, tdl, j, tmt, tks, hp, %s, hdn, hk, hcn, hto, hne, htn, ej, %s, RL103.NOTT(M.is_dir(M.nget(%s, j)), RL17.AND_L(A, B, hg2)), RL103.NOTT(M.is_free(M.nget(%s, j)), RL17.AND_R(A, B, hg2)), %s)\n' % (PE, CS, CPB(CS, 'td', 'htd'), HTC2, NS, NS, CPB('tcs', 'tdl', 'httd'))
W2 = 'M.addkid(w, td, M.slast(%s), j)' % CS
s += '      Equal.trans(RL79.Fr, RL79.fr(F6.xw(%s)), RL79.fr(%s), RL79.fr(w), Equal.cong(Fs.World, RL79.Fr, y => RL79.fr(y), F6.xw(%s), %s, RL79.XRW(%s, %s, dfs, hx)), RL79.FRADD(w, td, M.slast(%s), j))\n' % (XE, W2, XE, W2, XE, W2, CS)
P.append(s)
# d: the target's directory node
s = 'def PRS49.d(' + B0 + TQ + TG + ',\n    +tdl: Nat, +httd: {F16.tres(M.sinit(tcs), %s, Fs.cwd(w)) == Some{tdl} : Maybe<&2, Nat>}, isd: F11.ISD(M.nget(%s, tdl)), +hg2: {F39.tm_tg(%s, M.is_root(w), %s) == True{} : Bool})\n    -> %s:\n' % (NS, NS, KJ, NS, GT)
s += '  match isd:\n    case (+tmt, isd1):\n      match isd1:\n        case (+tks, +htn):\n'
s += '          +ek = Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), M.slast(tcs)), M.nget(%s, tdl), Fs.NDir{tmt, tks}, htn)\n' % NS
s += '          PRS49.g(%s, tdl, httd, tmt, tks, htn, %s, Equal.sym(Maybe<&2, Nat>, %s, M.kfind(tks, M.slast(tcs)), ek), hg2)\n' % (TGA, KJ, KJ)
P.append(s)
# q: the target's parent
s = 'def PRS49.q(' + B0 + TQ + TG + ',\n    mt: Maybe<&2, Nat>, +em: {F16.tres(M.sinit(tcs), %s, Fs.cwd(w)) == mt : Maybe<&2, Nat>}, +hq: {F39.tm_lt(mt, M.slast(tcs), M.is_root(w), %s) == True{} : Bool})\n    -> %s:\n' % (NS, NS, GT)
s += '  match mt:\n    case None{}:\n      Arr.C1.Bool.clash.ft(%s, hq)\n    case Some{+tdl}:\n' % GT
s += '      +A = M.is_dir(M.nget(%s, tdl))\n      +B = F39.tm_tg(%s, M.is_root(w), %s)\n' % (NS, KJ, NS)
s += '      isd = F11.DIRV(M.nget(%s, tdl), RL17.AND_L(A, B, hq))\n' % NS
s += '      PRS49.d(%s, tdl, em, isd, RL17.AND_R(A, B, hq))\n' % TGA
P.append(s)
# k: the target's components
s = 'def PRS49.k(' + B0 + TQ + ',\n    m: Maybe<&2, List<&2, String>>, +em: {M.clean(link) == m : Maybe<&2, List<&2, String>>}, +hk2: {F39.tm_lk(m, %s, w) == True{} : Bool})\n    -> %s:\n' % (CS, GT)
s += '  match m:\n    case None{}:\n      Arr.C1.Bool.clash.ft(%s, hk2)\n    case Some{+tcs}:\n' % GT
s += '      +A = Bool.not(M.seq(tcs, %s))\n      +B = F39.tm_lt(F16.tres(M.sinit(tcs), %s, Fs.cwd(w)), M.slast(tcs), M.is_root(w), %s)\n' % (CS, NS, NS)
s += '      PRS49.q(%s, tcs, em, RL103.NOTT(M.seq(tcs, %s), RL17.AND_L(A, B, hk2)), F16.tres(M.sinit(tcs), %s, Fs.cwd(w)), {==}, RL17.AND_R(A, B, hk2))\n' % (TQA, CS, NS)
P.append(s)
# t: tame's facts
s = 'def PRS49.t(' + B0 + ', tq: RL103.TQL(%s, link, w, %s))\n    -> %s:\n' % (PE, CS, GT)
s += '  match tq:\n    case (tq1, +hk2):\n      match tq1:\n        case (+hp, tds):\n          match tds:\n            case (+td, tds1):\n              match tds1:\n                case (+htd, tdp):\n                  match tdp:\n                    case (+dm, tdp1):\n                      match tdp1:\n                        case (+dks, tdp2):\n                          match tdp2:\n                            case (+hdn, +hk):\n'
s += '                              PRS49.k(%s, hp, td, htd, dm, dks, hdn, hk, M.clean(link), {==}, hk2)\n' % A0
P.append(s)
s = 'def PRS49.x(' + HF + ', +hcc: {Tar.comps(%s) == %s : List<&2, String>}, %s, %s,\n    +X: M.Xs, +tm: {F39.tame_e(%s, F6.xw(X)) == True{} : Bool})\n    -> {RL79.fr(F6.xw(M.x_ent(%s, X))) == RL79.fr(F6.xw(X)) : RL79.Fr}:\n' % (PE, CS, HCN, HTC, E, E)
s += '  match X:\n    case M.Xs{+xps, +dfs}:\n      match xps:\n        case M.Ps{+w, +fds}:\n'
s += '          PRS49.t(%s, hcn, htc, w, fds, dfs, RL103.TUL(%s, link, uname, gname, w, %s, tm, hcc))\n' % (HA, PE, CS)
P.append(s)
s = '# Exported: the frame across the link\'s model step\ndef PRS49(' + HF + ', +hcc: {Tar.comps(%s) == %s : List<&2, String>}, %s, %s)\n    -> RL79.PRS(CE1.Mm{%s, []}):\n' % (PE, CS, HCN, HTC, H)
s += '  X => tm => PRS49.x(%s, hcc, hcn, htc, X, tm)\n' % HA
P.append(s)

print('''# GENERATED by proof/gen_rl105.py (python3 proof/gen_rl105.py > proof/rl105.bend)
# bridge-real, layer 105: the HARD LINK member (kind 49, size 0) in BOTH
# branches, for rl79's run with the frame (h49 = Mh{path, 49, .., size 0, ..}).
#   FK49U(h's fields, U, hcc, hcn, htc, X, tm, hr: not is_root(xw X))
#     : RL77.FK(h49, X, U, Fk49, G): rl103 FSL49U at every state RX relates to X.
#   FK49R(.., X, tm, hr: is_root(xw X), hneu / hneg at xw X) : RL77.FK(..):
#     rl104 FSL49R.   FK49(.., F0, hu0, hg0, X, tm, hw: fr(xw X) == F0): the
#     split on F0's root flag.  Fk49 = RL100.Fk49(U, path, link) (both
#     branches), G = fcq(U, ini(comps path)).
#   PRS49(h's fields, hcc, hcn, htc) : RL79.PRS(Mm{h49, []}): tame's link
#     facts pick fsm6 ENT_LINK (world addkid: RL79.FRADD) or ENT_LINK_M
#     (world unchanged).
#   MSF49(.. as rl82 MSF54, + htc after hcn) : RL79.MSF(Mm{h49, []}, tl, z,
#     RL77.cz(pc h49, Fk49, G), U, F0, inp, out, th) by rl77 MSZ.
# From rl78 / rl82's text (gen_rl78 / gen_rl82), the FIFO's FSL54U / FSL54R
# replaced by the link's, htc added; PRS49 written here.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as SM
import ./fsm6.bend as F6
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./fsm39.bend as F39
import ./rx0.bend as RX0
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl16.bend as RL16
import ./rl17.bend as RL17
import ./rl40.bend as RL40
import ./rl53.bend as RL53
import ./rl70.bend as RL70
import ./rl72.bend as RL72
import ./rl77.bend as RL77
import ./rl79.bend as RL79
import ./rl100.bend as RL100
import ./rl103.bend as RL103
import ./rl104.bend as RL104
import ./rp7.bend as RP7
import ./ce1.bend as CE1
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# Non-root (rl78's text)
# ----------------------
''')
print(U_TXT)
print('\n# Root, and both branches by the frame (rl82\'s text)\n# ---------------------------------------------------\n')
print(R_TXT)
print('\n# The frame across the link\'s model step\n# --------------------------------------\n')
print('\n'.join(P))
