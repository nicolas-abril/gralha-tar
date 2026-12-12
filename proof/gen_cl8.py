#!/usr/bin/env python3
# Generates proof/cl8.bend (bridge-cli L10, part 1: the view walk's frame).
# Usage: python3 proof/gen_cl8.py
import os, sys, io
_buf = io.StringIO(); _out = sys.stdout; sys.stdout = _buf
W2 = "Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}"
W = "Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}"
WP = "+ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64"
WA = "ns, ns2, wr, wc, us, gs, eu, eg, um, nw"
P = "String.append(pre, nm)"
PS = 'String.append(String.append(pre, nm), "/")'
N = "M.nget(ns, i)"
N2 = "M.nget(ns2, i)"
SK = f"M.subkids({N})"
X2 = f"M.vemit(cd, {N}, i, {P}, {W2}, acc)"
X = f"M.vemit(cd, {N}, i, {P}, {W}, acc)"
out = []
out.append('''# bridge-cli L10, part 1 (the frame of the view's walk): the walk below a
# kid list reads the world only through the nodes it visits, their link
# counts, and the owner name lists. AG(f, ks, ns, ns2): along the walk over
# ks (fuel f, nodes ns), every kid's node and link count are the same in
# ns2. FRAME: then the walk in a world with nodes ns2 is the walk in the
# same world with nodes ns. VEM: one entry (vemit) needs only the kid's
# link count. (L10 then needs AG for tar c's world with the archive F: a
# new node appended, the current directory's names gained F.)
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64

def AG(f: Nat, ks: List<&2, Fs.Kid>, ns: List<&2, Fs.Node>, ns2: List<&2, Fs.Node>) -> Type:
  match f, ks:
    case g, Nil{}:
      {True{} == True{} : Bool}
    case 0n, Con{k, r}:
      {True{} == True{} : Bool}
    case 1n+g, Con{Fs.Kid{n, i}, r}:
      Sigma<&1, &1, {M.nget(ns2, i) == M.nget(ns, i) : Fs.Node}, _ => Sigma<&1, &1, {M.nlink(ns2, i) == M.nlink(ns, i) : Nat}, _ => Sigma<&1, &1, AG(g, M.subkids(M.nget(ns, i)), ns, ns2), _ => AG(1n+g, r, ns, ns2)>>>
''')
out.append(f'''def VSE(f: Maybe<&2, String>, +cd: Bool, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, {WP}) -> {{M.v_seen(f, cd, {W2}, k, m, i, p, nl, xs, hl) == M.v_seen(f, cd, {W}, k, m, i, p, nl, xs, hl) : M.Va}}:
  match f:
    case None{{}}:
      {{==}}
    case Some{{q}}:
      {{==}}
''')
s = f"def VEM(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, acc: M.Va, {WP}, e: {{M.nlink(ns2, i) == M.nlink(ns, i) : Nat}}) -> {{M.vemit(cd, n, i, p, {W2}, acc) == M.vemit(cd, n, i, p, {W}, acc) : M.Va}}:\n  match n:\n"
for c, fs in [("NReg", "m, d"), ("NDir", "m, ks"), ("NSym", "m, t"), ("NFifo", "m"), ("NDev", "m, b, x, y"), ("NFree", "")]:
    pf = ", ".join("+" + x.strip() for x in fs.split(",")) if fs else ""
    nv = f"Fs.{c}{{{fs}}}"
    s += f"    case Fs.{c}{{{pf}}}:\n"
    if c == "NFree":
        s += "      {==}\n"
    elif c == "NDir":
        s += "      match acc:\n        case M.Va{xs, hl}:\n          {==}\n"
    else:
        s += "      match acc:\n        case M.Va{+xs, +hl}:\n"
        s += f"          %Equal.sym(Nat, M.nlink(ns2, i), M.nlink(ns, i), e) : {{M.v_seen(M.hfind(hl, i), cd, {W2}, M.ekind({nv}), M.meta_of({nv}), i, p, _, xs, hl) == M.v_seen(M.hfind(hl, i), cd, {W}, M.ekind({nv}), M.meta_of({nv}), i, p, M.nlink(ns, i), xs, hl) : M.Va}}\n"
        s += f"          VSE(M.hfind(hl, i), cd, M.ekind({nv}), M.meta_of({nv}), i, p, M.nlink(ns, i), xs, hl, {WA})\n"
out.append(s)
B1 = f"FRAME(g, {SK}, cd, {PS}, {X2}, {WA}, ha)"
A = f"VEM(cd, {N}, i, {P}, acc, {WA}, e2)"
BP = f"Equal.trans(M.Va, M.vw(g, {SK}, cd, {W2}, {PS}, {X2}), M.vw(g, {SK}, cd, {W}, {PS}, {X2}), M.vw(g, {SK}, cd, {W}, {PS}, {X}), {B1}, Equal.cong(M.Va, M.Va, y => M.vw(g, {SK}, cd, {W}, {PS}, y), {X2}, {X}, {A}))"
Z2 = f"M.vw(g, {SK}, cd, {W2}, {PS}, {X2})"
Z = f"M.vw(g, {SK}, cd, {W}, {PS}, {X})"
C = f"FRAME(1n+g, rest, cd, pre, {Z2}, {WA}, hb)"
FIN = f"Equal.trans(M.Va, M.vw(1n+g, rest, cd, {W2}, pre, {Z2}), M.vw(1n+g, rest, cd, {W}, pre, {Z2}), M.vw(1n+g, rest, cd, {W}, pre, {Z}), {C}, Equal.cong(M.Va, M.Va, z => M.vw(1n+g, rest, cd, {W}, pre, z), {Z2}, {Z}, {BP}))"
G2 = f"M.vw(1n+g, rest, cd, {W2}, pre, M.vw(g, M.subkids(_), cd, {W2}, {PS}, M.vemit(cd, _, i, {P}, {W2}, acc)))"
s = f'''def FRAME(f: Nat, ks: List<&2, Fs.Kid>, +cd: Bool, +pre: String, +acc: M.Va, {WP}, h: AG(f, ks, ns, ns2)) -> {{M.vw(f, ks, cd, {W2}, pre, acc) == M.vw(f, ks, cd, {W}, pre, acc) : M.Va}}:
  match f ks:
    case g Nil{{}}:
      {{==}}
    case 0n Con{{x, rest}}:
      {{==}}
    case 1n+(+g) Con{{Fs.Kid{{+nm, +i}}, +rest}}:
      match h:
        case (e1, h1):
          match h1:
            case (e2, h2):
              match h2:
                case (ha, hb):
                  %Equal.sym(Fs.Node, {N2}, {N}, e1) : {{{G2} == M.vw(1n+g, rest, cd, {W}, pre, {Z}) : M.Va}}
                  {FIN}
'''
out.append(s)
print("\n".join(out), end="")
sys.stdout = _out
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cl8.bend"), "w").write(_buf.getvalue())
print("wrote cl8.bend")
