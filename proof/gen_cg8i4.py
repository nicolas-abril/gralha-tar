#!/usr/bin/env python3
# python3 proof/gen_cg8i4.py [cg8i5] > proof/cg8i4.bend (cg8i5.bend)   (bridge-gzo 28)
# cg8i4.bend.in (or cg8i5.bend.in) with its parameter-list macros expanded.
import os, sys

C0 = "CE19.C0(level, threads)"
D0 = f"U32.to_nat(Tar.cfg_depth({C0}))"
L0 = "CE19.L0(level, threads)"
L1 = "CG5C.L1(level, threads)"

def bl(L):
    return f"{{Nat.is_lt(Nat.add(16n, U32.to_nat({L})), Lk.Bd({D0})) == True{{}} : Bool}}"

# ZSTPT's hypotheses after B64 (cg8i0 order)
H = [
  ("eU", "{U64.up(32n, 1n) == U : Nat}"), ("eB", "{U64.up(64n, 1n) == B64 : Nat}"), ("e40", "{U64.up(40n, 1n) == B40 : Nat}"),
  ("hsm", "{Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool}"),
  ("hnl", "{Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool}"),
  ("hnlen", "{Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool}"),
  ("hsz", "{Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool}"),
  ("hno", "{M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}"),
  ("hcd", "{M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool}"),
  ("hkb", "{C7.kbr(roots0, w, B40) == True{} : Bool}"),
  ("Cn", "Nat"), ("eCn", "{U64.to_nat(Tar.arch_cap()) == Cn : Nat}"),
  ("hok", "{Wo.create_ok(w, roots0) == True{} : Bool}"),
  ("N", "Nat"), ("eN", "{1n+Lk.Bd(14n) == N : Nat}"),
  ("hr", "{M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool}"),
  ("hids", "{M.ids_ok(w) == True{} : Bool}"),
  ("hd", f"{{Nat.is_lt({D0}, 32n) == True{{}} : Bool}}"),
  ("h2", f"{{Nat.is_lt(2n+{D0}, 32n) == True{{}} : Bool}}"),
  ("hcap", f"{{Tar.cfg_cap({C0}) == U32.shln(1, {D0}) : U32}}"),
  ("hBL0", bl(L0)), ("hBL1", bl(L1)),
  ("hl", f"{{Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat({L1})) == True{{}} : Bool}}"),
  ("hD", f"{{Nat.is_lt(12n, {D0}) == True{{}} : Bool}}"),
  ("h30", f"{{Nat.is_lt({D0}, 30n) == True{{}} : Bool}}"),
]
WH = H[:H.index(("hok", "{Wo.create_ok(w, roots0) == True{} : Bool}")) + 1]

DD = 'U32.to_nat(Tar.cfg_depth(C))'
MWO = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'
MWV = 'Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log}'
MW1 = 'Tar.Mw{Tar.OqM{}, ps, inp, out1, th, tr, ms, log}'
MT1 = 'Tar.Mt{st1, Tar.Mr{a1, %s, False{}}}' % MW1
FH = ('+hd: {Nat.is_lt(%s, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+%s, 32n) == True{} : Bool}, '
      '+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(%s)) == True{} : Bool}') % (DD, DD, DD)
OP = ('+out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, '
      '+T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat')
M = [
  ('@CTXA@', 'ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L'),
  ('@CTX@', '+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, '
            '+ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32'),
  ('@FRMA@', 'T0, w0, B, U'),
  ('@FRM@', '+T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat'),
  ('@FHA@', 'hd, h2, hBL'),
  ('@FH@', FH),
  ('@ZP@', OP + ', +B40: Nat, +B64: Nat, +eUA: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, ' + FH),
  ('@ZA@', 'out, vo, w, roots0, C, L, T0, w0, B, U, B40, B64, eUA, hd, h2, hBL'),
  ('@OP@', OP),
  ('@OA@', 'out, vo, w, roots0, C, L, T0, w0, B, U'),
  ('@P1A@', 'st1, a1, ps, inp, out1, th, tr, ms, log, T, e1'),
  ('@P1@', 'st1: Tar.St, a1: Tar.Ans, +ps: M.Ps, +inp: List<&2, U32>, +out1: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, '
           '+ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, -T: Tar.Mt, +e1: {T == @MT1@ : Tar.Mt}'),
  ('@ER@', '+er: {Tar.Mr{a1, @MW1@, False{}} == CG4.vmr(Tar.Mr{a1, @MW1@, False{}}, out) : Tar.Mr}'),
  ('@OM1@', 'om: CE9.OM(w, roots0, C, @DD@, L, CG4.imt(@MT1@, vo))'),
  ('@J1@', 'j: C8.J(w, roots0, U, B40, B64, st1, a1, @MW1@)'),
  ('@LF@', 'lf: LFT(w, roots0, C, L, T0, w0, B, U, B40, B64)'),
  ('@WH@', ', '.join(f'+{n}: {t}' for n, t in WH)),
  ('@HPI@', '\n'.join(f'  @{n}: {t} ->' for n, t in H)),
  ('@HL@', ' => '.join(n for n, _ in H)),
  ('@HA@', ', '.join(n for n, _ in H)),
  ('@HP@', ', '.join(f'+{n}: {t}' for n, t in H)),
  ('@MT1@', MT1), ('@MW1@', MW1), ('@MWO@', MWO), ('@MWV@', MWV), ('@DD@', DD), ('@C0@', C0),
]

here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, (sys.argv[1] if len(sys.argv) > 1 else 'cg8i4') + '.bend.in')).read()
for k, v in M:
    src = src.replace(k, v)
print(src, end='')
