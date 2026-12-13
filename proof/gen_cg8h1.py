#!/usr/bin/env python3
# cg8h1.bend from cg8h1.bend.in: the run's parameter lists (@..@ macros).
# usage: python3 proof/gen_cg8h1.py > proof/cg8h1.bend
import os, sys

C0 = "CE19.C0(level, threads)"
D = f"U32.to_nat(Tar.cfg_depth({C0}))"
L0 = "CE19.L0(level, threads)"
L1 = "CG5C.L1(level, threads)"

def bl(L):
    return f"{{Nat.is_lt(Nat.add(16n, U32.to_nat({L})), Lk.Bd({D})) == True{{}} : Bool}}"

# the run's constants: (name, type) -- all kept (+)
H = [
  ("B40", "Nat"), ("B64", "Nat"),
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
  ("hd", f"{{Nat.is_lt({D}, 32n) == True{{}} : Bool}}"),
  ("h2", f"{{Nat.is_lt(2n+{D}, 32n) == True{{}} : Bool}}"),
  ("hcap", f"{{Tar.cfg_cap({C0}) == U32.shln(1, {D}) : U32}}"),
  ("hBL0", bl(L0)), ("hBL1", bl(L1)),
  ("hl", f"{{Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat({L1})) == True{{}} : Bool}}"),
  ("hD", f"{{Nat.is_lt(12n, {D}) == True{{}} : Bool}}"),
  ("h30", f"{{Nat.is_lt({D}, 30n) == True{{}} : Bool}}"),
]

M = {
  "@C0@": C0, "@D@": D, "@L0@": L0, "@L1@": L1,
  "@WP@": "+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat",
  "@WA@": "w, roots0, level, threads, U",
  "@T@": "CG6.SDZ(ds, w, roots0, level, threads)",
  "@T1@": "CG6.SDZ(Con{0n, ds}, w, roots0, level, threads)",
  "@B0@": "CG3F.K(CG3.nb(Tar.Bx{0, 0, 0, U64.zero(), False{}, CG5C.Cz(level, threads)}))",
  "@HP@": ", ".join(f"+{n}: {t}" for n, t in H),
  "@HA@": ", ".join(n for n, _ in H),
  "@BLT@": bl("L"),
}

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "cg8h1.bend.in")).read()
for k in sorted(M, key=len, reverse=True):
    src = src.replace(k, M[k])
sys.stdout.write(src)
