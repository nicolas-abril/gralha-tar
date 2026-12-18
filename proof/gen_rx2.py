# emits proof/rx2.bend: its hand-written head (rx2_head.bend.in), then the block part:
#   python3 proof/gen_rx2.py > proof/rx2.bend   (from bend2-tar-demo)
# BH: hdr.bend block's h; BN: the block as its fields in a row (checksum
# at 148); BLK: block == BN; R_<f>: hb(block, offset, length) == field f.
P = [  # (name, expr, len, hyp or None for a literal)
  ("nm", "Ustar.field(100, nm)", 100, "hN"),
  ("mo", "mo", 8, "hmo"),
  ("ui", "ui", 8, "hui"),
  ("gi", "gi", 8, "hgi"),
  ("sz", "sz", 12, "hsz"),
  ("mt", "mt", 12, "hmt"),
  ("ck", "Ustar.octal(6n, Ustar.ssum(BH(p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), 0), \"\\0 \")", 8, "DG.OLEN(6n, Ustar.ssum(BH(p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), 0), \"\\0 \")"),
  ("ty", "SCon{Chr{t}, SNil{}}", 1, "{==}"),
  ("lk", "Ustar.field(100, lk)", 100, "hL"),
  ("us", "\"ustar\"", 5, "{==}"),
  ("z0", "\"\\0\"", 1, "{==}"),
  ("v0", "\"00\"", 2, "{==}"),
  ("un", "Ustar.field(32, un)", 32, "hU"),
  ("gn", "Ustar.field(32, gn)", 32, "hG"),
  ("ma", "ma", 8, "hma"),
  ("mi", "mi", 8, "hmi"),
  ("pf", "Ustar.field(155, p)", 155, None),
  ("zz", "Ustar.field(12, \"\")", 12, None),
]
ARGS = "f, p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi"
PARAMS = "+f: Bool, +p: String, +nm: String, +mo: String, +ui: String, +gi: String, +sz: String, +mt: String, +t: U32, +lk: String, +un: String, +gn: String, +ma: String, +mi: String"
HYPS = ("+hN: {String.length(Ustar.field(100, nm)) == 100n : Nat}, +hmo: {String.length(mo) == 8n : Nat}, +hui: {String.length(ui) == 8n : Nat}, "
        "+hgi: {String.length(gi) == 8n : Nat}, +hsz: {String.length(sz) == 12n : Nat}, +hmt: {String.length(mt) == 12n : Nat}, "
        "+hL: {String.length(Ustar.field(100, lk)) == 100n : Nat}, +hU: {String.length(Ustar.field(32, un)) == 32n : Nat}, "
        "+hG: {String.length(Ustar.field(32, gn)) == 32n : Nat}, +hma: {String.length(ma) == 8n : Nat}, +hmi: {String.length(mi) == 8n : Nat}")
HARGS = "hN, hmo, hui, hgi, hsz, hmt, hL, hU, hG, hma, hmi"

def suf(i):
  # right-nested append of pieces i..
  e = P[-1][1]
  for k in range(len(P) - 2, i - 1, -1):
    e = "String.append(%s, %s)" % (P[k][1], e)
  return e

def app(a, b):
  return "String.append(%s, %s)" % (a, b)

out = []
w = out.append
w("")
w("# The block")
w("# ---------")
w("")
w("# hdr.bend block's fields before the checksum is filled")
w("def BH(+p: String, +nm: String, +mo: String, +ui: String, +gi: String, +sz: String, +mt: String, +t: U32, +lk: String, +un: String, +gn: String, +ma: String, +mi: String) -> String:")
w("  Ustar.field(100, nm) ++ mo ++ ui ++ gi ++ sz ++ mt ++ \"        \" ++ SCon{Chr{t}, Ustar.field(100, lk)} ++ \"ustar\" ++ \"\\0\" ++ \"00\" ++ Ustar.field(32, un) ++ Ustar.field(32, gn) ++ ma ++ mi ++ Ustar.field(155, p) ++ Ustar.field(12, \"\")")
w("")
w("# the block as its fields in a row")
w("def BN(" + PARAMS + ") -> String:")
w("  " + suf(0))
w("")
# SPL6
w("# a ++ (b ++ (c ++ (d ++ (e ++ (f ++ Z))))) regrouped as A ++ Z")
w("def SPL6(+a: String, +b: String, +c: String, +d: String, +e: String, +f: String, +Z: String) -> {String.append(a, String.append(b, String.append(c, String.append(d, String.append(e, String.append(f, Z)))))) == String.append(String.append(a, String.append(b, String.append(c, String.append(d, String.append(e, f))))), Z) : String}:")
w("  +E1 = String.append(e, f)")
w("  +D1 = String.append(d, E1)")
w("  +C1 = String.append(c, D1)")
w("  +B1 = String.append(b, C1)")
w("  +x1 = T1.sapp.assoc(a, B1, Z)")
w("  +x2 = Equal.cong(String, String, z => String.append(a, z), String.append(B1, Z), String.append(b, String.append(C1, Z)), T1.sapp.assoc(b, C1, Z))")
w("  +x3 = Equal.cong(String, String, z => String.append(a, String.append(b, z)), String.append(C1, Z), String.append(c, String.append(D1, Z)), T1.sapp.assoc(c, D1, Z))")
w("  +x4 = Equal.cong(String, String, z => String.append(a, String.append(b, String.append(c, z))), String.append(D1, Z), String.append(d, String.append(E1, Z)), T1.sapp.assoc(d, E1, Z))")
w("  +x5 = Equal.cong(String, String, z => String.append(a, String.append(b, String.append(c, String.append(d, z)))), String.append(E1, Z), String.append(e, String.append(f, Z)), T1.sapp.assoc(e, f, Z))")
w("  +L = String.append(String.append(a, B1), Z)")
w("  +R5 = String.append(a, String.append(b, String.append(c, String.append(d, String.append(e, String.append(f, Z))))))")
w("  +R4 = String.append(a, String.append(b, String.append(c, String.append(d, String.append(E1, Z)))))")
w("  +R3 = String.append(a, String.append(b, String.append(c, String.append(D1, Z))))")
w("  +R2 = String.append(a, String.append(b, String.append(C1, Z)))")
w("  +R1 = String.append(a, String.append(B1, Z))")
w("  Equal.sym(String, L, R5, Equal.trans(String, L, R1, R5, x1, Equal.trans(String, R1, R2, R5, x2, Equal.trans(String, R2, R3, R5, x3, Equal.trans(String, R3, R4, R5, x4, x5)))))")
w("")
w("# lengths add up")
w("def LAP(+a: String, +X: String, +La: Nat, +LX: Nat, +ha: {String.length(a) == La : Nat}, +hX: {String.length(X) == LX : Nat}) -> {String.length(String.append(a, X)) == Nat.add(La, LX) : Nat}:")
w("  Equal.trans(Nat, String.length(String.append(a, X)), Nat.add(String.length(a), String.length(X)), Nat.add(La, LX), T1.slen.app(a, X), Equal.trans(Nat, Nat.add(String.length(a), String.length(X)), Nat.add(La, String.length(X)), Nat.add(La, LX), Equal.cong(Nat, Nat, z => Nat.add(z, String.length(X)), String.length(a), La, ha), Equal.cong(Nat, Nat, z => Nat.add(La, z), String.length(X), LX, hX)))")
w("")
A = "String.append(Ustar.field(100, nm), String.append(mo, String.append(ui, String.append(gi, String.append(sz, mt)))))"
Rp = "String.append(SCon{Chr{t}, Ustar.field(100, lk)}, " + suf(9) + ")"
Z = app('"        "', Rp)
BHE = "BH(p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi)"
CK = P[6][1]
w("# the block is BN")
w("def BLK(" + PARAMS + ", " + HYPS + ") -> {Hd.block(Hd.Sp{f, p, nm}, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi) == BN(" + ARGS + ") : String}:")
w("  +A = " + A)
w("  +Rp = " + Rp)
w("  +Z = " + Z)
w("  +B = " + BHE)
w("  +hA = LAP(Ustar.field(100, nm), String.append(mo, String.append(ui, String.append(gi, String.append(sz, mt)))), 100n, 48n, hN, LAP(mo, String.append(ui, String.append(gi, String.append(sz, mt))), 8n, 40n, hmo, LAP(ui, String.append(gi, String.append(sz, mt)), 8n, 32n, hui, LAP(gi, String.append(sz, mt), 8n, 24n, hgi, LAP(sz, mt, 12n, 12n, hsz, hmt)))))")
w("  +e1 = SPL6(Ustar.field(100, nm), mo, ui, gi, sz, mt, Z)")
w("  +e2 = Equal.trans(String, Ustar.stake(148n, B), Ustar.stake(148n, String.append(A, Z)), A, Equal.cong(String, String, z => Ustar.stake(148n, z), B, String.append(A, Z), e1), STK(A, Z, 148n, hA))")
w("  +e156 = Equal.sym(Nat, Nat.add(String.length(A), 8n), 156n, Equal.cong(Nat, Nat, z => Nat.add(z, 8n), String.length(A), 148n, hA))")
w("  +e3 = Equal.trans(String, Ustar.sdrop(156n, B), Ustar.sdrop(156n, String.append(A, Z)), Rp, Equal.cong(String, String, z => Ustar.sdrop(156n, z), B, String.append(A, Z), e1), Equal.trans(String, Ustar.sdrop(156n, String.append(A, Z)), Ustar.sdrop(Nat.add(String.length(A), 8n), String.append(A, Z)), Rp, Equal.cong(Nat, String, z => Ustar.sdrop(z, String.append(A, Z)), 156n, Nat.add(String.length(A), 8n), e156), T1.sdr(A, 8n, Z)))")
w("  +CK = " + CK)
w("  %Equal.sym(String, Ustar.stake(148n, B), A, e2) : {String.append(_, String.append(CK, Ustar.sdrop(156n, B))) == BN(" + ARGS + ") : String}")
w("  %Equal.sym(String, Ustar.sdrop(156n, B), Rp, e3) : {String.append(A, String.append(CK, _)) == BN(" + ARGS + ") : String}")
w("  Equal.sym(String, BN(" + ARGS + "), String.append(A, String.append(CK, Rp)), SPL6(Ustar.field(100, nm), mo, ui, gi, sz, mt, String.append(CK, Rp)))")
w("")
# reads
def read(j):
  name, expr, ln, h = P[j]
  off = sum(p[2] for p in P[:j])
  w("# the %s field: %d bytes at %d" % (name, ln, off))
  w("def R_%s(%s, %s) -> {Tar.hb(Hd.block(Hd.Sp{f, p, nm}, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), %dn, %dn) == %s : String}:" % (name, PARAMS, HYPS, off, ln, expr))
  w("  %%Equal.sym(String, Hd.block(Hd.Sp{f, p, nm}, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), BN(%s), BLK(%s, %s)) : {Tar.hb(_, %dn, %dn) == %s : String}" % (ARGS, ARGS, HARGS, off, ln, expr))
  # chain
  terms = []
  o = off
  for i in range(j):
    terms.append((i, o))
    o -= P[i][2]
  assert o == 0
  final = "HB0(%s, %s, %dn, %s)" % (expr, suf(j + 1), ln, h)
  # build from the inside out
  proof = final
  for (i, oi) in reversed(terms):
    nxt = oi - P[i][2]
    lhs = "Tar.hb(%s, %dn, %dn)" % (suf(i), oi, ln)
    mid = "Tar.hb(%s, %dn, %dn)" % (suf(i + 1), nxt, ln)
    e = "PEEL(%s, %s, %dn, %dn, %dn, %s)" % (P[i][1], suf(i + 1), P[i][2], nxt, ln, P[i][3])
    proof = "Equal.trans(String, %s, %s, %s, %s, %s)" % (lhs, mid, expr, e, proof)
  w("  " + proof)
  w("")

for nm_ in ["mo", "ui", "gi", "sz", "mt", "lk", "un", "gn", "ma", "mi"]:
  read([p[0] for p in P].index(nm_))
import os, sys
sys.stdout.write(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rx2_head.bend.in")).read())
print("\n".join(out))
