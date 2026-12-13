# emits proof/rx6.bend: python3 proof/gen_rx6.py > proof/rx6.bend (from bend2-tar-demo)
# rx6_head.bend.in (strings, field lengths), then R_ty (the type byte at
# 156, as rx2's R_<f>), BLEN (a block is 512 bytes), and the 'x' and
# member blocks' facts.
P = [  # (name, expr, len, hyp)
  ("nm", "Ustar.field(100, nm)", 100, "hN"),
  ("mo", "mo", 8, "hmo"),
  ("ui", "ui", 8, "hui"),
  ("gi", "gi", 8, "hgi"),
  ("sz", "sz", 12, "hsz"),
  ("mt", "mt", 12, "hmt"),
  ("ck", "Ustar.octal(6n, Ustar.ssum(R2.BH(p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), 0), \"\\0 \")", 8, "DG.OLEN(6n, Ustar.ssum(R2.BH(p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), 0), \"\\0 \")"),
  ("ty", "SCon{Chr{t}, SNil{}}", 1, "{==}"),
  ("lk", "Ustar.field(100, lk)", 100, "hL"),
  ("us", "\"ustar\"", 5, "{==}"),
  ("z0", "\"\\0\"", 1, "{==}"),
  ("v0", "\"00\"", 2, "{==}"),
  ("un", "Ustar.field(32, un)", 32, "hU"),
  ("gn", "Ustar.field(32, gn)", 32, "hG"),
  ("ma", "ma", 8, "hma"),
  ("mi", "mi", 8, "hmi"),
  ("pf", "Ustar.field(155, p)", 155, "FL155(p)"),
  ("zz", "Ustar.field(12, \"\")", 12, "{==}"),
]
ARGS = "f, p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi"
PARAMS = "+f: Bool, +p: String, +nm: String, +mo: String, +ui: String, +gi: String, +sz: String, +mt: String, +t: U32, +lk: String, +un: String, +gn: String, +ma: String, +mi: String"
HYPS = ("+hN: {String.length(Ustar.field(100, nm)) == 100n : Nat}, +hmo: {String.length(mo) == 8n : Nat}, +hui: {String.length(ui) == 8n : Nat}, "
        "+hgi: {String.length(gi) == 8n : Nat}, +hsz: {String.length(sz) == 12n : Nat}, +hmt: {String.length(mt) == 12n : Nat}, "
        "+hL: {String.length(Ustar.field(100, lk)) == 100n : Nat}, +hU: {String.length(Ustar.field(32, un)) == 32n : Nat}, "
        "+hG: {String.length(Ustar.field(32, gn)) == 32n : Nat}, +hma: {String.length(ma) == 8n : Nat}, +hmi: {String.length(mi) == 8n : Nat}")
HARGS = "hN, hmo, hui, hgi, hsz, hmt, hL, hU, hG, hma, hmi"
SPARAMS = "+mo: String, +ui: String, +gi: String, +sz: String, +mt: String, +t: U32, +lk: String, +un: String, +gn: String, +ma: String, +mi: String"
SHYPS = ("+hmo: {String.length(mo) == 8n : Nat}, +hui: {String.length(ui) == 8n : Nat}, "
         "+hgi: {String.length(gi) == 8n : Nat}, +hsz: {String.length(sz) == 12n : Nat}, +hmt: {String.length(mt) == 12n : Nat}, "
         "+hma: {String.length(ma) == 8n : Nat}, +hmi: {String.length(mi) == 8n : Nat}")
SHARGS = "R3.FL100(nm), hmo, hui, hgi, hsz, hmt, R3.FL100(lk), R3.FL32(un), R3.FL32(gn), hma, hmi"
SA = "mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi"
SH = "hmo, hui, hgi, hsz, hmt, hma, hmi"
BLK = "Hd.block(Hd.Sp{f, p, nm}, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi)"

def suf(i):
  e = P[-1][1]
  for k in range(len(P) - 2, i - 1, -1):
    e = "String.append(%s, %s)" % (P[k][1], e)
  return e

out = []
w = out.append
w(open("proof/rx6_head.bend.in").read().rstrip("\n"))
w("")
w("# Blocks")
w("# ------")
w("")
# R_ty
j = 7
name, expr, ln, h = P[j]
off = sum(p[2] for p in P[:j])
w("# the type byte: 1 byte at %d" % off)
w("def R_ty(%s, %s) -> {Tar.hb(%s, %dn, %dn) == %s : String}:" % (PARAMS, HYPS, BLK, off, ln, expr))
w("  %%Equal.sym(String, %s, R2.BN(%s), R2.BLK(%s, %s)) : {Tar.hb(_, %dn, %dn) == %s : String}" % (BLK, ARGS, ARGS, HARGS, off, ln, expr))
terms = []
o = off
for i in range(j):
  terms.append((i, o))
  o -= P[i][2]
assert o == 0
proof = "R2.HB0(%s, %s, %dn, %s)" % (expr, suf(j + 1), ln, h)
for (i, oi) in reversed(terms):
  nxt = oi - P[i][2]
  lhs = "Tar.hb(%s, %dn, %dn)" % (suf(i), oi, ln)
  mid = "Tar.hb(%s, %dn, %dn)" % (suf(i + 1), nxt, ln)
  e = "R2.PEEL(%s, %s, %dn, %dn, %dn, %s)" % (P[i][1], suf(i + 1), P[i][2], nxt, ln, P[i][3])
  proof = "Equal.trans(String, %s, %s, %s, %s, %s)" % (lhs, mid, expr, e, proof)
w("  " + proof)
w("")
# BLEN
w("# a block is 512 bytes")
w("def BLEN(%s, %s) -> {String.length(%s) == 512n : Nat}:" % (PARAMS, HYPS, BLK))
w("  %%Equal.sym(String, %s, R2.BN(%s), R2.BLK(%s, %s)) : {String.length(_) == 512n : Nat}" % (BLK, ARGS, ARGS, HARGS))
n = len(P)
acc = "R2.LAP(%s, %s, %dn, %dn, %s, %s)" % (P[n - 2][1], P[n - 1][1], P[n - 2][2], P[n - 1][2], P[n - 2][3], P[n - 1][3])
tot = P[n - 2][2] + P[n - 1][2]
for k in range(n - 3, -1, -1):
  acc = "R2.LAP(%s, %s, %dn, %dn, %s, %s)" % (P[k][1], suf(k + 1), P[k][2], tot, P[k][3], acc)
  tot += P[k][2]
assert tot == 512
w("  " + acc)
w("")
# Sp-matching wrappers
def spw(nm_, concl, call):
  w("def %s(sp: Hd.Sp, %s, %s) -> {%s}:" % (nm_, SPARAMS, SHYPS, concl.replace("BLKSP", "Hd.block(sp, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi)")))
  w("  match sp:")
  w("    case Hd.Sp{+f, +p, +nm}:")
  w("      %s(%s, %s)" % (call, ARGS, SHARGS))
  w("")
spw("BLENs", "String.length(BLKSP) == 512n : Nat", "BLEN")
spw("R_tys", "Tar.hb(BLKSP, 156n, 1n) == SCon{Chr{t}, SNil{}} : String", "R_ty")
spw("R_szs", "Tar.hb(BLKSP, 124n, 12n) == sz : String", "R2.R_sz")
MH = "Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}"
XA = ("Hd.x_split(Hd.pax_name(path)), Hd.f_id_strict((mode .&. 511 : U32)), Hd.f_id_strict(Hd.pick(U32.is_lt(uid, 262144), uid, 262143)), "
      "Hd.f_id_strict(Hd.pick(U32.is_lt(gid, 262144), gid, 262143)), Ustar.digs(11n, U64.from_u32(Hd.slen(r)), 8, \" \"), Hd.f_mtime_strict(mtime), 120, \"\", uname, gname, Hd.zdev(), Hd.zdev()")
XH = ("FISL((mode .&. 511 : U32)), FISL(Hd.pick(U32.is_lt(uid, 262144), uid, 262143)), FISL(Hd.pick(U32.is_lt(gid, 262144), gid, 262143)), "
      "DG.DLEN(11n, U64.from_u32(Hd.slen(r)), 8, \" \"), FMSL(mtime), {==}, {==}")
def xw(nm_, concl, call):
  w("def %s(h: Hd.Mh, +r: String) -> {%s}:" % (nm_, concl))
  w("  match h:")
  w("    case %s:" % MH)
  w("      %s(%s, %s)" % (call, XA, XH))
  w("")
w("# the 'x' header block")
xw("XBL", "String.length(Hd.x_block(h, r)) == 512n : Nat", "BLENs")
xw("XTY", "Tar.hb(Hd.x_block(h, r), 156n, 1n) == SCon{Chr{120}, SNil{}} : String", "R_tys")
xw("XSZ", "Tar.hb(Hd.x_block(h, r), 124n, 12n) == Ustar.digs(11n, U64.from_u32(Hd.slen(r)), 8, \" \") : String", "R_szs")
w("# its size field reads the records' byte count")
w("def XSZN(+h: Hd.Mh, +r: String) -> {U64.low(Tar.num(Tar.hb(Hd.x_block(h, r), 124n, 12n))) == Hd.slen(r) : U32}:")
w("  +D = Ustar.digs(11n, U64.from_u32(Hd.slen(r)), 8, \" \")")
w("  +e1 = Equal.cong(String, U32, z => U64.low(Tar.num(z)), Tar.hb(Hd.x_block(h, r), 124n, 12n), D, XSZ(h, r))")
w("  +e2 = Equal.cong(U64.U64, U32, z => U64.low(z), Tar.num(D), U64.from_u32(Hd.slen(r)), R1.DIG11(U64.from_u32(Hd.slen(r)), {==}))")
w("  Equal.trans(U32, U64.low(Tar.num(Tar.hb(Hd.x_block(h, r), 124n, 12n))), U64.low(Tar.num(D)), Hd.slen(r), e1, e2)")
w("")
w("# the member's block")
w("def MBL(h: Hd.Mh) -> {String.length(Hd.m_block(h)) == 512n : Nat}:")
w("  match h:")
w("    case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:")
w("      +dv = Hd.is_dev(k)")
w("      BLENs(Hd.split(Hd.m_name(Hd.path_pax(path), path)), Hd.f_id(mode), Hd.f_id(uid), Hd.f_id(gid), Hd.f_size(sz), Hd.f_mtime(mtime), k, Hd.link_field(k, link), uname, gname, Hd.pick_s(dv, Hd.f_id(maj), Hd.zdev()), Hd.pick_s(dv, Hd.f_id(min), Hd.zdev()), R4.FIDL(mode), R4.FIDL(uid), R4.FIDL(gid), R4.FSZL(sz), R4.FMTL(mtime), R4.DVL(dv, maj), R4.DVL(dv, min))")
print("\n".join(out))
