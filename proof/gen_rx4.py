# emits proof/rx4.bend: python3 proof/gen_rx4.py > proof/rx4.bend (from bend2-tar-demo)
ARGS = "f, p, nm, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi"
PARAMS = "+mo: String, +ui: String, +gi: String, +sz: String, +mt: String, +t: U32, +lk: String, +un: String, +gn: String, +ma: String, +mi: String"
HYPS = ("+hmo: {String.length(mo) == 8n : Nat}, +hui: {String.length(ui) == 8n : Nat}, "
        "+hgi: {String.length(gi) == 8n : Nat}, +hsz: {String.length(sz) == 12n : Nat}, +hmt: {String.length(mt) == 12n : Nat}, "
        "+hma: {String.length(ma) == 8n : Nat}, +hmi: {String.length(mi) == 8n : Nat}")
HARGS = "R3.FL100(nm), hmo, hui, hgi, hsz, hmt, R3.FL100(lk), R3.FL32(un), R3.FL32(gn), hma, hmi"
B = "Hd.block(Hd.Sp{f, p, nm}, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi)"
F = [  # (x_mh's field expression with H for the hb, offset, len, R lemma, piece)
  ("mo", "100n", "8n", "mo"),
  ("ui", "108n", "8n", "ui"),
  ("gi", "116n", "8n", "gi"),
  ("mt", "136n", "12n", "mt"),
  ("un", "265n", "32n", "Ustar.field(32, un)"),
  ("gn", "297n", "32n", "Ustar.field(32, gn)"),
  ("lk", "157n", "100n", "Ustar.field(100, lk)"),
  ("ma", "329n", "8n", "ma"),
  ("mi", "337n", "8n", "mi"),
]
def mh(vals):
  v = dict(vals)
  return ("Hd.Mh{name, Tar.x_kind(kind), (U64.low(Tar.num(%s)) .&. 4095 : U32), U64.low(Tar.num(%s)), U64.low(Tar.num(%s)), size, Tar.num(%s), 0, Tar.cstrf(%s), Tar.cstrf(%s), Tar.cstrf(%s), U64.low(Tar.num(%s)), U64.low(Tar.num(%s))}"
          % (v["mo"], v["ui"], v["gi"], v["mt"], v["un"], v["gn"], v["lk"], v["ma"], v["mi"]))
out = []
w = out.append
w(open("proof/rx4_head.bend.in").read().rstrip("\n"))
w("")
w("# x_mh of a block: its fields read")
w("def XMB(sp: Hd.Sp, %s, %s, +name: String, +size: U64.U64, +kind: U32) -> {Tar.x_mh(Hd.block(sp, mo, ui, gi, sz, mt, t, lk, un, gn, ma, mi), name, size, kind) == %s : Hd.Mh}:" % (PARAMS, HYPS, mh([(k, pc) for (k, o, l, pc) in F])))
w("  match sp:")
w("    case Hd.Sp{+f, +p, +nm}:")
cur = [(k, "Tar.hb(%s, %s, %s)" % (B, o, l)) for (k, o, l, pc) in F]
done = [(k, pc) for (k, o, l, pc) in F]
for i, (k, o, l, pc) in enumerate(F):
  # motive: fields before i already pieces, field i is _, after i still hb
  vals = [(kk, done[j][1] if j < i else ("_" if j == i else cur[j][1])) for j, (kk, _) in enumerate(cur)]
  w("      %%Equal.sym(String, Tar.hb(%s, %s, %s), %s, R2.R_%s(%s, %s)) : {%s == %s : Hd.Mh}" % (B, o, l, pc, k, ARGS, HARGS, mh(vals), mh(done)))
w("      {==}")
w("")
print("\n".join(out))
print('''# x_mh of a member's own header: h's fields as num and cstrf read them
def XH(h: Hd.Mh, +name: String, +size: U64.U64, +kind: U32) -> Hd.Mh:
  match h:
    case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = Hd.is_dev(k)
      Hd.Mh{name, Tar.x_kind(kind), (U64.low(Tar.num(Hd.f_id(mode))) .&. 4095 : U32), U64.low(Tar.num(Hd.f_id(uid))), U64.low(Tar.num(Hd.f_id(gid))), size, Tar.num(Hd.f_mtime(mtime)), 0, Tar.cstrf(Ustar.field(32, uname)), Tar.cstrf(Ustar.field(32, gname)), Tar.cstrf(Ustar.field(100, Hd.link_field(k, link))), U64.low(Tar.num(Hd.pick_s(dv, Hd.f_id(maj), Hd.zdev()))), U64.low(Tar.num(Hd.pick_s(dv, Hd.f_id(min), Hd.zdev())))}

def XMH(h: Hd.Mh, +name: String, +size: U64.U64, +kind: U32) -> {Tar.x_mh(Hd.m_block(h), name, size, kind) == XH(h, name, size, kind) : Hd.Mh}:
  match h:
    case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = Hd.is_dev(k)
      XMB(Hd.split(Hd.m_name(Hd.path_pax(path), path)), Hd.f_id(mode), Hd.f_id(uid), Hd.f_id(gid), Hd.f_size(sz), Hd.f_mtime(mtime), k, Hd.link_field(k, link), uname, gname, Hd.pick_s(dv, Hd.f_id(maj), Hd.zdev()), Hd.pick_s(dv, Hd.f_id(min), Hd.zdev()), FIDL(mode), FIDL(uid), FIDL(gid), FSZL(sz), FMTL(mtime), DVL(dv, maj), DVL(dv, min), name, size, kind)
''')
