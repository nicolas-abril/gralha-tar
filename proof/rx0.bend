# bridge XMETA, layer 0: what tar x reads back of a member's metadata.
# The writer (hdr.bend's head) puts a member's fields in its ustar header
# and, when one is needed, in pax records before it; the reader (core's
# x_meta) builds the member's Mh from the header's fields under its
# group's records. rdm(h, ..) is what it gets back: every field of h,
# the mode's 12 bits, device numbers only for devices, and the
# nanoseconds only when the writer wrote a pax header anyway (M.needm,
# which is the writer's own condition: NEEDM_EQ). The member's name,
# size and kind are the walk's (the libs' read_head reads them).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64

# the member's metadata as tar x reads it back
def rdm(h: Hd.Mh, +name: String, +size: U64.U64, +kind: U32) -> Hd.Mh:
  match h:
    case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +dv = Hd.is_dev(k)
      Hd.Mh{name, Tar.x_kind(kind), (mode .&. 4095 : U32), uid, gid, size, mtime, Hd.pick(M.needm(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}), ns, 0), uname, gname, link, Hd.pick(dv, maj, 0), Hd.pick(dv, min, 0)}

# a string of at most 65536 bytes
def short(s: String) -> Bool:
  Nat.is_lt(String.length(s), 65537n)

# what the read back needs: names of bytes 1..255 (a NUL would cut a
# header field), at most 65536 bytes each (tar c checks it), nanoseconds
# below 10^9, the mode's 12 bits only (the model's meta_ok form)
def mok(h: Hd.Mh) -> Bool:
  match h:
    case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      Bool.and(Bool.and(Bool.and(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))), Bool.and(Bool.and(short(path), short(link)), Bool.and(short(uname), short(gname)))), U32.is_eq(U32.and(mode, 4095), mode))

# the member header's offset in its group (0 when it has no pax header)
def hd_d(+h: Hd.Mh) -> U32:
  (Hd.slen(Hd.head(h)) - 512 : U32)

# recs_v with its pax condition (`need`) a parameter
def recs_n(h: Hd.Mh, +need: Bool) -> String:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +pp = Hd.path_pax(path)
      +lp = Hd.link_pax(link)
      +dv = Hd.is_dev(kind)
      +dmaj = dv && U32.is_le(262144, maj)
      +dmin = dv && U32.is_le(262144, min)
      Hd.pick_s(pp, Hd.rec("path", path), "") ++ Hd.pick_s(lp, Hd.rec("linkpath", link), "") ++ Hd.pick_s(U32.is_le(262144, gid), Hd.rec("gid", Ustar.dec(gid, "")), "") ++ Hd.pick_s(Hd.name_pax(gname), Hd.rec("gname", gname), "") ++ Hd.pick_s(U32.is_le(262144, uid), Hd.rec("uid", Ustar.dec(uid, "")), "") ++ Hd.pick_s(Hd.name_pax(uname), Hd.rec("uname", uname), "") ++ Hd.pick_s(dmaj, Hd.rec("SCHILY.devmajor", Ustar.dec(maj, "")), "") ++ Hd.pick_s(dmin, Hd.rec("SCHILY.devminor", Ustar.dec(min, "")), "") ++ Hd.pick_s(need && (Hd.mt_out(mtime) || Bool.not(U32.is_eq(ns, 0))), Hd.rec("mtime", Hd.dec_s(mtime) ++ Hd.frac(ns)), "") ++ Hd.pick_s(Hd.size_big(size), Hd.rec("size", Ustar.dec64(size)), "")

# the writer's pax condition is M.needm
def NEEDM_EQ(h: Hd.Mh) -> {Hd.recs_v(h) == recs_n(h, M.needm(h)) : String}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      {==}
