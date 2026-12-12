# tar_entries: the archive as a function of the members tar c wrote
# (ce1's Mm). mmb(mm): its head (Hd.head: the pax 'x' header and records
# when needed, then the ustar header), its data, the data's padding to 512.
# tarb(ms): the members' bytes in order; plain(ms, z): then z zero bytes
# (tar c to stdout: z = 1024 + blocking to 10240; gzip'd: the payload is
# plain(ms, 1024)). rdall(ms): what tar t lists, one rd per member.
# RDALL_APP / RDREV: rdall over app and over reverse.go (the create scan
# keeps its entries newest first, as M's Va does).
import Base
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ./ce1.bend as C1
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64

def mmb(mm: C1.Mm) -> List<&2, U32>:
  match mm:
    case C1.Mm{h, d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          BL.app(BL.str_bytes(Hd.head(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min})), BL.app(d, BL.zeros(U32.to_nat(Ustar.padding(sz)))))

def tarb(ms: List<&2, C1.Mm>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      []
    case Con{m, t}:
      BL.app(mmb(m), tarb(t))

def plain(ms: List<&2, C1.Mm>, z: Nat) -> List<&2, U32>:
  BL.app(tarb(ms), BL.zeros(z))

def rdall(ms: List<&2, C1.Mm>) -> List<&2, Fs.Xe>:
  match ms:
    case Nil{}:
      []
    case Con{m, t}:
      C1.rd(m) <> rdall(t)

def mapp(xs: List<&2, C1.Mm>, ys: List<&2, C1.Mm>) -> List<&2, C1.Mm>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      h <> mapp(t, ys)

def RDALL_APP(xs: List<&2, C1.Mm>, +ys: List<&2, C1.Mm>) -> {rdall(mapp(xs, ys)) == List.append(&2, Fs.Xe, rdall(xs), rdall(ys)) : List<&2, Fs.Xe>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, Fs.Xe>, List<&2, Fs.Xe>, z => C1.rd(h) <> z, rdall(mapp(t, ys)), List.append(&2, Fs.Xe, rdall(t), rdall(ys)), RDALL_APP(t, ys))

def RDREV(xs: List<&2, C1.Mm>, +acc: List<&2, C1.Mm>) -> {rdall(List.reverse.go(&2, C1.Mm, xs, acc)) == List.reverse.go(&2, Fs.Xe, rdall(xs), rdall(acc)) : List<&2, Fs.Xe>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      RDREV(t, h <> acc)
