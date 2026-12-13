# tar_entries: the archive's members as the list half reads them (ms_ok,
# bridge-entries 2's mok_m, agreed with bridge-real 12 / bridge-list): per
# member rx0's mok of its header, the data its header's size, a kind
# 48..54 whose size is 0 unless 48, a path whose components are not empty
# and hold no ".." / NUL (x_pick: such a member is skipped), a path that
# is str_ok (bytes, no NUL: it reads back whole) and data that are bytes
# (tar t masks the window to bytes). msok over a
# list; MSAPP grows it by one member (TIE's growth at an emission); MSN:
# the empty archive. MSAPPL: tarb's length over mapp.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./rx0.bend as RX0
import ../fsm.bend as M
import ../../bend2-libs/byte-words/lists.bend as BL

def kok(+k: U32, +s: U64.U64) -> Bool:
  Bool.and(Bool.and(U32.is_le(48, k), U32.is_le(k, 54)), Bool.or(U32.is_eq(k, 48), U64.is_zero(s)))

def mokm(mm: CE1.Mm) -> Bool:
  match mm:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          Bool.and(RX0.mok(Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}),
            Bool.and(Nat.is_eq(Pk.lenn(d), U64.to_nat(sz)),
              Bool.and(kok(k, sz),
                Bool.and(Bool.not(Tar.lnil(Tar.comps(path))),
                  Bool.and(Bool.not(Tar.has_dd(Tar.comps(path))),
                    Bool.and(M.str_ok(path), BL.bytes_ok(d)))))))

def msok(ms: List<&2, CE1.Mm>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{m, t}:
      Bool.and(mokm(m), msok(t))

def MSN() -> {msok([]) == True{} : Bool}:
  {==}

def MSAPP(ms: List<&2, CE1.Mm>, +mm: CE1.Mm, +h1: {msok(ms) == True{} : Bool}, +h2: {mokm(mm) == True{} : Bool}) -> {msok(CE2.mapp(ms, [mm])) == True{} : Bool}:
  match ms:
    case Nil{}:
      Equal.cong(Bool, Bool, b => Bool.and(b, True{}), mokm(mm), True{}, h2)
    case Con{+m, +t}:
      +ha = Arr.BP.and.l(mokm(m), msok(t), h1)
      +ih = MSAPP(t, mm, Arr.BP.and.r(mokm(m), msok(t), h1), h2)
      Equal.trans(Bool, Bool.and(mokm(m), msok(CE2.mapp(t, [mm]))), Bool.and(True{}, msok(CE2.mapp(t, [mm]))), True{},
        Equal.cong(Bool, Bool, b => Bool.and(b, msok(CE2.mapp(t, [mm]))), mokm(m), True{}, ha), ih)
