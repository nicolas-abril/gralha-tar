# The command line's names as UTF-8 bytes, and a byte-order sort of names.
# The header formatting itself (Mh, head, the pax records: bsdtar's
# headers, byte for byte) lives in ../bend2-libs/ustar/hdr.bend, which the
# ustar laws are stated over; import that file as Hd and this one as Hs.
import Base
import ../bend2-libs/ustar/ustar.bend as Ustar
# UTF-8 and sorting
# -----------------

# a string of code points (the command line's) as UTF-8 bytes
# c's UTF-8 bytes in front of tail (one, two, three bytes, else four)
def u8c(b1: Bool, b2: Bool, b3: Bool, +c: U32, tail: String) -> String:
  match b1, b2, b3:
    case True{}, x, y:
      SCon{Chr{c}, tail}
    case False{}, True{}, y:
      SCon{Chr{(192 + c / 64 : U32)}, SCon{Chr{(128 + c % 64 : U32)}, tail}}
    case False{}, False{}, True{}:
      SCon{Chr{(224 + c / 4096 : U32)}, SCon{Chr{(128 + c / 64 % 64 : U32)}, SCon{Chr{(128 + c % 64 : U32)}, tail}}}
    case False{}, False{}, False{}:
      SCon{Chr{(240 + c / 262144 : U32)}, SCon{Chr{(128 + c / 4096 % 64 : U32)}, SCon{Chr{(128 + c / 64 % 64 : U32)}, SCon{Chr{(128 + c % 64 : U32)}, tail}}}}

# a string of code points (the command line's) as UTF-8 bytes
def utf8(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{c}, t}:
      +cc = c
      u8c(U32.is_lt(cc, 128), U32.is_lt(cc, 2048), U32.is_lt(cc, 65536), cc, utf8(t))

# a < b, bytes compared unsigned, a prefix first: walked while the heads
# tie (eq says whether they do)
def slt_go(a: String, b: String, eq: Bool) -> Bool:
  match a, b, eq:
    case SNil{}, SNil{}, e:
      False{}
    case SNil{}, SCon{h, t}, e:
      True{}
    case SCon{h, t}, SNil{}, e:
      False{}
    case SCon{h, s}, SCon{k, t}, True{}:
      +s2 = s
      +t2 = t
      slt_go(s2, t2, U32.is_eq(Ustar.head(s2), Ustar.head(t2)))
    case SCon{Chr{x}, s}, SCon{Chr{y}, t}, False{}:
      U32.is_lt(x, y)

def slt(+a: String, +b: String) -> Bool:
  slt_go(a, b, U32.is_eq(Ustar.head(a), Ustar.head(b)))

# two sorted lists merged
def hd(l: List<&2, String>) -> String:
  match l:
    case Nil{}:
      ""
    case Con{h, t}:
      h

# (lt: b's head before a's)
def merge(a: List<&2, String>, b: List<&2, String>, lt: Bool) -> List<&2, String>:
  match a, b, lt:
    case Nil{}, r, c:
      r
    case r, Nil{}, c:
      r
    case Con{x, s}, Con{y, t}, True{}:
      +xx = x
      +t2 = t
      y <> merge(xx <> s, t2, slt(hd(t2), xx))
    case Con{x, s}, Con{y, t}, False{}:
      +yy = y
      +s2 = s
      x <> merge(s2, yy <> t, slt(yy, hd(s2)))

# each name its own run
def runs(xs: List<String>) -> List<&2, List<&2, String>>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      [h] <> runs(t)

# runs merged pairwise
def pairs(rs: List<&2, List<&2, String>>) -> List<&2, List<&2, String>>:
  match rs:
    case Con{a, Con{b, t}}:
      +aa = a
      +bb = b
      merge(aa, bb, slt(hd(bb), hd(aa))) <> pairs(t)
    case r:
      r

# until one run is left (fuel: halvings, 32 suffice)
def msort_go(fuel: Nat, rs: List<&2, List<&2, String>>) -> List<&2, String>:
  match fuel, rs:
    case k, Nil{}:
      []
    case k, Con{a, Nil{}}:
      a
    case 0n, Con{a, t}:
      a
    case 1n+p, r:
      msort_go(p, pairs(r))

# names sorted by their bytes
def sort(xs: List<String>) -> List<&2, String>:
  msort_go(40n, runs(xs))
