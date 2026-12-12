# bridge-cli, layer 4 (end): hr. A valid UTF-8 name of at most 65536 bytes
# typed (Tar.u8text: fuel = its U32 length + 1) and encoded again is itself
# (U8T: cl4s.MAIN at the name's length); the typed roots' bytes are the
# roots (HR, from world.bend's u8_all).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../hdr.bend as Hs
import ../world.bend as Wo
import ../../bend2-libs/ustar/ustar.bend as Us
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./rx5.bend as R5
import ./cl4s.bend as S

def FL(s: String) -> {Tar.fits(String.length(s), s) == True{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      FL(t)

def FLEN(n: Nat, s: String, h: {Tar.fits(n, s) == True{} : Bool}) -> {Nat.is_lt(String.length(s), 1n+n) == True{} : Bool}:
  match n s:
    case k SNil{}:
      {==}
    case 0n SCon{x, t}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(String.length(SCon{x, t}), 1n) == True{} : Bool}, h)
    case 1n+m SCon{x, t}:
      FLEN(m, t, h)

def U8T(+s: String, +ho: {Hd.utf8_ok(s) == True{} : Bool}, hf: {Tar.fits(65536n, s) == True{} : Bool}) -> {Hs.utf8(Tar.u8text(s)) == s : String}:
  +L = String.length(s)
  +hl = FLEN(65536n, s, hf)
  +hb = Arr.BP.lt.trans(1n+L, Lk.Bd(16n), Arr.C4.Nat.up(32n, 1n), Arr.BP.lt.trans(1n+L, 65538n, Lk.Bd(16n), hl, {==}), Lk.Bd.lt(16n, {==}))
  +ef = Nt.succ.gen(Us.slen(s, 0), L, R5.SLS(s, hl), hb)
  %Equal.sym(Nat, U32.to_nat((Us.slen(s, 0) + 1 : U32)), 1n+L, ef) : {Hs.utf8(Tar.u8d(_, s, "", Tar.u8two(s), Tar.u8three(s), Tar.u8four(s))) == s : String}
  S.MAIN(L, s, ho, FL(s))

# the typed roots' bytes are the roots
def HR(rs: List<&2, String>, +h: {Wo.u8_all(rs) == True{} : Bool}) -> {Tar.roots_bytes(Wo.typed_all(rs)) == rs : List<&2, String>}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +a = Hd.utf8_ok(x)
      +b = Tar.fits(65536n, x)
      +c = Wo.u8_all(t)
      +hab = Arr.BP.and.l(Bool.and(a, b), c, h)
      +hc = Arr.BP.and.r(Bool.and(a, b), c, h)
      +e = U8T(x, Arr.BP.and.l(a, b, hab), Arr.BP.and.r(a, b, hab))
      Equal.trans(List<&2, String>, Con{Hs.utf8(Tar.u8text(x)), Tar.roots_bytes(Wo.typed_all(t))}, Con{x, Tar.roots_bytes(Wo.typed_all(t))}, Con{x, t}, Equal.cong(String, List<&2, String>, z => Con{z, Tar.roots_bytes(Wo.typed_all(t))}, Hs.utf8(Tar.u8text(x)), x, e), Equal.cong(List<&2, String>, List<&2, String>, z => Con{x, z}, Tar.roots_bytes(Wo.typed_all(t)), t, HR(t, hc)))
