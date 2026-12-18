# bridge XMETA, layer 7: a member's group in the window. When the
# writer puts pax records r before the member (r not empty), its head is
# the 'x' block X, r, the padding P and the member's block (HEADX); the
# member header sits at d = hd_d(h) = 512 + |r| + |P| (DN, DSK: also the
# 'x' header's own skip), so sdrop(d, head) is the member's block (SDM).
# pax_apply over the group takes one step: the 'x' header's size field
# reads |r| and its type byte 120, so its records are read once with
# rec_go and the walk stops at d (PAX1). g_apply takes the same step and
# keeps nothing (the type byte is not 'g': GAX1). The step needs fuel
# d >> 9 > 0 (SH9: nine halvings of d >= 512).
import Base
import ./rl43.bend as RL43
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/tar1.bend as T1
import ./rx0.bend as RX0
import ./rx2.bend as R2
import ./rx5.bend as R5
import ./rx6.bend as R6

# Order
# -----

def NLTI(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      NLTI(p)

def ULTI(+x: U32) -> {U32.is_lt(x, x) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(x, x), Nat.is_lt(U32.to_nat(x), U32.to_nat(x)), False{}, Arr.AR.u32.lt(x, x), NLTI(U32.to_nat(x)))

# 2c <= x: c <= x >> 1
def HSTEPw(b: Bool, +t: Word(31n), +c: Nat, +h: {Nat.is_lt(Nat.double(c), 1n+Word.to_nat(32n, WCon{b, t})) == True{} : Bool}) -> {Nat.is_lt(c, 1n+Word.to_nat(31n, t)) == True{} : Bool}:
  match b:
    case True{}:
      +T = Word.to_nat(31n, t)
      Equal.trans(Bool, Nat.is_lt(c, 1n+T), Nat.is_lt(Nat.double(c), Nat.double(1n+T)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(c), Nat.double(1n+T)), Nat.is_lt(c, 1n+T), Arr.BP.dbl.lt(c, 1n+T)), h)
    case False{}:
      +T = Word.to_nat(31n, t)
      Equal.trans(Bool, Nat.is_lt(c, 1n+T), Nat.is_lt(Nat.double(c), Nat.double(1n+T)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(c), Nat.double(1n+T)), Nat.is_lt(c, 1n+T), Arr.BP.dbl.lt(c, 1n+T)), Nt.lt.succ(Nat.double(c), 1n+Nat.double(T), h))

def HSTEP(x: U32, +c: Nat, +h: {Nat.is_lt(Nat.double(c), 1n+U32.to_nat(x)) == True{} : Bool}) -> {Nat.is_lt(c, 1n+U32.to_nat(U32.shr(x))) == True{} : Bool}:
  match x:
    case U32{WCon{+b, +t}}:
      %Equal.sym(Nat, Word.to_nat(32n, Word.shr(32n, WCon{b, t})), Word.to_nat(31n, t), Arr.AR.shr.val(31n, b, t)) : {Nat.is_lt(c, 1n+_) == True{} : Bool}
      HSTEPw(b, t, c, h)

# 512 <= d: d >> 9 > 0
def SH9(+d: U32, +h: {Nat.is_lt(512n, 1n+U32.to_nat(d)) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat((d >> 9n : U32))) == True{} : Bool}:
  +d1 = U32.shr(d)
  +d2 = U32.shr(d1)
  +d3 = U32.shr(d2)
  +d4 = U32.shr(d3)
  +d5 = U32.shr(d4)
  +d6 = U32.shr(d5)
  +d7 = U32.shr(d6)
  +d8 = U32.shr(d7)
  +h1 = HSTEP(d, 256n, h)
  +h2 = HSTEP(d1, 128n, h1)
  +h3 = HSTEP(d2, 64n, h2)
  +h4 = HSTEP(d3, 32n, h3)
  +h5 = HSTEP(d4, 16n, h4)
  +h6 = HSTEP(d5, 8n, h5)
  +h7 = HSTEP(d6, 4n, h6)
  +h8 = HSTEP(d7, 2n, h7)
  HSTEP(d8, 1n, h8)

# Steps
# -----

# out of go: the group's headers are done
def PZ(p: Nat, +s: String, +l: U32, +m: Hd.Mh) -> {Tar.pax_apply(p, False{}, s, l, m) == m : Hd.Mh}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

def GZ(p: Nat, +s: String, +l: U32, +acc: List<&2, Tar.Kv>) -> {Tar.g_apply(p, False{}, s, l, acc) == acc : List<&2, Tar.Kv>}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      {==}

# pax_apply's step, with the header's size and type as parameters
def PSF(+p: Nat, +sz: U32, +ty: U32, +s: String, +left: U32, +m: Hd.Mh) -> Hd.Mh:
  +skip = (512 + sz + Ustar.pad32(sz) : U32)
  Tar.pax_apply(p, U32.is_lt(skip, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), Tar.x_recs(U32.is_eq(ty, 120), s, sz, m))

def PSTEP(+p: Nat, +s: String, +left: U32, +m: Hd.Mh) -> {Tar.pax_apply(1n+p, True{}, s, left, m) == PSF(p, U64.low(Tar.num(Tar.hb(s, 124n, 12n))), Ustar.sat(s, 156n), s, left, m) : Hd.Mh}:
  {==}

# the header's skip reaches the end: stop
def PEND(+p: Nat, +skip: U32, +left: U32, +s: String, +m2: Hd.Mh, +e: {skip == left : U32}) -> {Tar.pax_apply(p, U32.is_lt(skip, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), m2) == m2 : Hd.Mh}:
  %Equal.sym(U32, skip, left, e) : {Tar.pax_apply(p, U32.is_lt(_, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), m2) == m2 : Hd.Mh}
  %Equal.sym(Bool, U32.is_lt(left, left), False{}, ULTI(left)) : {Tar.pax_apply(p, _, Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), m2) == m2 : Hd.Mh}
  PZ(p, Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), m2)

def GSF(+p: Nat, +sz: U32, +ty: U32, +s: String, +left: U32, +acc: List<&2, Tar.Kv>) -> List<&2, Tar.Kv>:
  +skip = (512 + sz + Ustar.pad32(sz) : U32)
  Tar.g_apply(p, U32.is_lt(skip, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), Tar.g_recs(U32.is_eq(ty, 103), s, sz, acc))

def GSTEP(+p: Nat, +s: String, +left: U32, +acc: List<&2, Tar.Kv>) -> {Tar.g_apply(1n+p, True{}, s, left, acc) == GSF(p, U64.low(Tar.num(Tar.hb(s, 124n, 12n))), Ustar.sat(s, 156n), s, left, acc) : List<&2, Tar.Kv>}:
  {==}

def GEND(+p: Nat, +skip: U32, +left: U32, +s: String, +a2: List<&2, Tar.Kv>, +e: {skip == left : U32}) -> {Tar.g_apply(p, U32.is_lt(skip, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), a2) == a2 : List<&2, Tar.Kv>}:
  %Equal.sym(U32, skip, left, e) : {Tar.g_apply(p, U32.is_lt(_, left), Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), a2) == a2 : List<&2, Tar.Kv>}
  %Equal.sym(Bool, U32.is_lt(left, left), False{}, ULTI(left)) : {Tar.g_apply(p, _, Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), a2) == a2 : List<&2, Tar.Kv>}
  GZ(p, Ustar.sdrop(U32.to_nat(skip), s), (left - skip : U32), a2)

# The 'x' header in front
# -----------------------

def LT512(+X: String, +hX: {String.length(X) == 512n : Nat}, +i: Nat, +k: Nat, +hc: {Nat.is_lt(Nat.add(i, k), 513n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(i, k), 1n+String.length(X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(i, k), 1n+String.length(X)), Nat.is_lt(Nat.add(i, k), 513n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(i, k), 1n+z), String.length(X), 512n, hX), hc)

def XFSZ(+X: String, +R: String, +n: U32, +hX: {String.length(X) == 512n : Nat}, +hsz: {U64.low(Tar.num(Tar.hb(X, 124n, 12n))) == n : U32}) -> {U64.low(Tar.num(Tar.hb(String.append(X, R), 124n, 12n))) == n : U32}:
  Equal.trans(U32, U64.low(Tar.num(Tar.hb(String.append(X, R), 124n, 12n))), U64.low(Tar.num(Tar.hb(X, 124n, 12n))), n, Equal.cong(String, U32, z => U64.low(Tar.num(z)), Tar.hb(String.append(X, R), 124n, 12n), Tar.hb(X, 124n, 12n), R6.HBA(X, R, 124n, 12n, LT512(X, hX, 124n, 12n, {==}))), hsz)

def XFTY(+X: String, +R: String, +hX: {String.length(X) == 512n : Nat}, +hty: {Tar.hb(X, 156n, 1n) == SCon{Chr{120}, SNil{}} : String}) -> {Ustar.sat(String.append(X, R), 156n) == 120 : U32}:
  +XR = String.append(X, R)
  +e2 = Equal.trans(String, Tar.hb(XR, 156n, 1n), Tar.hb(X, 156n, 1n), SCon{Chr{120}, SNil{}}, R6.HBA(X, R, 156n, 1n, LT512(X, hX, 156n, 1n, {==})), hty)
  Equal.trans(U32, Ustar.sat(XR, 156n), Ustar.head(Tar.hb(XR, 156n, 1n)), 120, R6.SAT1(156n, XR), Equal.cong(String, U32, z => Ustar.head(z), Tar.hb(XR, 156n, 1n), SCon{Chr{120}, SNil{}}, e2))

# one 'x' header with records r, then T: its records once, then stop at d
def PAXG(+p: Nat, +X: String, +r: String, +T: String, +d: U32, +n: U32, +m: Hd.Mh, +hX: {String.length(X) == 512n : Nat}, +hsz: {U64.low(Tar.num(Tar.hb(X, 124n, 12n))) == n : U32}, +hty: {Tar.hb(X, 156n, 1n) == SCon{Chr{120}, SNil{}} : String}, +hn: {U32.to_nat(n) == String.length(r) : Nat}, +hd: {(512 + n + Ustar.pad32(n) : U32) == d : U32}) -> {Tar.pax_apply(1n+p, True{}, String.append(X, String.append(r, T)), d, m) == Tar.rec_go(U32.to_nat(((n >> 3n : U32) + 1 : U32)), r, m) : Hd.Mh}:
  +rT = String.append(r, T)
  +XT = String.append(X, rT)
  +F = U32.to_nat(((n >> 3n : U32) + 1 : U32))
  +sz0 = U64.low(Tar.num(Tar.hb(XT, 124n, 12n)))
  +ty0 = Ustar.sat(XT, 156n)
  +A0 = Tar.pax_apply(1n+p, True{}, XT, d, m)
  +A1 = PSF(p, sz0, ty0, XT, d, m)
  +A2 = PSF(p, n, ty0, XT, d, m)
  +A3 = PSF(p, n, 120, XT, d, m)
  +A4 = Tar.rec_go(F, Tar.hb(XT, 512n, U32.to_nat(n)), m)
  +A5 = Tar.rec_go(F, r, m)
  +e1 = Equal.cong(U32, Hd.Mh, z => PSF(p, z, ty0, XT, d, m), sz0, n, XFSZ(X, rT, n, hX, hsz))
  +e2 = Equal.cong(U32, Hd.Mh, z => PSF(p, n, z, XT, d, m), ty0, 120, XFTY(X, rT, hX, hty))
  +e3 = PEND(p, (512 + n + Ustar.pad32(n) : U32), d, XT, Tar.x_recs(U32.is_eq(120, 120), XT, n, m), hd)
  +eh1 = Equal.cong(Nat, String, z => Tar.hb(XT, 512n, z), U32.to_nat(n), String.length(r), hn)
  +eh2 = R2.PEEL(X, rT, 512n, 0n, String.length(r), hX)
  +eh3 = R2.HB0(r, T, String.length(r), {==})
  +eh = Equal.trans(String, Tar.hb(XT, 512n, U32.to_nat(n)), Tar.hb(XT, 512n, String.length(r)), r, eh1, Equal.trans(String, Tar.hb(XT, 512n, String.length(r)), Tar.hb(rT, 0n, String.length(r)), r, eh2, eh3))
  +e4 = Equal.cong(String, Hd.Mh, z => Tar.rec_go(F, z, m), Tar.hb(XT, 512n, U32.to_nat(n)), r, eh)
  Equal.trans(Hd.Mh, A0, A1, A5, PSTEP(p, XT, d, m), Equal.trans(Hd.Mh, A1, A2, A5, e1, Equal.trans(Hd.Mh, A2, A3, A5, e2, Equal.trans(Hd.Mh, A3, A4, A5, e3, e4))))

def GAXG(+p: Nat, +X: String, +R: String, +d: U32, +n: U32, +acc: List<&2, Tar.Kv>, +hX: {String.length(X) == 512n : Nat}, +hsz: {U64.low(Tar.num(Tar.hb(X, 124n, 12n))) == n : U32}, +hty: {Tar.hb(X, 156n, 1n) == SCon{Chr{120}, SNil{}} : String}, +hd: {(512 + n + Ustar.pad32(n) : U32) == d : U32}) -> {Tar.g_apply(1n+p, True{}, String.append(X, R), d, acc) == acc : List<&2, Tar.Kv>}:
  +XT = String.append(X, R)
  +sz0 = U64.low(Tar.num(Tar.hb(XT, 124n, 12n)))
  +ty0 = Ustar.sat(XT, 156n)
  +A0 = Tar.g_apply(1n+p, True{}, XT, d, acc)
  +A1 = GSF(p, sz0, ty0, XT, d, acc)
  +A2 = GSF(p, n, ty0, XT, d, acc)
  +A3 = GSF(p, n, 120, XT, d, acc)
  +e1 = Equal.cong(U32, List<&2, Tar.Kv>, z => GSF(p, z, ty0, XT, d, acc), sz0, n, XFSZ(X, R, n, hX, hsz))
  +e2 = Equal.cong(U32, List<&2, Tar.Kv>, z => GSF(p, n, z, XT, d, acc), ty0, 120, XFTY(X, R, hX, hty))
  +e3 = GEND(p, (512 + n + Ustar.pad32(n) : U32), d, XT, Tar.g_recs(U32.is_eq(120, 103), XT, n, acc), hd)
  Equal.trans(List<&2, Tar.Kv>, A0, A1, acc, GSTEP(p, XT, d, acc), Equal.trans(List<&2, Tar.Kv>, A1, A2, acc, e1, Equal.trans(List<&2, Tar.Kv>, A2, A3, acc, e2, e3)))

# ... with the fuel a positive count
def PAXF(F: Nat, +hF: {Nat.is_lt(0n, F) == True{} : Bool}, +X: String, +r: String, +T: String, +d: U32, +n: U32, +m: Hd.Mh, +hX: {String.length(X) == 512n : Nat}, +hsz: {U64.low(Tar.num(Tar.hb(X, 124n, 12n))) == n : U32}, +hty: {Tar.hb(X, 156n, 1n) == SCon{Chr{120}, SNil{}} : String}, +hn: {U32.to_nat(n) == String.length(r) : Nat}, +hd: {(512 + n + Ustar.pad32(n) : U32) == d : U32}) -> {Tar.pax_apply(F, True{}, String.append(X, String.append(r, T)), d, m) == Tar.rec_go(U32.to_nat(((n >> 3n : U32) + 1 : U32)), r, m) : Hd.Mh}:
  match F:
    case 0n:
      Arr.C1.Bool.clash.ft({Tar.pax_apply(0n, True{}, String.append(X, String.append(r, T)), d, m) == Tar.rec_go(U32.to_nat(((n >> 3n : U32) + 1 : U32)), r, m) : Hd.Mh}, hF)
    case 1n+(+p):
      PAXG(p, X, r, T, d, n, m, hX, hsz, hty, hn, hd)

def GAXF(F: Nat, +hF: {Nat.is_lt(0n, F) == True{} : Bool}, +X: String, +R: String, +d: U32, +n: U32, +acc: List<&2, Tar.Kv>, +hX: {String.length(X) == 512n : Nat}, +hsz: {U64.low(Tar.num(Tar.hb(X, 124n, 12n))) == n : U32}, +hty: {Tar.hb(X, 156n, 1n) == SCon{Chr{120}, SNil{}} : String}, +hd: {(512 + n + Ustar.pad32(n) : U32) == d : U32}) -> {Tar.g_apply(F, True{}, String.append(X, R), d, acc) == acc : List<&2, Tar.Kv>}:
  match F:
    case 0n:
      Arr.C1.Bool.clash.ft({Tar.g_apply(0n, True{}, String.append(X, R), d, acc) == acc : List<&2, Tar.Kv>}, hF)
    case 1n+(+p):
      GAXG(p, X, R, d, n, acc, hX, hsz, hty, hd)

# The writer's head
# -----------------

# with records: the 'x' block, the records, padding, the member's block
def HEADX(+h: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}) -> {Hd.head(h) == String.append(Hd.x_block(h, Hd.recs(h)), String.append(Hd.recs(h), String.append(Hd.pad(Hd.slen(Hd.recs(h))), Hd.m_block(h)))) : String}:
  %Equal.sym(Bool, U32.is_eq(Hd.slen(Hd.recs(h)), 0), False{}, hne) : {Hd.head_if(_, h, Hd.recs(h)) == String.append(Hd.x_block(h, Hd.recs(h)), String.append(Hd.recs(h), String.append(Hd.pad(Hd.slen(Hd.recs(h))), Hd.m_block(h)))) : String}
  {==}

# the padding: below 512 bytes
def QL(+n: U32) -> {Nat.is_lt(U32.to_nat(Ustar.pad32(n)), 512n) == True{} : Bool}:
  Nt.d512.lt((512 - n % 512 : U32))

def PL(+n: U32) -> {String.length(Hd.pad(n)) == Nat.add(U32.to_nat(Ustar.pad32(n)), 0n) : Nat}:
  T1.sfill.len(U32.to_nat(Ustar.pad32(n)), 0, SNil{})

# R + ((Q + 0) + 512) = 512 + (R + Q)
def YS(+R: Nat, +Q: Nat) -> {Nat.add(R, Nat.add(Nat.add(Q, 0n), 512n)) == Nat.add(512n, Nat.add(R, Q)) : Nat}:
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(R, Nat.add(z, 512n)), Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Q))
  +e2 = Equal.sym(Nat, Nat.add(Nat.add(R, Q), 512n), Nat.add(R, Nat.add(Q, 512n)), Arr.C4.Nat.add_assoc(R, Q, 512n))
  +e3 = Arr.C4.Nat.add_comm(Nat.add(R, Q), 512n)
  Equal.trans(Nat, Nat.add(R, Nat.add(Nat.add(Q, 0n), 512n)), Nat.add(R, Nat.add(Q, 512n)), Nat.add(512n, Nat.add(R, Q)), e1, Equal.trans(Nat, Nat.add(R, Nat.add(Q, 512n)), Nat.add(Nat.add(R, Q), 512n), Nat.add(512n, Nat.add(R, Q)), e2, e3))

# S = 512 + (R + Q) is below C1 = 512 + (Bd(17) + 511)
def SB(+R: Nat, +Q: Nat, +hr: {Nat.is_lt(R, Lk.Bd(18n)) == True{} : Bool}, +hq: {Nat.is_lt(Q, 512n) == True{} : Bool}) -> {Nat.is_lt(Nat.add(512n, Nat.add(R, Q)), Nat.add(512n, Nat.add(Lk.Bd(18n), 511n))) == True{} : Bool}:
  Nt.lt.addl(512n, Nat.add(R, Q), Nat.add(Lk.Bd(18n), 511n), Nt.lt.add2(R, Lk.Bd(18n), Q, 511n, hr, hq))

# ... so below 2^32
def B32(+x: Nat, +hx: {Nat.is_lt(x, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n))) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(x, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n)), Arr.C4.Nat.up(32n, 1n), hx, Arr.BP.lt.trans(Nat.add(512n, Nat.add(Lk.Bd(18n), 511n)), Lk.Bd(19n), Arr.C4.Nat.up(32n, 1n), RL43.KB1B(), Lk.Bd.lt(19n, {==})))

# the member header's offset: 512 + |r| + |P|
def DN(+h: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {U32.to_nat(RX0.hd_d(h)) == Nat.add(512n, Nat.add(String.length(Hd.recs(h)), U32.to_nat(Ustar.pad32(Hd.slen(Hd.recs(h)))))) : Nat}:
  +r = Hd.recs(h)
  +n = Hd.slen(r)
  +X = Hd.x_block(h, r)
  +P = Hd.pad(n)
  +Mb = Hd.m_block(h)
  +HX = String.append(X, String.append(r, String.append(P, Mb)))
  +R = String.length(r)
  +Q = U32.to_nat(Ustar.pad32(n))
  +S = Nat.add(512n, Nat.add(R, Q))
  +Y = Nat.add(R, Nat.add(Nat.add(Q, 0n), 512n))
  %Equal.sym(String, Hd.head(h), HX, HEADX(h, hne)) : {U32.to_nat((Hd.slen(_) - 512 : U32)) == S : Nat}
  +eL = R2.LAP(X, String.append(r, String.append(P, Mb)), 512n, Y, R6.XBL(h, r), R2.LAP(r, String.append(P, Mb), R, Nat.add(Nat.add(Q, 0n), 512n), {==}, R2.LAP(P, Mb, Nat.add(Q, 0n), 512n, PL(n), R6.MBL(h))))
  +eLS = Equal.trans(Nat, String.length(HX), Nat.add(512n, Y), Nat.add(512n, S), eL, Equal.cong(Nat, Nat, z => Nat.add(512n, z), Y, S, YS(R, Q)))
  +hS = SB(R, Q, hr, QL(n))
  +hS2 = Nt.lt.le(Nat.add(512n, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n))), Nat.add(512n, S), Lk.Bd(19n), Nt.lt.addl(512n, S, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n)), hS), Nt.lt.le1(Nat.add(512n, Nat.add(512n, Nat.add(Lk.Bd(18n), 511n))), Lk.Bd(19n), RL43.KB2B()))
  +hB = Equal.trans(Bool, Nat.is_lt(String.length(HX), Lk.Bd(19n)), Nat.is_lt(Nat.add(512n, S), Lk.Bd(19n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(19n)), String.length(HX), Nat.add(512n, S), eLS), hS2)
  +eT = Equal.trans(Nat, U32.to_nat(Ustar.slen(HX, 0)), String.length(HX), Nat.add(512n, S), R5.SLW(HX, 19n, {==}, hB), eLS)
  +hnl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(Ustar.slen(HX, 0)), U32.to_nat(512)), Nat.is_lt(Nat.add(512n, S), 512n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 512n), U32.to_nat(Ustar.slen(HX, 0)), Nat.add(512n, S), eT), Nt.le.flip(512n, Nat.add(512n, S), Nt.le.addr(512n, S)))
  +es = Arr.BP.U.sub(Ustar.slen(HX, 0), 512, hnl)
  Equal.trans(Nat, U32.to_nat((Ustar.slen(HX, 0) - 512 : U32)), Nat.sub(U32.to_nat(Ustar.slen(HX, 0)), U32.to_nat(512)), S, es, Equal.trans(Nat, Nat.sub(U32.to_nat(Ustar.slen(HX, 0)), U32.to_nat(512)), Nat.sub(Nat.add(512n, S), U32.to_nat(512)), S, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(512)), U32.to_nat(Ustar.slen(HX, 0)), Nat.add(512n, S), eT), {==}))

# the 'x' header's skip is that offset
def DSK(+h: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {(512 + Hd.slen(Hd.recs(h)) + Ustar.pad32(Hd.slen(Hd.recs(h))) : U32) == RX0.hd_d(h) : U32}:
  +r = Hd.recs(h)
  +n = Hd.slen(r)
  +R = String.length(r)
  +Q = U32.to_nat(Ustar.pad32(n))
  +S = Nat.add(512n, Nat.add(R, Q))
  +hS = SB(R, Q, hr, QL(n))
  +hn = R5.SLW(r, 18n, {==}, hr)
  +e5 = Equal.cong(Nat, Nat, z => Nat.add(512n, z), U32.to_nat(n), R, hn)
  +h5 = Nt.le.lt(Nat.add(512n, R), S, Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(512n, R, Nat.add(R, Q), Nt.le.addr(R, Q)), B32(S, hS))
  +ea = Equal.trans(Nat, U32.to_nat((512 + n : U32)), Nat.add(U32.to_nat(512), U32.to_nat(n)), Nat.add(512n, R), Arr.BP.U.add(512, n, Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(512), U32.to_nat(n)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(512n, R), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(512), U32.to_nat(n)), Nat.add(512n, R), e5), h5)), e5)
  +ec = Equal.trans(Nat, Nat.add(U32.to_nat((512 + n : U32)), Q), Nat.add(Nat.add(512n, R), Q), S, Equal.cong(Nat, Nat, z => Nat.add(z, Q), U32.to_nat((512 + n : U32)), Nat.add(512n, R), ea), Arr.C4.Nat.add_assoc(512n, R, Q))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((512 + n : U32)), Q), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(S, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat((512 + n : U32)), Q), S, ec), B32(S, hS))
  +eK = Equal.trans(Nat, U32.to_nat((512 + n + Ustar.pad32(n) : U32)), Nat.add(U32.to_nat((512 + n : U32)), Q), S, Arr.BP.U.add((512 + n : U32), Ustar.pad32(n), hb), ec)
  Nt.uinj((512 + n + Ustar.pad32(n) : U32), RX0.hd_d(h), Equal.trans(Nat, U32.to_nat((512 + n + Ustar.pad32(n) : U32)), S, U32.to_nat(RX0.hd_d(h)), eK, Equal.sym(Nat, U32.to_nat(RX0.hd_d(h)), S, DN(h, hne, hr))))

# d is past 512 bytes and positive
def D512(+h: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {Nat.is_lt(512n, 1n+U32.to_nat(RX0.hd_d(h))) == True{} : Bool}:
  +r = Hd.recs(h)
  +RQ = Nat.add(String.length(r), U32.to_nat(Ustar.pad32(Hd.slen(r))))
  %Equal.sym(Nat, U32.to_nat(RX0.hd_d(h)), Nat.add(512n, RQ), DN(h, hne, hr)) : {Nat.is_lt(512n, 1n+_) == True{} : Bool}
  Nt.le.addr(512n, RQ)

def D0(+h: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {U32.is_lt(0, RX0.hd_d(h)) == True{} : Bool}:
  +r = Hd.recs(h)
  +RQ = Nat.add(String.length(r), U32.to_nat(Ustar.pad32(Hd.slen(r))))
  +d = RX0.hd_d(h)
  Equal.trans(Bool, U32.is_lt(0, d), Nat.is_lt(U32.to_nat(0), U32.to_nat(d)), True{}, Arr.AR.u32.lt(0, d), Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(d)), Nat.is_lt(0n, Nat.add(512n, RQ)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), U32.to_nat(d), Nat.add(512n, RQ), DN(h, hne, hr)), {==}))

# sdrop(d, head) is the member's block
def SDM(+h: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {Ustar.sdrop(U32.to_nat(RX0.hd_d(h)), Hd.head(h)) == Hd.m_block(h) : String}:
  +r = Hd.recs(h)
  +n = Hd.slen(r)
  +X = Hd.x_block(h, r)
  +P = Hd.pad(n)
  +Mb = Hd.m_block(h)
  +PM = String.append(P, Mb)
  +rPM = String.append(r, PM)
  +HX = String.append(X, rPM)
  +R = String.length(r)
  +Q = U32.to_nat(Ustar.pad32(n))
  +S = Nat.add(512n, Nat.add(R, Q))
  +S2 = Nat.add(String.length(X), Nat.add(R, Nat.add(String.length(P), 0n)))
  %Equal.sym(Nat, U32.to_nat(RX0.hd_d(h)), S, DN(h, hne, hr)) : {Ustar.sdrop(_, Hd.head(h)) == Mb : String}
  %Equal.sym(String, Hd.head(h), HX, HEADX(h, hne)) : {Ustar.sdrop(S, _) == Mb : String}
  +eq = Equal.trans(Nat, Nat.add(Nat.add(Q, 0n), 0n), Nat.add(Q, 0n), Q, Arr.C4.Nat.add_zero(Nat.add(Q, 0n)), Arr.C4.Nat.add_zero(Q))
  +eP = Equal.trans(Nat, Nat.add(String.length(P), 0n), Nat.add(Nat.add(Q, 0n), 0n), Q, Equal.cong(Nat, Nat, z => Nat.add(z, 0n), String.length(P), Nat.add(Q, 0n), PL(n)), eq)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(R, Nat.add(String.length(P), 0n))), String.length(X), 512n, R6.XBL(h, r))
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(512n, Nat.add(R, z)), Nat.add(String.length(P), 0n), Q, eP)
  +eS = Equal.sym(Nat, S2, S, Equal.trans(Nat, S2, Nat.add(512n, Nat.add(R, Nat.add(String.length(P), 0n))), S, e1, e2))
  +f1 = Equal.cong(Nat, String, z => Ustar.sdrop(z, HX), S, S2, eS)
  +f2 = T1.sdr(X, Nat.add(R, Nat.add(String.length(P), 0n)), rPM)
  +f3 = T1.sdr(r, Nat.add(String.length(P), 0n), PM)
  +f4 = T1.sdr(P, 0n, Mb)
  Equal.trans(String, Ustar.sdrop(S, HX), Ustar.sdrop(S2, HX), Mb, f1, Equal.trans(String, Ustar.sdrop(S2, HX), Ustar.sdrop(Nat.add(R, Nat.add(String.length(P), 0n)), rPM), Mb, f2, Equal.trans(String, Ustar.sdrop(Nat.add(R, Nat.add(String.length(P), 0n)), rPM), Ustar.sdrop(Nat.add(String.length(P), 0n), PM), Mb, f3, f4)))

# pax_apply over the writer's group: its records, once
def PAX1(+h: Hd.Mh, +m: Hd.Mh, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {Tar.pax_apply(U32.to_nat((RX0.hd_d(h) >> 9n : U32)), U32.is_lt(0, RX0.hd_d(h)), Hd.head(h), RX0.hd_d(h), m) == Tar.rec_go(U32.to_nat(((Hd.slen(Hd.recs(h)) >> 3n : U32) + 1 : U32)), Hd.recs(h), m) : Hd.Mh}:
  +r = Hd.recs(h)
  +n = Hd.slen(r)
  +d = RX0.hd_d(h)
  +X = Hd.x_block(h, r)
  +T = String.append(Hd.pad(n), Hd.m_block(h))
  +RHS = Tar.rec_go(U32.to_nat(((n >> 3n : U32) + 1 : U32)), r, m)
  %Equal.sym(Bool, U32.is_lt(0, d), True{}, D0(h, hne, hr)) : {Tar.pax_apply(U32.to_nat((d >> 9n : U32)), _, Hd.head(h), d, m) == RHS : Hd.Mh}
  %Equal.sym(String, Hd.head(h), String.append(X, String.append(r, T)), HEADX(h, hne)) : {Tar.pax_apply(U32.to_nat((d >> 9n : U32)), True{}, _, d, m) == RHS : Hd.Mh}
  PAXF(U32.to_nat((d >> 9n : U32)), SH9(d, D512(h, hne, hr)), X, r, T, d, n, m, R6.XBL(h, r), R6.XSZN(h, r), R6.XTY(h, r), R5.SLW(r, 18n, {==}, hr), DSK(h, hne, hr))

# g_apply over it: no 'g' header, nothing kept
def GAX1(+h: Hd.Mh, +acc: List<&2, Tar.Kv>, +hne: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == False{} : Bool}, +hr: {Nat.is_lt(String.length(Hd.recs(h)), Lk.Bd(18n)) == True{} : Bool}) -> {Tar.g_apply(U32.to_nat((RX0.hd_d(h) >> 9n : U32)), U32.is_lt(0, RX0.hd_d(h)), Hd.head(h), RX0.hd_d(h), acc) == acc : List<&2, Tar.Kv>}:
  +r = Hd.recs(h)
  +n = Hd.slen(r)
  +d = RX0.hd_d(h)
  +X = Hd.x_block(h, r)
  +R = String.append(r, String.append(Hd.pad(n), Hd.m_block(h)))
  %Equal.sym(Bool, U32.is_lt(0, d), True{}, D0(h, hne, hr)) : {Tar.g_apply(U32.to_nat((d >> 9n : U32)), _, Hd.head(h), d, acc) == acc : List<&2, Tar.Kv>}
  %Equal.sym(String, Hd.head(h), String.append(X, R), HEADX(h, hne)) : {Tar.g_apply(U32.to_nat((d >> 9n : U32)), True{}, _, d, acc) == acc : List<&2, Tar.Kv>}
  GAXF(U32.to_nat((d >> 9n : U32)), SH9(d, D512(h, hne, hr)), X, R, d, n, acc, R6.XBL(h, r), R6.XSZN(h, r), R6.XTY(h, r), DSK(h, hne, hr))

# Without records
# ---------------

def HEAD0(+h: Hd.Mh, +heq: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == True{} : Bool}) -> {Hd.head(h) == Hd.m_block(h) : String}:
  %Equal.sym(Bool, U32.is_eq(Hd.slen(Hd.recs(h)), 0), True{}, heq) : {Hd.head_if(_, h, Hd.recs(h)) == Hd.m_block(h) : String}
  {==}

# the member's block is 512 bytes as a U32
def MB512(+h: Hd.Mh) -> {Hd.slen(Hd.m_block(h)) == 512 : U32}:
  +Mb = Hd.m_block(h)
  +hB = Equal.trans(Bool, Nat.is_lt(String.length(Mb), Lk.Bd(8n)), Nat.is_lt(512n, Lk.Bd(8n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(8n)), String.length(Mb), 512n, R6.MBL(h)), {==})
  Nt.uinj(Hd.slen(Mb), 512, Equal.trans(Nat, U32.to_nat(Ustar.slen(Mb, 0)), String.length(Mb), U32.to_nat(512), R5.SLW(Mb, 8n, {==}, hB), R6.MBL(h)))

def DZ(+h: Hd.Mh, +heq: {U32.is_eq(Hd.slen(Hd.recs(h)), 0) == True{} : Bool}) -> {RX0.hd_d(h) == 0 : U32}:
  +e1 = Equal.cong(String, U32, z => (Hd.slen(z) - 512 : U32), Hd.head(h), Hd.m_block(h), HEAD0(h, heq))
  +e2 = Equal.cong(U32, U32, z => (z - 512 : U32), Hd.slen(Hd.m_block(h)), 512, MB512(h))
  Equal.trans(U32, RX0.hd_d(h), (Hd.slen(Hd.m_block(h)) - 512 : U32), 0, e1, e2)
