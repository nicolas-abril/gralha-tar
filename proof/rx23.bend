# bridge XMETA, layer 23 (S4 (iii) of the mt_* stream lemma): the end of a
# streamed pax header's data. From XREAD's end state xend(h, pad) (rx20:
# MLen, every data byte read) the reader wants the member's header at
# t + pad (XDONE: no room or eof condition); the member's header (a kind
# that is not x/g/L/K) is walked under the read's name and size: its name
# is h's path when Hd.path_pax(path) (the read name reversed twice), its
# size h's size when Hd.size_big(size), and x's kv is R14.kvs(h); xs_set_kv
# sets at to 2^32 - 1, so walk_emit takes the group from the header itself
# (g = off: PKM, word level) and x_begin's metadata is x_meta(header, 0, ..) (XTAIL). XMS:
# that metadata is RX0.rdm(h, ..) (R14.XMETA_S).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/px.bend as PX
import ../../bend2-libs/ustar/proof/dg.bend as DGL
import ./rx0.bend as RX0
import ./rx14.bend as R14
import ./rx15.bend as R15
import ./rx17.bend as R17
import ./rx20.bend as R20

# XREAD's end state, and the same wanting the member's header
def xend(+h: Hd.Mh, +pad: U32) -> Tar.Mx:
  Tar.Mx{Tar.MLen{}, U64.zero(), pad, U64.zero(), 0, "", R20.xpath(h), R20.xpl(h), R20.xhp(h), R20.xsize(h), R20.xhs(h), 0, R14.kvs(h)}

def xhead(+h: Hd.Mh, +pad: U32) -> Tar.Mx:
  Tar.Mx{Tar.MHead{}, U64.zero(), pad, U64.zero(), 0, "", R20.xpath(h), R20.xpl(h), R20.xhp(h), R20.xsize(h), R20.xhs(h), 0, R14.kvs(h)}

# the member's name and size as walked: h's when its pax records carry
# them, else the header's own (name0, size0)
def xname(+h: Hd.Mh, +name0: String) -> String:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      Ustar.pick_s(Hd.path_pax(path), path, name0)

def xsz(+h: Hd.Mh, +size0: U64.U64) -> U64.U64:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      Bool.pick(U64.U64, Hd.size_big(size), size, size0)

# (1) the data read: the member's header next, at t + pad
def XDONE(+h: Hd.Mh, +pad: U32, -a: Array<U32>, -src: Tar.Src, +t: U32, +n: U32, +eof: Bool, -f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool) -> {Tar.mt_go(xend(h, pad), a, src, t, n, eof, f, o, x, v) == Tar.AcWin{Tar.WMeta{xhead(h, pad), (t + pad : U32)}, a, src} : Tar.Act}:
  {==}

# Small facts
# -----------

def lerefl(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      lerefl(p)

def subn(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      subn(p)

# x - x is 0 (x_begin's d when g = off)
def SUBS(+x: U32) -> {(x - x : U32) == 0 : U32}:
  +Nx = U32.to_nat(x)
  +e = Equal.trans(Nat, U32.to_nat((x - x : U32)), Nat.sub(Nx, Nx), U32.to_nat(0), Arr.BP.U.sub(x, x, lerefl(Nx)), Equal.trans(Nat, Nat.sub(Nx, Nx), 0n, U32.to_nat(0), subn(Nx), Equal.sym(Nat, U32.to_nat(0), 0n, Arr.BP.U.zero())))
  Nt.uinj((x - x : U32), 0, e)

def NOTT(x: Bool, +h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def ANDF(c: Bool, +b: Bool, +e: {b == False{} : Bool}) -> {Bool.and(c, b) == False{} : Bool}:
  match c:
    case True{}:
      e
    case False{}:
      {==}

# t moved on n: its value plus n (no wrap below Bd(D))
def TADD(n: Nat, +t: U32, +T: Nat, +D: Nat, +ht: {U32.to_nat(t) == T : Nat}, +hD: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(n, T), Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(R15.tadds(n, t)) == Nat.add(n, T) : Nat}:
  match n:
    case 0n:
      ht
    case 1n+(+p):
      +h1 = Nt.ltB(1n+T, 1n+Nat.add(p, T), Lk.Bd(D), Nt.le.addl(p, T), hb)
      +hu = DGL.USUC(t, T, ht, D, hD, h1)
      +es = Arr.C4.Nat.add_succ(p, T)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(p, 1n+T), Lk.Bd(D)), Nat.is_lt(1n+Nat.add(p, T), Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(p, 1n+T), 1n+Nat.add(p, T), es), hb)
      Equal.trans(Nat, U32.to_nat(R15.tadds(p, (t + 1 : U32))), Nat.add(p, 1n+T), 1n+Nat.add(p, T), TADD(p, (t + 1 : U32), 1n+T, D, hu, hD, hb2), es)

def TADD0(+n: Nat, +D: Nat, +hD: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, +hb: {Nat.is_lt(n, Lk.Bd(D)) == True{} : Bool}) -> {U32.to_nat(R15.tadds(n, 0)) == n : Nat}:
  +ez = Arr.C4.Nat.add_zero(n)
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(n, 0n), Lk.Bd(D)), Nat.is_lt(n, Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(n, 0n), n, ez), hb)
  Equal.trans(Nat, U32.to_nat(R15.tadds(n, 0)), Nat.add(n, 0n), n, TADD(n, 0, 0n, D, Arr.BP.U.zero(), hD, hb2), ez)

# a word of value L > 0 is not 0
def NEZ(+a: U32, L: Nat, +h: {U32.to_nat(a) == L : Nat}, +hl: {Nat.is_lt(0n, L) == True{} : Bool}) -> {U32.is_eq(a, 0) == False{} : Bool}:
  match L:
    case 0n:
      Arr.C1.Bool.clash.ft({U32.is_eq(a, 0) == False{} : Bool}, hl)
    case 1n+p:
      R17.NE0(a, p, h, U32.is_eq(a, 0), {==})

# a decimal: at least its tail, at most fuel more bytes
def DPOS(f: Nat, s: Bool, +v: U64.U64, +t: String, +ht: {Nat.is_lt(0n, String.length(t)) == True{} : Bool}) -> {Nat.is_lt(0n, String.length(Ustar.decs(f, s, v, t))) == True{} : Bool}:
  match f, s:
    case g, True{}:
      ht
    case 0n, False{}:
      ht
    case 1n+p, False{}:
      DPOS(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, t}, {==})

def DCL(f: Nat, s: Bool, +v: U64.U64, +t: String) -> {Nat.is_lt(Nat.add(String.length(t), f), String.length(Ustar.decs(f, s, v, t))) == False{} : Bool}:
  match f, s:
    case g, True{}:
      R17.ANL2(String.length(t), g)
    case 0n, False{}:
      R17.ANL2(String.length(t), 0n)
    case 1n+(+p), False{}:
      +R = String.length(Ustar.decs(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, t}))
      +es = Arr.C4.Nat.add_succ(String.length(t), p)
      Equal.trans(Bool, Nat.is_lt(Nat.add(String.length(t), 1n+p), R), Nat.is_lt(1n+Nat.add(String.length(t), p), R), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, R), Nat.add(String.length(t), 1n+p), 1n+Nat.add(String.length(t), p), es), DCL(p, U64.is_zero(Ustar.divq(v, 10)), Ustar.divq(v, 10), SCon{Chr{(48 + Ustar.divr(v, 10) : U32)}, t}))

# the read's "a name/size is set" flags are on exactly when h has the record
def HCS(+size: U64.U64) -> {Bool.and(Hd.size_big(size), U32.is_eq(R15.tadds(String.length(Ustar.dec64(size)), 0), 0)) == False{} : Bool}:
  +L = String.length(Ustar.dec64(size))
  +up : {Nat.is_lt(64n, L) == False{} : Bool} = DCL(64n, False{}, size, "")
  +hb = Arr.BP.le.lt.trans(L, 64n, Lk.Bd(5n), up, {==})
  +ht = TADD0(L, 5n, {==}, hb)
  +pos : {Nat.is_lt(0n, L) == True{} : Bool} = DPOS(63n, U64.is_zero(Ustar.divq(size, 10)), Ustar.divq(size, 10), SCon{Chr{(48 + Ustar.divr(size, 10) : U32)}, ""}, {==})
  ANDF(Hd.size_big(size), U32.is_eq(R15.tadds(L, 0), 0), NEZ(R15.tadds(L, 0), L, ht, pos))

def HCP(path: String, +hs: {Nat.is_lt(String.length(path), 65537n) == True{} : Bool}) -> {Bool.and(Hd.path_pax(path), U32.is_eq(R15.tadds(String.length(path), 0), 0)) == False{} : Bool}:
  match path:
    case SNil{}:
      {==}
    case SCon{+c, +t}:
      +L : Nat = 1n+String.length(t)
      +hb = Arr.BP.lt.trans(L, 65537n, Lk.Bd(15n), hs, {==})
      +ht = TADD0(L, 15n, {==}, hb)
      ANDF(Hd.path_pax(SCon{c, t}), U32.is_eq(R15.tadds(L, 0), 0), NEZ(R15.tadds(L, 0), L, ht, {==}))

def XNg(c: Bool, +path: String, +name0: String, +hc: {Bool.and(c, U32.is_eq(R15.tadds(String.length(path), 0), 0)) == False{} : Bool}) -> {Ustar.pick_s(Bool.pick(Bool, c, Bool.not(U32.is_eq(R15.tadds(String.length(path), 0), 0)), False{}), Ustar.srev(Ustar.pick_s(c, Ustar.srev(path, ""), ""), ""), name0) == Ustar.pick_s(c, path, name0) : String}:
  match c:
    case True{}:
      +e1 = Equal.cong(Bool, String, z => Ustar.pick_s(Bool.not(z), Ustar.srev(Ustar.srev(path, ""), ""), name0), U32.is_eq(R15.tadds(String.length(path), 0), 0), False{}, hc)
      Equal.trans(String, Ustar.pick_s(Bool.not(U32.is_eq(R15.tadds(String.length(path), 0), 0)), Ustar.srev(Ustar.srev(path, ""), ""), name0), Ustar.srev(Ustar.srev(path, ""), ""), path, e1, PX.srr0(path))
    case False{}:
      {==}

def XSg(c: Bool, +size: U64.U64, +s: String, +size0: U64.U64, +hc: {Bool.and(c, U32.is_eq(R15.tadds(String.length(s), 0), 0)) == False{} : Bool}) -> {Bool.pick(U64.U64, Bool.pick(Bool, c, Bool.not(U32.is_eq(R15.tadds(String.length(s), 0), 0)), False{}), Bool.pick(U64.U64, c, size, U64.zero()), size0) == Bool.pick(U64.U64, c, size, size0) : U64.U64}:
  match c:
    case True{}:
      Equal.cong(Bool, U64.U64, z => Bool.pick(U64.U64, Bool.not(z), size, size0), U32.is_eq(R15.tadds(String.length(s), 0), 0), False{}, hc)
    case False{}:
      {==}

def XNM(+h: Hd.Mh, +name0: String, +ok: {RX0.mok(h) == True{} : Bool}) -> {Ustar.pick_s(R20.xhp(h), Ustar.srev(R20.xpath(h), ""), name0) == xname(h, name0) : String}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      +m1 = Arr.BP.and.l(Bool.and(Bool.and(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))), Bool.and(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)))), U32.is_eq(U32.and(mode, 4095), mode), ok)
      +m2 = Arr.BP.and.r(Bool.and(Bool.and(M.str_ok(link), M.str_ok(uname)), Bool.and(M.str_ok(gname), U32.is_lt(ns, 1000000000))), Bool.and(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname))), m1)
      +m3 = Arr.BP.and.l(Bool.and(RX0.short(path), RX0.short(link)), Bool.and(RX0.short(uname), RX0.short(gname)), m2)
      +sp = Arr.BP.and.l(RX0.short(path), RX0.short(link), m3)
      XNg(Hd.path_pax(path), path, name0, HCP(path, sp))

def XSZ(+h: Hd.Mh, +size0: U64.U64) -> {Bool.pick(U64.U64, R20.xhs(h), R20.xsize(h), size0) == xsz(h, size0) : U64.U64}:
  match h:
    case Hd.Mh{+path, +kind, +mode, +uid, +gid, +size, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
      XSg(Hd.size_big(size), size, Ustar.dec64(size), size0, HCS(size))

# (3) the member's header after the read
# a kind that is not x, g, L or K: the member
def MKg(c1: Bool, c2: Bool, c3: Bool, c4: Bool, +e1: {c1 == False{} : Bool}, +e2: {c2 == False{} : Bool}, +e3: {c3 == False{} : Bool}, +e4: {c4 == False{} : Bool}, +m: Tar.Mx, -hd: Ustar.Hdr, +n: U32, -src: Tar.Src, -f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool) -> {Tar.mt_kind(c1, c2, c3, c4, m, hd, n, src, f, o, x, v) == Tar.mt_member(m, hd, n, src, f, o, x, v) : Tar.Act}:
  match c1:
    case True{}:
      Arr.C1.Bool.clash.tf({Tar.mt_kind(True{}, c2, c3, c4, m, hd, n, src, f, o, x, v) == Tar.mt_member(m, hd, n, src, f, o, x, v) : Tar.Act}, e1)
    case False{}:
      match c2:
        case True{}:
          Arr.C1.Bool.clash.tf({Tar.mt_kind(False{}, True{}, c3, c4, m, hd, n, src, f, o, x, v) == Tar.mt_member(m, hd, n, src, f, o, x, v) : Tar.Act}, e2)
        case False{}:
          match c3:
            case True{}:
              Arr.C1.Bool.clash.tf({Tar.mt_kind(False{}, False{}, True{}, c4, m, hd, n, src, f, o, x, v) == Tar.mt_member(m, hd, n, src, f, o, x, v) : Tar.Act}, e3)
            case False{}:
              match c4:
                case True{}:
                  Arr.C1.Bool.clash.tf({Tar.mt_kind(False{}, False{}, False{}, True{}, m, hd, n, src, f, o, x, v) == Tar.mt_member(m, hd, n, src, f, o, x, v) : Tar.Act}, e4)
                case False{}:
                  {==}

# mt_member under the read: name/size h's when its records carry them
def XMEM(+h: Hd.Mh, +pad: U32, -a: Array<U32>, +name0: String, +size0: U64.U64, +kind: U32, +off: U32, +n: U32, -src: Tar.Src, -f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +ok: {RX0.mok(h) == True{} : Bool}) -> {Tar.mt_member(xhead(h, pad), Ustar.Hdr{a, name0, size0, kind, off, False{}}, n, src, f, o, x, v) == Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, xname(h, name0), xsz(h, size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)} : Tar.Act}:
  +c1 = Equal.cong(String, Tar.Act, z => Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, z, Bool.pick(U64.U64, R20.xhs(h), R20.xsize(h), size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)}, Ustar.pick_s(R20.xhp(h), Ustar.srev(R20.xpath(h), ""), name0), xname(h, name0), XNM(h, name0, ok))
  +c2 = Equal.cong(U64.U64, Tar.Act, z => Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, xname(h, name0), z, kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)}, Bool.pick(U64.U64, R20.xhs(h), R20.xsize(h), size0), xsz(h, size0), XSZ(h, size0))
  Equal.trans(Tar.Act, Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, Ustar.pick_s(R20.xhp(h), Ustar.srev(R20.xpath(h), ""), name0), Bool.pick(U64.U64, R20.xhs(h), R20.xsize(h), size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)}, Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, xname(h, name0), Bool.pick(U64.U64, R20.xhs(h), R20.xsize(h), size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)}, Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, xname(h, name0), xsz(h, size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)}, c1, c2)

# 4294967295 is above any other word: pick(is_le(4294967295, off), 4294967295, off) is off
# (word level: U32.to_nat(4294967295) is too large for the checker)
def ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, ones(p)}

def FIN(r: Cmp, bb: Bool, +h: {Cmp.is_lt(r) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(True{}, bb, r)) == False{} : Bool}:
  match r:
    case LT{}:
      h
    case EQ{}:
      match bb:
        case True{}:
          {==}
        case False{}:
          {==}
    case GT{}:
      {==}

def NLW(n: Nat, +w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, ones(n), w)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{+bb, +bt}:
          FIN(Word.cmp(p, ones(p), bt), bb, NLW(p, bt))

def WC(r: Cmp, bb: Bool, +p: Nat, +bt: Word(p), +er: {Word.cmp(p, ones(p), bt) == r : Cmp}, +h: {Cmp.is_le(Word.cmp.fin(True{}, bb, r)) == True{} : Bool}, ih: {Cmp.is_le(Word.cmp(p, ones(p), bt)) == True{} : Bool} -> {bt == ones(p) : Word(p)}) -> {WCon{bb, bt} == ones(1n+p) : Word(1n+p)}:
  match r:
    case LT{}:
      +nl = Equal.trans(Bool, Cmp.is_lt(LT{}), Cmp.is_lt(Word.cmp(p, ones(p), bt)), False{}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), LT{}, Word.cmp(p, ones(p), bt), Equal.sym(Cmp, Word.cmp(p, ones(p), bt), LT{}, er)), NLW(p, bt))
      Arr.C1.Bool.clash.tf({WCon{bb, bt} == ones(1n+p) : Word(1n+p)}, nl)
    case EQ{}:
      match bb:
        case True{}:
          +e = ih(Equal.cong(Cmp, Bool, z => Cmp.is_le(z), Word.cmp(p, ones(p), bt), EQ{}, er))
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, bt, ones(p), e)
        case False{}:
          Arr.C1.Bool.clash.ft({WCon{False{}, bt} == ones(1n+p) : Word(1n+p)}, h)
    case GT{}:
      Arr.C1.Bool.clash.ft({WCon{bb, bt} == ones(1n+p) : Word(1n+p)}, h)

def WLE(n: Nat, +w: Word(n), +h: {Cmp.is_le(Word.cmp(n, ones(n), w)) == True{} : Bool}) -> {w == ones(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+bb, +bt}:
          WC(Word.cmp(p, ones(p), bt), bb, p, bt, {==}, h, e => WLE(p, bt, e))

def PKg(b: Bool, +off: U32, +e: {U32.is_le(4294967295, off) == b : Bool}) -> {Tar.pick(b, 4294967295, off) == off : U32}:
  match b:
    case True{}:
      match off:
        case U32{+w}:
          +ew = WLE(32n, w, e)
          Equal.sym(U32, U32{w}, U32{ones(32n)}, Equal.cong(Word(32n), U32, z => U32{z}, w, ones(32n), ew))
    case False{}:
      {==}

def PKM(+off: U32) -> {Tar.pick(U32.is_le(4294967295, off), 4294967295, off) == off : U32}:
  PKg(U32.is_le(4294967295, off), off, {==})

# walk_next on a member under xs_set_kv: x_begin with the group at the
# header itself (at = 2^32 - 1 is past any header offset)
def XBEG(-a: Array<U32>, +nm: String, +sz: U64.U64, +kind: U32, +off: U32, +n: U32, +x: Tar.Xs, +kv: List<&2, Tar.Kv>, +v: Bool, +kb: {U32.is_eq(kind, Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}) -> {Tar.walk_next(1n, Ustar.Hdr{a, nm, sz, kind, off, False{}}, n, Tar.xs_set_kv(x, kv), v) == Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.xs_set_kv(x, kv), nm, sz, kind, off, n, v) : Tar.Go}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      +e1 = Equal.cong(Bool, Tar.Go, b => Tar.walk_sum(b, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, kind, v, 0n, a, nm, sz, off, n), U32.is_eq(kind, Ustar.bad_kind()), False{}, kb)
      +e2 = Equal.cong(Bool, Tar.Go, b => Tar.walk_emit(b, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, kind, v, 0n, a, nm, sz, off, n), on, True{}, hon)
      +e3 = Equal.cong(U32, Tar.Go, g => Tar.x_begin(Ustar.bytes_str(a, g, (off + 512 - g : U32)), g, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, nm, sz, kind, off, n, v), Tar.pick(U32.is_le(4294967295, off), 4294967295, off), off, PKM(off))
      Equal.trans(Tar.Go, Tar.walk_sum(U32.is_eq(kind, Ustar.bad_kind()), Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, kind, v, 0n, a, nm, sz, off, n), Tar.walk_emit(on, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, kind, v, 0n, a, nm, sz, off, n), Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, nm, sz, kind, off, n, v), e1, Equal.trans(Tar.Go, Tar.walk_emit(on, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, kind, v, 0n, a, nm, sz, off, n), Tar.walk_emit(True{}, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, kind, v, 0n, a, nm, sz, off, n), Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, kv, cu, cg, uw, gw, gk}, nm, sz, kind, off, n, v), e2, e3))

# XTAIL: the member's header read after the pax data, up to x_begin
def XTAIL(+h: Hd.Mh, +pad: U32, -a: Array<U32>, +name0: String, +size0: U64.U64, +kind: U32, +off: U32, +n: U32, -src: Tar.Src, -f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +ok: {RX0.mok(h) == True{} : Bool}, +k1: {U32.is_eq(kind, 120) == False{} : Bool}, +k2: {U32.is_eq(kind, 103) == False{} : Bool}, +k3: {U32.is_eq(kind, 76) == False{} : Bool}, +k4: {U32.is_eq(kind, 75) == False{} : Bool}, +kb: {U32.is_eq(kind, Ustar.bad_kind()) == False{} : Bool}, +hon: {Tar.xs_on(x) == True{} : Bool}) -> {Tar.mt_hdr(xhead(h, pad), Ustar.Hdr{a, name0, size0, kind, off, False{}}, n, src, f, o, x, v) == Tar.AcGo{Tar.wrap(Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.xs_set_kv(x, R14.kvs(h)), xname(h, name0), xsz(h, size0), kind, off, n, v), src, f, o)} : Tar.Act}:
  +e0 = MKg(U32.is_eq(kind, 120), U32.is_eq(kind, 103), U32.is_eq(kind, 76), U32.is_eq(kind, 75), k1, k2, k3, k4, xhead(h, pad), Ustar.Hdr{a, name0, size0, kind, off, False{}}, n, src, f, o, x, v)
  +e1 = XMEM(h, pad, a, name0, size0, kind, off, n, src, f, o, x, v, ok)
  +e2 = Equal.cong(Tar.Go, Tar.Act, g => Tar.AcGo{Tar.wrap(g, src, f, o)}, Tar.walk_next(1n, Ustar.Hdr{a, xname(h, name0), xsz(h, size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.xs_set_kv(x, R14.kvs(h)), xname(h, name0), xsz(h, size0), kind, off, n, v), XBEG(a, xname(h, name0), xsz(h, size0), kind, off, n, x, R14.kvs(h), v, kb, hon))
  Equal.trans(Tar.Act, Tar.mt_kind(U32.is_eq(kind, 120), U32.is_eq(kind, 103), U32.is_eq(kind, 76), U32.is_eq(kind, 75), xhead(h, pad), Ustar.Hdr{a, name0, size0, kind, off, False{}}, n, src, f, o, x, v), Tar.mt_member(xhead(h, pad), Ustar.Hdr{a, name0, size0, kind, off, False{}}, n, src, f, o, x, v), Tar.AcGo{Tar.wrap(Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.xs_set_kv(x, R14.kvs(h)), xname(h, name0), xsz(h, size0), kind, off, n, v), src, f, o)}, e0, Equal.trans(Tar.Act, Tar.mt_member(xhead(h, pad), Ustar.Hdr{a, name0, size0, kind, off, False{}}, n, src, f, o, x, v), Tar.AcGo{Tar.wrap(Tar.walk_next(1n, Ustar.Hdr{a, xname(h, name0), xsz(h, size0), kind, off, False{}}, n, Tar.xs_set_kv(x, R14.kvs(h)), v), src, f, o)}, Tar.AcGo{Tar.wrap(Tar.x_begin(Ustar.bytes_str(a, off, (off + 512 - off : U32)), off, Tar.xs_set_kv(x, R14.kvs(h)), xname(h, name0), xsz(h, size0), kind, off, n, v), src, f, o)}, e1, e2))

# (4) x_begin's metadata: the member's header alone (d = 0) under the
# read's values is rdm
def XMS(+h: Hd.Mh, +x: Tar.Xs, +gs: String, +d: U32, +name: String, +size: U64.U64, +kind: U32, +ok: {RX0.mok(h) == True{} : Bool}, +hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>}, +hgs: {gs == Hd.m_block(h) : String}, +hd: {d == 0 : U32}) -> {Tar.x_meta(gs, d, Tar.xs_globals(gs, d, Tar.xs_set_kv(x, R14.kvs(h))), name, size, kind) == RX0.rdm(h, name, size, kind) : Hd.Mh}:
  match x:
    case Tar.Xs{+on, +stk, +defer, +root, +bad, +slash, +at, +kv0, +cu, +cg, +uw, +gw, +gk}:
      +c1 = Equal.cong(String, Hd.Mh, z => Tar.x_meta(z, d, Tar.xs_globals(z, d, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}), name, size, kind), gs, Hd.m_block(h), hgs)
      +c2 = Equal.cong(U32, Hd.Mh, z => Tar.x_meta(Hd.m_block(h), z, Tar.xs_globals(Hd.m_block(h), z, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}), name, size, kind), d, 0, hd)
      +c3 = R14.XMETA_S(h, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}, name, size, kind, ok, {==}, hg)
      Equal.trans(Hd.Mh, Tar.x_meta(gs, d, Tar.xs_globals(gs, d, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}), name, size, kind), Tar.x_meta(Hd.m_block(h), d, Tar.xs_globals(Hd.m_block(h), d, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}), name, size, kind), RX0.rdm(h, name, size, kind), c1, Equal.trans(Hd.Mh, Tar.x_meta(Hd.m_block(h), d, Tar.xs_globals(Hd.m_block(h), d, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}), name, size, kind), Tar.x_meta(Hd.m_block(h), 0, Tar.xs_globals(Hd.m_block(h), 0, Tar.Xs{on, stk, defer, root, bad, slash, 4294967295, R14.kvs(h), cu, cg, uw, gw, gk}), name, size, kind), RX0.rdm(h, name, size, kind), c2, c3))
