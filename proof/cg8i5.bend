# tar_entries, create half, gzip (bridge-gzo 28), step 8i5: the end's zeros
# always leave a zero source, so LXF + zsrc False is LXFP.
#   ZGO   cf_go from a zero source (CsZero / CsDone) ends CfFull with one;
#   ZTG   zsrc(m_turn(TG(..), mw)) == True: cf_zero's fill, then cb_mode at
#         a zero source (SCPlain{s, ..}, or SCParts with KaNext{s, ..} /
#         KaTrailer) -- cg8i2 ZCM's twin with True;
#   ADDZ  cg8c LXF(tm) and zsrc(tm) == False give cg8g0 LXFP(tm): LXF's TL
#         case (tm a TG move) clashes with ZTG.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fst.bend as Ft
import ../fsm.bend as M
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/deflate/deflate.bend as Deflate
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ./cg3.bend as CG3
import ./cg8c.bend as CG8C
import ./cg8g0.bend as G0

# A fill result with a zero source
def ZF(cf: Tar.Cf) -> Bool:
  match cf:
    case Tar.CfFull{src, ob, fin}:
      G0.zcs(src)
    case _:
      False{}

def ZPK(c: Bool, +n: U32) -> {G0.zcs(Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{n})) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def ZGO(fuel: Nat, more: Bool, s: Tar.Cs, ob: Words.Sink, +limit: U32, +hs: {G0.zcs(s) == True{} : Bool})
    -> {ZF(Tar.cf_go(fuel, more, s, ob, limit)) == True{} : Bool}:
  match fuel:
    case 0n:
      match more:
        case True{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{left}:
              {==}
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, True{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, True{}, Tar.CsHead{h, len, fd, size, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, True{}, Tar.CsData{fd, size, at, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, True{}, Tar.CsPad{left}, ob, limit)) == True{} : Bool}, hs)
        case False{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{left}:
              {==}
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, False{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, False{}, Tar.CsHead{h, len, fd, size, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, False{}, Tar.CsData{fd, size, at, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(0n, False{}, Tar.CsPad{left}, ob, limit)) == True{} : Bool}, hs)
    case 1n+p:
      match more:
        case False{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{left}:
              {==}
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, False{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, False{}, Tar.CsHead{h, len, fd, size, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, False{}, Tar.CsData{fd, size, at, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, False{}, Tar.CsPad{left}, ob, limit)) == True{} : Bool}, hs)
        case True{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{+left}:
              match ob:
                case Words.Sink{a, +cap, +pos}:
                  +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
                  ZGO(p, U32.is_lt((pos + take : U32), limit), Bool.pick(Tar.Cs, U32.is_eq((left - take : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - take : U32)}),
                    Words.Sink{a, cap, (pos + take : U32)}, limit, ZPK(U32.is_eq((left - take : U32), 0), (left - take : U32)))
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, True{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsHead{h, len, fd, size, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, True{}, Tar.CsHead{h, len, fd, size, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsData{fd, size, at, path}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, True{}, Tar.CsData{fd, size, at, path}, ob, limit)) == True{} : Bool}, hs)
            case Tar.CsPad{left}:
              Arr.C1.Bool.clash.ft({ZF(Tar.cf_go(1n+p, True{}, Tar.CsPad{left}, ob, limit)) == True{} : Bool}, hs)

# cb_mode at a zero source (cg8i2 ZCF..ZCM with True)
def ZCFT(parts: List<&1, Words.Sink>, -k: Tar.Ka, sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw, +hk: {G0.zka(k) == True{} : Bool})
    -> {G0.zsrc(Tar.m_turn(Tar.cb_first(parts, k, sc, bx), mw)) == True{} : Bool}:
  match parts:
    case Nil{}:
      hk
    case Con{Words.Sink{a, cap, pos}, t}:
      hk

def ZCCT(g: Tar.Gc, -s: Tar.Cs, +dd: U32, +nn: U32, sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw, +hs: {G0.zcs(s) == True{} : Bool})
    -> {G0.zsrc(Tar.m_turn(Tar.cb_carry(g, s, dd, nn, sc, bx), mw)) == True{} : Bool}:
  match g:
    case Tar.Gc{a, dw}:
      ZCFT(Deflate.parts_list(Deflate.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), False{}), []), Tar.KaNext{s, dw}, sc, bx, mw, hs)

def ZFNT(fin: Bool, a: Array<U32>, -s: Tar.Cs, +dd: U32, +nn: U32, +pp: U32, sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw, +hs: {G0.zcs(s) == True{} : Bool})
    -> {G0.zsrc(Tar.m_turn(Tar.cb_fin(fin, a, s, dd, nn, pp, sc, bx), mw)) == True{} : Bool}:
  match fin:
    case True{}:
      ZCFT(Deflate.parts_list(Deflate.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), True{}), []), Tar.KaTrailer{}, sc, bx, mw, {==})
    case False{}:
      ZCCT(Tar.carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), s, dd, nn, sc, bx, mw, hs)

def ZGZT(r: Array<U32> & U32, -s: Tar.Cs, fin: Bool, +dd: U32, +nn: U32, +pp: U32, sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw, +hs: {G0.zcs(s) == True{} : Bool})
    -> {G0.zsrc(Tar.m_turn(Tar.cb_gz(r, s, fin, dd, nn, pp, sc, bx), mw)) == True{} : Bool}:
  match r:
    case (a, crc):
      ZFNT(fin, a, s, dd, nn, pp, sc, Tar.bx_after(bx, crc, nn), mw, hs)

def ZCMT(gz: Bool, -s: Tar.Cs, ob: Words.Sink, fin: Bool, sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw, +hs: {G0.zcs(s) == True{} : Bool})
    -> {G0.zsrc(Tar.m_turn(Tar.cb_mode(gz, s, ob, fin, sc, bx), mw)) == True{} : Bool}:
  match gz:
    case False{}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          hs
    case True{}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          ZGZT(Crc32.fast(a, Tar.bx_dict(bx), (pos - Tar.bx_dict(bx) : U32), Tar.bx_crc(bx)), s, fin, Tar.bx_dict(bx), (pos - Tar.bx_dict(bx) : U32), pos, sc, bx, mw, hs)

def ZEND(cf: Tar.Cf, sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw, +h: {ZF(cf) == True{} : Bool})
    -> {G0.zsrc(Tar.m_turn(Tar.cf_end(cf, sc, bx), mw)) == True{} : Bool}:
  match cf:
    case Tar.CfFull{src, ob, fin}:
      ZCMT(Tar.cfg_gz(Tar.bx_cfg(bx)), src, ob, fin, sc, bx, mw, h)
    case Tar.CfNeed{f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10}:
      Arr.C1.Bool.clash.ft({G0.zsrc(Tar.m_turn(Tar.cf_end(Tar.CfNeed{f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10}, sc, bx), mw)) == True{} : Bool}, h)
    case Tar.CfScan{f0, f1}:
      Arr.C1.Bool.clash.ft({G0.zsrc(Tar.m_turn(Tar.cf_end(Tar.CfScan{f0, f1}, sc, bx), mw)) == True{} : Bool}, h)

def ZTG(+fuel: Nat, +t: Arr.D.BT, +cap: U32, +pos: U32, +sc: Tar.Sc, +bx: Tar.Bx, -mw: Tar.Mw)
    -> {G0.zsrc(Tar.m_turn(CG3.TG(fuel, t, cap, pos, sc, bx), mw)) == True{} : Bool}:
  ZEND(Tar.cf_zero(fuel, Words.Sink{Arr.AR.toArr(t), cap, pos}, bx), sc, bx, mw,
    ZGO(fuel, True{}, Tar.CsZero{Tar.zeros(bx, pos)}, Words.Sink{Arr.AR.toArr(t), cap, pos}, Tar.bx_limit(bx), {==}))

# LXF + zsrc False -> LXFP
# ----------------------

def ADZ2(e: Bool, -tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, r: CG8C.LXEF(e, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U), +hz: {G0.zsrc(tm) == False{} : Bool})
    -> G0.LXEP(e, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U):
  match e:
    case False{}:
      (r, hz)
    case True{}:
      match r:
        case (+fuel, (+acc, (+pp, (+sc, (+bx, (+eq, rest)))))):
          Arr.C1.Bool.clash.ft(G0.LXEP(True{}, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U),
            Equal.trans(Bool, False{}, G0.zsrc(tm), True{}, Equal.sym(Bool, G0.zsrc(tm), False{}, hz),
              Equal.trans(Bool, G0.zsrc(tm), G0.zsrc(Tar.m_turn(CG3.TG(fuel, Pk.packr(U32.to_nat(Tar.cfg_depth(C)), acc), U32.shln(1, U32.to_nat(Tar.cfg_depth(C))), pp, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log})), True{},
                Equal.cong(Tar.Mt, Bool, t => G0.zsrc(t), tm, Tar.m_turn(CG3.TG(fuel, Pk.packr(U32.to_nat(Tar.cfg_depth(C)), acc), U32.shln(1, U32.to_nat(Tar.cfg_depth(C))), pp, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), eq),
                ZTG(fuel, Pk.packr(U32.to_nat(Tar.cfg_depth(C)), acc), U32.shln(1, U32.to_nat(Tar.cfg_depth(C))), pp, sc, bx, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))))

def ADZ1(s: Bool, tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, r: CG8C.LXSF(s, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U), +hz: {G0.zsrc(tm) == False{} : Bool})
    -> G0.LXSFP(s, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U):
  match s:
    case False{}:
      (r, hz)
    case True{}:
      match r:
        case (+e, r2):
          (e, ADZ2(e, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U, r2, hz))

def ADDZ(tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat, lx: CG8C.LXF(tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U), +hz: {G0.zsrc(tm) == False{} : Bool})
    -> G0.LXFP(tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U):
  match lx:
    case (+s, r):
      (s, ADZ1(s, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U, r, hz))
