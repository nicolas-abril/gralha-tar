# tar_check, part 4: the batch layer under the run invariant. A batch's
# fill (cf_go) never brings the stream to its end's zero blocks unless it
# was there already (CFZ: cfz keeps "zd(src) -> the scan is done"); the
# fill's request (CFN2), a full batch out (CBM, plain and gzip), and the
# batch states' steps hand on cr8's J.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cr9.bend as C9
import ./cr23.bend as C23
import ./cr22.bend as C22
import ./fsm1.bend as F1
import ./fsm11.bend as F11
import ../fst.bend as Ft
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../hdr.bend as Hs
import ../../bend2-libs/deflate/deflate.bend as Deflate
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# what a fill's result keeps of "the stream in its zero blocks -> D"
def cfz(cf: Tar.Cf, +D: Bool) -> Type:
  match cf:
    case Tar.CfNeed{fuel, more, src, fd, at, a, start, n, cap, pos, path}:
      {C8.imp(C8.zd(src), D) == True{} : Bool}
    case Tar.CfScan{fuel, ob}:
      Unit
    case Tar.CfFull{src, ob, fin}:
      Sigma<&1, &1, {C8.imp(C8.zd(src), D) == True{} : Bool}, _ => {C8.imp(fin, D) == True{} : Bool}>

def ZND(c: Bool, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String) -> {C8.zd(Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsData{fd, size, at, path})) == False{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def ZCA(fits: Bool, +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String) -> {C8.zd(Tar.cs_after(fits, h, len, fd, size, path)) == False{} : Bool}:
  match fits:
    case False{}:
      {==}
    case True{}:
      ZND(U64.is_zero(size), fd, size, U64.zero(), path)

def ZPD(c: Bool, +x: U32, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String) -> {C8.zd(Bool.pick(Tar.Cs, c, Tar.CsPad{x}, Tar.CsData{fd, size, at, path})) == False{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def ZNP(c: Bool, +x: U32) -> {C8.zd(Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsPad{x})) == False{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def ZDZ(c: Bool, +x: U32) -> {C8.zd(Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{x})) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def IMPF(+a: Bool, +D: Bool, +h: {a == False{} : Bool}) -> {C8.imp(a, D) == True{} : Bool}:
  Equal.cong(Bool, Bool, z => C8.imp(z, D), a, False{}, h)

# the fill, by its result: any P that holds of every result keeping cfz
# what a fill's result keeps of the stream's data reads (cr8's DI): a
# read's answer in full, and DI of the stream after it
def cfd(cf: Tar.Cf, +w: Fs.World, +fds: List<&2, M.Fd>) -> Type:
  match cf:
    case Tar.CfNeed{fuel, more, src, +fd, +at, a, start, +n, cap, pos, path}:
      Sigma<&1, &1, C8.DI(w, fds, src), _ => {Tar.llen(M.pread(M.Ps{w, fds}, U32.to_nat(fd), U64.to_nat(at), U32.to_nat(n)), 0) == n : U32}>
    case Tar.CfScan{fuel, ob}:
      Unit
    case Tar.CfFull{src, ob, fin}:
      C8.DI(w, fds, src)

def DUN(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +x: U32) -> C8.DI(w, fds, Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsPad{x})):
  match c:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def DUZ(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +x: U32) -> C8.DI(w, fds, Bool.pick(Tar.Cs, c, Tar.CsDone{}, Tar.CsZero{x})):
  match c:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def CFZK(fuel: Nat, more: Bool, src: Tar.Cs, ob: Words.Sink, +limit: U32, +D: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, -P: Tar.Cf -> Type, k: @cf: Tar.Cf -> @hz: cfz(cf, D) -> @hd: cfd(cf, w, fds) -> P(cf),
    +hz: {C8.imp(C8.zd(src), D) == True{} : Bool}, hd: C8.DI(w, fds, src)) -> P(Tar.cf_go(fuel, more, src, ob, limit)):
  match fuel:
    case 0n:
      match more:
        case False{}:
          match src:
            case Tar.CsDone{}:
              k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hz, hz), hd)
            case Tar.CsNext{}:
              k(Tar.CfFull{Tar.CsNext{}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsHead{+h, +len, +fd, +size, +path}:
              k(Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsData{+fd, +size, +at, +path}:
              k(Tar.CfFull{Tar.CsData{fd, size, at, path}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsPad{+left}:
              k(Tar.CfFull{Tar.CsPad{left}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsZero{+left}:
              k(Tar.CfFull{Tar.CsZero{left}, ob, False{}}, (hz, {==}), hd)
        case True{}:
          match src:
            case Tar.CsDone{}:
              k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hz, hz), hd)
            case Tar.CsNext{}:
              k(Tar.CfFull{Tar.CsNext{}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsHead{+h, +len, +fd, +size, +path}:
              k(Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsData{+fd, +size, +at, +path}:
              k(Tar.CfFull{Tar.CsData{fd, size, at, path}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsPad{+left}:
              k(Tar.CfFull{Tar.CsPad{left}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsZero{+left}:
              k(Tar.CfFull{Tar.CsZero{left}, ob, False{}}, (hz, {==}), hd)
    case 1n+p:
      match more:
        case False{}:
          match src:
            case Tar.CsDone{}:
              k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hz, hz), hd)
            case Tar.CsNext{}:
              k(Tar.CfFull{Tar.CsNext{}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsHead{+h, +len, +fd, +size, +path}:
              k(Tar.CfFull{Tar.CsHead{h, len, fd, size, path}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsData{+fd, +size, +at, +path}:
              k(Tar.CfFull{Tar.CsData{fd, size, at, path}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsPad{+left}:
              k(Tar.CfFull{Tar.CsPad{left}, ob, False{}}, (hz, {==}), hd)
            case Tar.CsZero{+left}:
              k(Tar.CfFull{Tar.CsZero{left}, ob, False{}}, (hz, {==}), hd)
        case True{}:
          match src:
            case Tar.CsDone{}:
              k(Tar.CfFull{Tar.CsDone{}, ob, True{}}, (hz, hz), hd)
            case Tar.CsNext{}:
              k(Tar.CfScan{p, ob}, Unit{}, Unit{})
            case Tar.CsHead{+h, +len, +fd, +size, +path}:
              match ob:
                case Words.Sink{a, cap, +pos}:
                  +next = (pos + len : U32)
                  +fits = U32.is_le(next, limit)
                  CFZK(p, Bool.and(fits, U32.is_lt(next, limit)), Tar.cs_after(fits, h, len, fd, size, path), Tar.cs_put(fits, h, Words.Sink{a, cap, pos}), limit, D, w, fds, P, k,
                    IMPF(C8.zd(Tar.cs_after(fits, h, len, fd, size, path)), D, ZCA(fits, h, len, fd, size, path)), C23.DCA(fits, w, fds, h, len, fd, size, path, hd))
            case Tar.CsData{+fd, +size, +at, +path}:
              match ob:
                case Words.Sink{a, cap, +pos}:
                  +take = U64.clamp(U64.sub(size, at), (limit - pos : U32))
                  +next_at = U64.add_u32(at, take)
                  +next_pos = (pos + take : U32)
                  k(Tar.CfNeed{p, U32.is_lt(next_pos, limit), Bool.pick(Tar.Cs, U64.eq(next_at, size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, next_at, path}), fd, at, a, pos, take, cap, next_pos, path},
                    IMPF(C8.zd(Bool.pick(Tar.Cs, U64.eq(next_at, size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, next_at, path})), D, ZPD(U64.eq(next_at, size), Ustar.padding(size), fd, size, next_at, path)), C23.DREAD(w, fds, fd, size, at, path, (limit - pos : U32), hd))
            case Tar.CsPad{+left}:
              match ob:
                case Words.Sink{a, cap, +pos}:
                  +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
                  +next_left = (left - take : U32)
                  +next_pos = (pos + take : U32)
                  CFZK(p, U32.is_lt(next_pos, limit), Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsNext{}, Tar.CsPad{next_left}), Words.Sink{a, cap, next_pos}, limit, D, w, fds, P, k,
                    IMPF(C8.zd(Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsNext{}, Tar.CsPad{next_left})), D, ZNP(U32.is_eq(next_left, 0), next_left)), DUN(U32.is_eq(next_left, 0), w, fds, next_left))
            case Tar.CsZero{+left}:
              match ob:
                case Words.Sink{a, cap, +pos}:
                  +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
                  +next_left = (left - take : U32)
                  +next_pos = (pos + take : U32)
                  CFZK(p, U32.is_lt(next_pos, limit), Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsDone{}, Tar.CsZero{next_left}), Words.Sink{a, cap, next_pos}, limit, D, w, fds, P, k,
                    Equal.trans(Bool, C8.imp(C8.zd(Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsDone{}, Tar.CsZero{next_left})), D), C8.imp(True{}, D), True{}, Equal.cong(Bool, Bool, z => C8.imp(z, D), C8.zd(Bool.pick(Tar.Cs, U32.is_eq(next_left, 0), Tar.CsDone{}, Tar.CsZero{next_left})), True{}, ZDZ(U32.is_eq(next_left, 0), next_left)), hz), DUZ(U32.is_eq(next_left, 0), w, fds, next_left))

# Batches out
# -----------

# the settings' output name, split off a scan point
def SPT_O(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> Sigma<&1, &1, {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, _ => C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)>:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, chk):
                  match chk:
                    case (e1, c2):
                      match c2:
                        case (e2, +e3):
                          (e3, (mfs, (xs, (hl, (ci, (e1, (e2, e3)))))))

def SPT_AFTER(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, bx: Tar.Bx, +c: U32, +nn: U32, +fds: List<&2, M.Fd>, h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.SPT(w, roots0, U, B40, B64, sc, Tar.bx_after(bx, c, nn), fds):
  match bx:
    case Tar.Bx{dict, crc, total, base, bad, cfg}:
      h

def OUT_AFTER(bx: Tar.Bx, +c: U32, +nn: U32, +e: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}) -> {Tar.cfg_out(Tar.bx_cfg(Tar.bx_after(bx, c, nn))) == "/dev/stdout" : String}:
  match bx:
    case Tar.Bx{dict, crc, total, base, bad, cfg}:
      e

def OUT_T(+bx: Tar.Bx, +e: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}) -> {String.eq(Tar.cr_out(bx), "/dev/stdout") == True{} : Bool}:
  %Equal.sym(String, Tar.cfg_out(Tar.bx_cfg(bx)), "/dev/stdout", e) : {String.eq(_, "/dev/stdout") == True{} : Bool}
  {==}

# a write to the standard output: the world as it was, the state's J
def WRS(so: Bool, r: Tar.Rb, +nm: String, ST: Tar.St, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hso: {so == True{} : Bool}, hak: @-x: Array<U32> -> {C8.ak(ST, Tar.AArr{x}) == True{} : Bool}, j: @-a: Tar.Ans -> C8.JS(w, roots0, U, B40, B64, ST, a, fds))
    -> C8.MQ(w, roots0, U, B40, B64, Tar.Mt{ST, Tar.m_wr(so, True{}, nm, r, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}):
  match so:
    case False{}:
      Arr.C1.Bool.clash.ft(C8.MQ(w, roots0, U, B40, B64, Tar.Mt{ST, Tar.m_wr(False{}, True{}, nm, r, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}), hso)
    case True{}:
      match r:
        case Tar.Rb{a, o}:
          (Tar.Mt{ST, Tar.m_wr(True{}, True{}, nm, Tar.Rb{a, o}, Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log)}, ({==}, (fds, ({==}, (hak(a), j(Tar.AArr{a}))))))

# a gzip batch's first part out (or an empty write)
def FIRST(parts: List<&1, Words.Sink>, k: Tar.Ka, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hk: {C8.kz(k, Tar.sc_done(sc)) == True{} : Bool}, +eout: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, dk: C8.DIK(w, fds, k), h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cb_first(parts, k, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match parts:
    case Nil{}:
      WRS(String.eq(Tar.cr_out(bx), "/dev/stdout"), Tar.rb_go(U32.to_nat(0), Tar.Rb{Array.new(U32, 2n, 0), []}, 0), Hs.utf8(Tar.cr_out(bx)), Tar.SCParts{[], k, sc, bx}, w, roots0, U, B40, B64, fds, inp, out, th, tr, ms, log, OUT_T(bx, eout), x => {==}, a => (dk, (h, hk)))
    case Con{sk, t}:
      match sk:
        case Words.Sink{a, cap, +pos}:
          WRS(String.eq(Tar.cr_out(bx), "/dev/stdout"), Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, []}, 0), Hs.utf8(Tar.cr_out(bx)), Tar.SCParts{t, k, sc, bx}, w, roots0, U, B40, B64, fds, inp, out, th, tr, ms, log, OUT_T(bx, eout), x => {==}, a2 => (dk, (h, hk)))

def CARRY(g: Tar.Gc, src: Tar.Cs, +dd: U32, +nn: U32, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz: {C8.imp(C8.zd(src), Tar.sc_done(sc)) == True{} : Bool}, +eout: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, di: C8.DI(w, fds, src), h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cb_carry(g, src, dd, nn, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match g:
    case Tar.Gc{a, dw}:
      FIRST(Deflate.parts_list(Deflate.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), False{}), []), Tar.KaNext{src, dw}, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, hz, eout, di, h)

def CFIN(done: Bool, a: Array<U32>, src: Tar.Cs, +dd: U32, +nn: U32, +pp: U32, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz1: {C8.imp(C8.zd(src), Tar.sc_done(sc)) == True{} : Bool}, +hz2: {C8.imp(done, Tar.sc_done(sc)) == True{} : Bool}, +eout: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, di: C8.DI(w, fds, src), h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cb_fin(done, a, src, dd, nn, pp, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match done:
    case True{}:
      FIRST(Deflate.parts_list(Deflate.compress(a, dd, nn, Tar.cfg_level(Tar.bx_cfg(bx)), True{}), []), Tar.KaTrailer{}, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, hz2, eout, Unit{}, h)
    case False{}:
      CARRY(Tar.carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, dd, nn, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, hz1, eout, di, h)

def CGZ(r: Array<U32> & U32, src: Tar.Cs, done: Bool, +dd: U32, +nn: U32, +pp: U32, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz1: {C8.imp(C8.zd(src), Tar.sc_done(sc)) == True{} : Bool}, +hz2: {C8.imp(done, Tar.sc_done(sc)) == True{} : Bool}, +eout: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, di: C8.DI(w, fds, src), h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cb_gz(r, src, done, dd, nn, pp, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match r:
    case (a, +crc):
      CFIN(done, a, src, dd, nn, pp, w, roots0, U, B40, B64, sc, Tar.bx_after(bx, crc, nn), fds, inp, out, th, tr, ms, log, hz1, hz2, OUT_AFTER(bx, crc, nn, eout), di, SPT_AFTER(w, roots0, U, B40, B64, sc, bx, crc, nn, fds, h))

# a full batch out: plain (SCPlain) or gzip'd (SCParts)
def CBM2(gz: Bool, src: Tar.Cs, ob: Words.Sink, fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz1: {C8.imp(C8.zd(src), Tar.sc_done(sc)) == True{} : Bool}, +hz2: {C8.imp(fin, Tar.sc_done(sc)) == True{} : Bool}, +eout: {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, di: C8.DI(w, fds, src), h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cb_mode(gz, src, ob, fin, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match gz:
    case False{}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          WRS(String.eq(Tar.cr_out(bx), "/dev/stdout"), Tar.rb_go(U32.to_nat(pos), Tar.Rb{a, []}, 0), Hs.utf8(Tar.cr_out(bx)), Tar.SCPlain{src, fin, sc, Tar.bx_after(bx, Tar.bx_crc(bx), pos)}, w, roots0, U, B40, B64, fds, inp, out, th, tr, ms, log, OUT_T(bx, eout), x => {==},
            a2 => (di, (SPT_AFTER(w, roots0, U, B40, B64, sc, bx, Tar.bx_crc(bx), pos, fds, h), (hz1, hz2))))
    case True{}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          CGZ(Crc32.fast(a, Tar.bx_dict(bx), (pos - Tar.bx_dict(bx) : U32), Tar.bx_crc(bx)), src, fin, Tar.bx_dict(bx), (pos - Tar.bx_dict(bx) : U32), pos, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, hz1, hz2, eout, di, h)

def CBM3(gz: Bool, src: Tar.Cs, ob: Words.Sink, fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz1: {C8.imp(C8.zd(src), Tar.sc_done(sc)) == True{} : Bool}, +hz2: {C8.imp(fin, Tar.sc_done(sc)) == True{} : Bool}, di: C8.DI(w, fds, src), q: Sigma<&1, &1, {Tar.cfg_out(Tar.bx_cfg(bx)) == "/dev/stdout" : String}, _ => C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)>) -> C8.G(w, roots0, U, B40, B64, Tar.cb_mode(gz, src, ob, fin, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match q:
    case (+eout, h):
      CBM2(gz, src, ob, fin, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, hz1, hz2, eout, di, h)

def CBM(gz: Bool, src: Tar.Cs, ob: Words.Sink, fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz1: {C8.imp(C8.zd(src), Tar.sc_done(sc)) == True{} : Bool}, +hz2: {C8.imp(fin, Tar.sc_done(sc)) == True{} : Bool}, di: C8.DI(w, fds, src), h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cb_mode(gz, src, ob, fin, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  CBM3(gz, src, ob, fin, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, hz1, hz2, di, SPT_O(w, roots0, U, B40, B64, sc, bx, fds, h))

# The fill's request
# ------------------

# imp(x, b) with b True
def IMPB(x: Bool, +b: Bool, +hb: {b == True{} : Bool}) -> {C8.imp(x, b) == True{} : Bool}:
  match x:
    case True{}:
      %Equal.sym(Bool, b, True{}, hb) : {C8.imp(True{}, _) == True{} : Bool}
      {==}
    case False{}:
      {==}

# the end's batch full (C22.CEZ): out through cb_mode
def CEK(src: Tar.Cs, ob: Words.Sink, +fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hc: {Tar.sc_done(sc) == True{} : Bool}, +hzs: {C22.zsrc(src) == True{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.CfFull{src, ob, fin}, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match src:
    case Tar.CsDone{}:
      CBM(Tar.cfg_gz(Tar.bx_cfg(bx)), Tar.CsDone{}, ob, fin, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, IMPB(True{}, Tar.sc_done(sc), hc), IMPB(fin, Tar.sc_done(sc), hc), Unit{}, h)
    case Tar.CsZero{+l}:
      CBM(Tar.cfg_gz(Tar.bx_cfg(bx)), Tar.CsZero{l}, ob, fin, w, roots0, U, B40, B64, sc, bx, fds, inp, out, th, tr, ms, log, IMPB(True{}, Tar.sc_done(sc), hc), IMPB(fin, Tar.sc_done(sc), hc), Unit{}, h)
    case Tar.CsNext{}:
      Arr.C1.Bool.clash.ft(C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.CfFull{Tar.CsNext{}, ob, fin}, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), hzs)
    case Tar.CsHead{x0, x1, x2, x3, x4}:
      Arr.C1.Bool.clash.ft(C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.CfFull{Tar.CsHead{x0, x1, x2, x3, x4}, ob, fin}, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), hzs)
    case Tar.CsData{x0, x1, x2, x3}:
      Arr.C1.Bool.clash.ft(C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.CfFull{Tar.CsData{x0, x1, x2, x3}, ob, fin}, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), hzs)
    case Tar.CsPad{x0}:
      Arr.C1.Bool.clash.ft(C8.G(w, roots0, U, B40, B64, Tar.cf_end(Tar.CfFull{Tar.CsPad{x0}, ob, fin}, sc, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), hzs)

# the scan's turn: the scan goes on, or (done) the zero blocks go in
def CFS(c: Bool, fuel: Nat, ob: Words.Sink, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +hc: {Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == c : Bool}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cf_next(Tar.CfScan{fuel, ob}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, c), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match c:
    case False{}:
      C9.SC_NEXT(w, roots0, U, B40, B64, eU, we, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, hc, h)
    case True{}:
      match ob:
        case Words.Sink{a, cap, +pos}:
          C22.CEZ(fuel, True{}, Tar.CsZero{Tar.zeros(bx, pos)}, Words.Sink{a, cap, pos}, Tar.bx_limit(bx), {==}, cf => C8.G(w, roots0, U, B40, B64, Tar.cf_end(cf, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}),
            src => ob2 => fin => hzs => CEK(src, ob2, fin, w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds, inp, out, th, tr, ms, log, hc, hzs, h))

# a fill's result handed on: a read (SCRead), the scan, or the batch out
def CFN2(cf: Tar.Cf, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, hz: cfz(cf, Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})), hd: cfd(cf, w, fds), h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cf_next(cf, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match cf:
    case Tar.CfNeed{fuel, more, src, +fd, +at, a, +start, +n, +cap, +pos, +path}:
      match hd:
        case (di, +el):
          +hr = Equal.trans(Bool, U32.is_eq(Tar.llen(M.pread(M.Ps{w, fds}, U32.to_nat(fd), U64.to_nat(at), U32.to_nat(n)), 0), n), U32.is_eq(n, n), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, n), Tar.llen(M.pread(M.Ps{w, fds}, U32.to_nat(fd), U64.to_nat(at), U32.to_nat(n)), 0), n, el), Nt.ueqr(n))
          (Tar.m_turn(Tar.cf_next(Tar.CfNeed{fuel, more, src, fd, at, a, start, n, cap, pos, path}, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), ({==}, (fds, ({==}, (hr, (di, (h, hz)))))))
    case Tar.CfScan{fuel, ob}:
      CFS(Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), fuel, ob, w, roots0, U, B40, B64, eU, we, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fds, inp, out, th, tr, ms, log, {==}, h)
    case Tar.CfFull{src, ob, fin}:
      match hz:
        case (+hz1, +hz2):
          CBM(Tar.cfg_gz(Tar.bx_cfg(bx)), src, ob, fin, w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds, inp, out, th, tr, ms, log, hz1, hz2, hd, h)

# a fill from a stream that is in its zero blocks only once the scan is done
def CFN(fuel: Nat, more: Bool, src: Tar.Cs, ob: Words.Sink, +limit: U32, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hz: {C8.imp(C8.zd(src), Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})) == True{} : Bool}, di: C8.DI(w, fds, src), h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.cf_next(Tar.cf_go(fuel, more, src, ob, limit), Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  CFZK(fuel, more, src, ob, limit, Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), w, fds, cf => C8.G(w, roots0, U, B40, B64, Tar.cf_next(cf, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}),
    cf => hz2 => hd => CFN2(cf, w, roots0, U, B40, B64, eU, we, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fds, inp, out, th, tr, ms, log, hz2, hd, h), hz, di)
