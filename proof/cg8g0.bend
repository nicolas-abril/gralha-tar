# tar_entries, create half, gzip (bridge-gzo 17), step 8g0: the batch end's
# STATEMENTS (types only; cg8g proves them). A batch of tar cz's run, at a
# scan/fill state (cg8e ZS/ZN) with the batch frame (T0, w0, B) at limit L:
#   bs   the batches already out (each a byte list, ghost, at &2),
#   rc   the batch's dictionary in the sink (last byte first; [] at the
#        first batch, the last 32768 bytes of the history otherwise),
#   out  the real output (last byte first): header ++ bs's non-final parts,
#   vo   the image's output: the history is rc ++ vo.
# GB(..) holds those facts; it does not mention the state, so a scan step
# keeps it. At the batch out (cg8c LXEF False: TB; LXEF True: TL, the end's
# zeros) TBET / TLET land in cg8f's PI with S the stream so far and the
# facts GF; at PNL (no parts left) PNLT goes on: the trailer (TI, with the
# end facts ENDF) or the next batch (cg8c LXF at the seeded frame, GB).
# gzs: the gz flag of a state's Bx -- the frame twin (cg3f) is about the
# image, which has no gz flag, so the run must carry it.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/crc32/crc32.bend as Crc32
import ../../bend2-libs/deflate/batches.bend as Bt
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./cr30.bend as C30
import ./cr31.bend as C31
import ./cr7.bend as C7
import ./cg1.bend as CG1
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg3s.bend as CG3S
import ./ce9.bend as CE9
import ./ce19.bend as CE19
import ./cg5c.bend as CG5C
import ./cg8c.bend as CG8C
import ./cg8f.bend as CG8F

# The gz flag
# -----------

def gzs(st: Tar.St) -> Bool:
  match st:
    case Tar.SCrHead{sc, +bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case Tar.SScan{k, sc, fuel, ob, +bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, +bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case Tar.SCRd{fuel, more, src, a, cap, pos, sc, +bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case Tar.SCPlain{src, done, sc, +bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case Tar.SCParts{parts, k, sc, +bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case Tar.SCTrail{+bx}:
      Tar.cfg_gz(Tar.bx_cfg(bx))
    case _:
      True{}

def gzt(t: Tar.Mt) -> Bool:
  match t:
    case Tar.Mt{st, r}:
      gzs(st)

# The end's zero sources (CsZero / CsDone): never before the end's zeros (TL)
# ---------------------------------------------------------------------------

def zcs(src: Tar.Cs) -> Bool:
  match src:
    case Tar.CsZero{left}:
      True{}
    case Tar.CsDone{}:
      True{}
    case _:
      False{}

def zka(k: Tar.Ka) -> Bool:
  match k:
    case Tar.KaNext{src, dw}:
      zcs(src)
    case Tar.KaTrailer{}:
      True{}

def zss(st: Tar.St) -> Bool:
  match st:
    case Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, +bx}:
      zcs(src)
    case Tar.SCRd{fuel, more, src, a, cap, pos, sc, +bx}:
      zcs(src)
    case Tar.SCPlain{src, done, sc, +bx}:
      zcs(src)
    case Tar.SCParts{parts, k, sc, +bx}:
      zka(k)
    case _:
      False{}

def zsrc(t: Tar.Mt) -> Bool:
  match t:
    case Tar.Mt{st, r}:
      zss(st)

# The batches' CRC and length (the Bx's crc / total after them)
# ------------------------------------------------------------

def crcs.go(bs: List<&2, List<&2, U32>>, +c: U32) -> U32:
  match bs:
    case Nil{}:
      c
    case Con{+b, t}:
      crcs.go(t, Crc32.list(c, b))

def crcs(+c: U32, +bs: List<&2, List<&2, U32>>) -> U32:
  crcs.go(bs, c)

def tots.go(bs: List<&2, List<&2, U32>>, +t: U32) -> U32:
  match bs:
    case Nil{}:
      t
    case Con{+b, r}:
      tots.go(r, (t + U32.from_nat(Pk.lenn(b)) : U32))

def tots(+t: U32, +bs: List<&2, List<&2, U32>>) -> U32:
  tots.go(bs, t)

# every batch holds at least 183 bytes (so 183 per batch in gzip-frame's
# size_any is at most the bytes: a U64 bound on the stream, bridge-gzo 25);
# bmf: the batches out once the batch xs is (all but the last, xs, at fin)
def bmin(bs: List<&2, List<&2, U32>>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(Nat.is_lt(182n, Pk.lenn(b)), bmin(t))

def bmf(+bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, fin: Bool) -> Bool:
  match fin:
    case True{}:
      bmin(bs)
    case False{}:
      bmin(CG1.snoc(bs, xs))

# the scan's end facts (ce14 EJ at F) once the scan is done; EJT: at a parts
# state's Sc (PNLT's premise; the run's J gives it, bridge-gzo 25)
def EJS(+sc: Tar.Sc, +w: Fs.World, +roots0: List<&2, String>) -> Type:
  @hc: {Tar.sc_done(sc) == True{} : Bool} -> Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ => {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>

def EJT(T: Tar.Mt, +w: Fs.World, +roots0: List<&2, String>) -> Type:
  match T:
    case Tar.Mt{st, r}:
      match st:
        case Tar.SCParts{parts, k, sc, +bx}:
          EJS(sc, w, roots0)
        case _:
          Unit

def DD(+level: U32, +threads: U32) -> Nat:
  U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads)))

# the frame at a batch's start: the first (no dictionary) or a seeded one
def GSD(sd: Bool, +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +base: U64.U64) -> Type:
  match sd:
    case False{}:
      Sigma<&1, &1, {rc == [] : List<&2, U32>}, _ =>
      Sigma<&1, &1, {T0 == Pk.Zt(DD(level, threads)) : Arr.D.BT}, _ =>
      Sigma<&1, &1, {w0 == 0n : Nat}, _ =>
      Sigma<&1, &1, {L == CE19.L0(level, threads) : U32}, _ =>
      {B == CG3F.K(CG3.nb(Tar.Bx{0, crcs(0, bs), tots(0, bs), base, False{}, CG5C.Cz(level, threads)})) : Tar.Bx}>>>>
    case True{}:
      Sigma<&1, &1, {Pk.lenn(rc) == 32768n : Nat}, _ =>
      Sigma<&1, &1, {T0 == Pk.packr(DD(level, threads), rc) : Arr.D.BT}, _ =>
      Sigma<&1, &1, {w0 == 8192n : Nat}, _ =>
      Sigma<&1, &1, {L == CG5C.L1(level, threads) : U32}, _ =>
      {B == CG3F.K(CG3.nb(Tar.Bx{32768, crcs(0, bs), tots(0, bs), base, False{}, CG5C.Cz(level, threads)})) : Tar.Bx}>>>>

# a batch's gz facts at its scan/fill states
def GB(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>,
    +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx) -> Type:
  Sigma<&1, &1, {Bt.batches_fit(Lk.up(bs)) == True{} : Bool}, _ =>
  Sigma<&1, &1, {bmin(bs) == True{} : Bool}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(out, []) == Lk.lapp(CG1.hdb(level), CG1.npl(level, bs, [])) : List<&2, U32>}, _ =>
  Sigma<&1, &1, {CG1.hist(bs, []) == Lk.lapp(rc, vo) : List<&2, U32>}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(R.carry(CG1.hist(bs, [])), []) == rc : List<&2, U32>}, _ =>
  Sigma<&1, &1, {BL.bytes_ok(rc) == True{} : Bool}, _ =>
  Sigma<&1, &1, U64.U64, base =>
  Sigma<&1, &1, Bool, sd =>
  GSD(sd, level, threads, bs, rc, L, T0, w0, B, base)>>>>>>>>

# The parts phase
# ---------------

# the stream so far once the batch xs's parts are out
def SB(+level: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, fin: Bool) -> List<&2, U32>:
  match fin:
    case False{}:
      Lk.lapp(CG1.hdb(level), CG1.npl(level, CG1.snoc(bs, xs), []))
    case True{}:
      Lk.lapp(CG1.hdb(level), Lk.lapp(CG1.npl(level, bs, []), CG1.bpb(level, CG1.hist(bs, []), xs, True{})))

# the end's zeros at a batch's next source: exact (the history is whole
# members, then k of the 1024 zeros; left of them to come), else nothing
def ZX(src: Tar.Cs, +acc0: List<&2, U32>, +vo0: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +sc: Tar.Sc) -> Type:
  match src:
    case Tar.CsZero{+left}:
      Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs => Sigma<&1, &1, Nat, k =>
      Sigma<&1, &1, CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
      Sigma<&1, &1, {Tar.sc_done(sc) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ =>
      Sigma<&1, &1, {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, k) : List<&2, U32>}, _ =>
      {Nat.add(k, U32.to_nat(left)) == 1024n : Nat}>>>>>>>>
    case Tar.CsDone{}:
      Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs =>
      Sigma<&1, &1, CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
      Sigma<&1, &1, {Tar.sc_done(sc) == True{} : Bool}, _ =>
      Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ =>
      Sigma<&1, &1, {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}, _ =>
      {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, 1024n) : List<&2, U32>}>>>>>>
    case _:
      Unit

# per k: the last batch (fin, KaTrailer) or another (KaNext: the carried
# dictionary dw, from the sink acc0); the image's facts at its SCPlain
# after the batch out (ce9 OS; image output acc0 ++ vo0)
def GK(fin: Bool, k: Tar.Ka, +sc: Tar.Sc, +bxi: Tar.Bx, +acc0: List<&2, U32>, +vo0: List<&2, U32>, +fds: List<&2, M.Fd>,
    +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +L: U32) -> Type:
  match fin:
    case True{}:
      match k:
        case Tar.KaTrailer{}:
          Sigma<&1, &1, List<&2, CE1.Mm>, ms =>
          Sigma<&1, &1, {Lk.rev_onto(List.append(&2, U32, acc0, vo0), []) == CE2.plain(ms, 1024n) : List<&2, U32>}, _ =>
          Sigma<&1, &1, {CE2.rdall(ms) == M.entries(w, roots0) : List<&2, Fs.Xe>}, _ =>
          Sigma<&1, &1, {CE21.msok(ms) == True{} : Bool}, _ =>
          Sigma<&1, &1, U64.U64, T => Sigma<&1, &1, {T == U64.add(Tar.arch_cap(), U64.U64{1, 0}) : U64.U64}, _ => {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(T)) == True{} : Bool}>>>>>>
        case Tar.KaNext{src, dw}:
          Empty
    case False{}:
      match k:
        case Tar.KaTrailer{}:
          Empty
        case Tar.KaNext{src, dw}:
          Sigma<&1, &1, {dw == Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(acc0), []))) : Array<U32>}, _ =>
          Sigma<&1, &1, {Nat.is_lt(Pk.lenn(acc0), 32768n) == False{} : Bool}, _ =>
          Sigma<&1, &1, {BL.bytes_ok(acc0) == True{} : Bool}, _ =>
          Sigma<&1, &1, CE9.OS(w, roots0, CE19.C0(level, threads), DD(level, threads), L, Tar.SCPlain{src, False{}, sc, bxi}, Tar.AArr{Array.new(U32, 2n, 0)}, List.append(&2, U32, acc0, vo0), fds), _ =>
          ZX(src, acc0, vo0, w, roots0, sc)>>>>

# the facts the parts phase carries (cg8f FT)
def GF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, fin: Bool, +w: Fs.World, +roots0: List<&2, String>, +L: U32) -> CG8F.FT():
  k => sc => bx => ps => inp => th => tr => ms => log =>
  Sigma<&1, &1, {Tar.bx_cfg(bx) == CG5C.Cz(level, threads) : Tar.Cfg}, _ =>
  Sigma<&1, &1, {Tar.bx_crc(bx) == crcs(0, CG1.snoc(bs, xs)) : U32}, _ =>
  Sigma<&1, &1, {Tar.bx_total(bx) == tots(0, CG1.snoc(bs, xs)) : U32}, _ =>
  Sigma<&1, &1, {Bt.batches_fit(Lk.up(CG1.snoc(bs, xs))) == True{} : Bool}, _ =>
  Sigma<&1, &1, {bmf(bs, xs, fin) == True{} : Bool}, _ =>
  Sigma<&1, &1, List<&2, U32>, acc0 => Sigma<&1, &1, List<&2, U32>, vo0 =>
  Sigma<&1, &1, {CG1.hist(CG1.snoc(bs, xs), []) == List.append(&2, U32, acc0, vo0) : List<&2, U32>}, _ =>
  Sigma<&1, &1, Tar.Bx, bxi => Sigma<&1, &1, List<&2, M.Fd>, fds =>
  Sigma<&1, &1, {ps == M.Ps{w, fds} : M.Ps}, _ =>
  GK(fin, k, sc, bxi, acc0, vo0, fds, w, roots0, level, threads, L)>>>>>>>>>>>

# The run's step outcome with the end's facts (bridge-gzo 21)
# ---------------------------------------------------------

# the scan's end at the TL point (ce9 OZ's premise): the history before the
# end's zeros, image output vo then the sink acc, is whole members
def PRE(+w: Fs.World, +roots0: List<&2, String>, +vo: List<&2, U32>, +acc: List<&2, U32>, +sc: Tar.Sc) -> Type:
  Sigma<&1, &1, List<&2, CE1.Mm>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, xs =>
  Sigma<&1, &1, CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), _ =>
  Sigma<&1, &1, {Tar.sc_done(sc) == True{} : Bool}, _ =>
  Sigma<&1, &1, {Lk.rev_onto(vo, Lk.rev_onto(acc, [])) == CE2.tarb(ms) : List<&2, U32>}, _ =>
  Sigma<&1, &1, {Tar.sc_tot(sc) == C7.rtot(CE9.F(w, roots0)) : U64.U64}, _ =>
  {C7.rfit(CE9.F(w, roots0)) == True{} : Bool}>>>>>>

# (TL) cg8c LXEF True's conjuncts and PRE at its acc / sc
def LXT(-tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  Sigma<&1, &1, Nat, fuel => Sigma<&1, &1, List<&2, U32>, acc => Sigma<&1, &1, U32, pp => Sigma<&1, &1, Tar.Sc, sc => Sigma<&1, &1, Tar.Bx, bx =>
    Sigma<&1, &1, {tm == Tar.m_turn(CG3.TG(fuel, Pk.packr(U32.to_nat(Tar.cfg_depth(C)), acc), U32.shln(1, U32.to_nat(Tar.cfg_depth(C))), pp, sc, bx), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}) : Tar.Mt}, _ =>
    Sigma<&1, &1, CG3S.SNKF(U32.to_nat(Tar.cfg_depth(C)), L, acc, pp), _ =>
    Sigma<&1, &1, {Nat.is_lt(0n, fuel) == True{} : Bool}, _ =>
    Sigma<&1, &1, CE9.OM(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.m_turn(CG3.TG(fuel, Pk.packr(U32.to_nat(Tar.cfg_depth(C)), acc), U32.shln(1, U32.to_nat(Tar.cfg_depth(C))), pp, sc, CG3.nb(bx)), Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log})), _ =>
    Sigma<&1, &1, CG3F.FG(CG3.TG(fuel, Pk.packr(U32.to_nat(Tar.cfg_depth(C)), acc), U32.shln(1, U32.to_nat(Tar.cfg_depth(C))), pp, sc, CG3.nb(bx)), U32.to_nat(Tar.cfg_depth(C)), T0, w0, L, B, U), _ =>
    Sigma<&1, &1, PRE(w, roots0, vo, acc, sc), _ =>
    {Nat.is_lt(w0, 1n+Pk.q4(U32.to_nat(pp))) == True{} : Bool}>>>>>>>>>>>

# cg8c LXEF / LXSF / LXF with PRE at TL and, elsewhere, no zero source yet
def LXEP(e: Bool, -tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  match e:
    case False{}:
      Sigma<&1, &1, CG8C.LXEF(False{}, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U), _ => {zsrc(tm) == False{} : Bool}>
    case True{}:
      LXT(tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U)

def LXSFP(s: Bool, tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  match s:
    case False{}:
      Sigma<&1, &1, CG8C.LXSF(False{}, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U), _ => {zsrc(tm) == False{} : Bool}>
    case True{}:
      Sigma<&1, &1, Bool, e => LXEP(e, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U)>

def LXFP(tm: Tar.Mt, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  Sigma<&1, &1, Bool, s => LXSFP(s, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U)>

# cg8e ZS (a scan / fill state) and ZN with LXFP
def ZSF(T: Tar.Mt, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
    CG8C.LXSF(False{}, T, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U)>>>>>>

def ZNP(T: Tar.Mt, +out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
    LXFP(T, ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L, T0, w0, B, U)>>>>>>

# The batch out
# -------------

def TBO(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, -tm: Tar.Mt, +w: Fs.World, +roots0: List<&2, String>, +L: U32) -> Type:
  Sigma<&1, &1, List<&2, U32>, xs => Sigma<&1, &1, Bool, fin =>
  CG8F.PI(tm, SB(level, bs, xs, fin), GF(level, threads, bs, xs, fin, w, roots0, L))>>

# (TB) a full batch out, at cg8c LXEF False
def TBET() -> Type:
  @level: U32 -> @threads: U32 -> @bs: List<&2, List<&2, U32>> -> @rc: List<&2, U32> -> @out: List<&2, U32> -> @vo: List<&2, U32> ->
  @w: Fs.World -> @roots0: List<&2, String> -> @L: U32 -> @T0: Arr.D.BT -> @w0: Nat -> @B: Tar.Bx -> @U: Nat ->
  @tm: Tar.Mt -> @ps: M.Ps -> @inp: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @ms: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> ->
  @g: GB(level, threads, bs, rc, out, vo, L, T0, w0, B) ->
  @hz: {gzt(tm) == True{} : Bool} ->
  @hnz: {zsrc(tm) == False{} : Bool} ->
  @x: CG8C.LXEF(False{}, tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U) ->
  TBO(level, threads, bs, tm, w, roots0, L)

# (TL) the end's zeros, at cg8c LXEF True
def TLET() -> Type:
  @level: U32 -> @threads: U32 -> @bs: List<&2, List<&2, U32>> -> @rc: List<&2, U32> -> @out: List<&2, U32> -> @vo: List<&2, U32> ->
  @w: Fs.World -> @roots0: List<&2, String> -> @L: U32 -> @T0: Arr.D.BT -> @w0: Nat -> @B: Tar.Bx -> @U: Nat ->
  @tm: Tar.Mt -> @ps: M.Ps -> @inp: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @ms: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> ->
  @g: GB(level, threads, bs, rc, out, vo, L, T0, w0, B) ->
  @hz: {gzt(tm) == True{} : Bool} ->
  @x: LXT(tm, ps, inp, out, vo, th, tr, ms, log, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U) ->
  TBO(level, threads, bs, tm, w, roots0, L)

# No parts left
# -------------

# the last batch's end facts (GF at KaTrailer, its fields existential)
def ENDF(+level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32) -> Type:
  Sigma<&1, &1, Tar.Sc, sc => Sigma<&1, &1, Tar.Bx, bx => Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, U32, th =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
  GF(level, threads, bs, xs, True{}, w, roots0, L)(Tar.KaTrailer{}, sc, bx, ps, inp, th, tr, ms, log)>>>>>>>>

# the next batch's scan state (cg8e ZN's body) with its gz facts
def NXB(-T: Tar.Mt, +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat) -> Type:
  Sigma<&1, &1, List<&2, U32>, rc1 => Sigma<&1, &1, List<&2, U32>, out1 => Sigma<&1, &1, List<&2, U32>, vo1 => Sigma<&1, &1, Tar.Bx, B1 =>
  Sigma<&1, &1, GB(level, threads, bs, rc1, out1, vo1, CG5C.L1(level, threads), Pk.packr(DD(level, threads), rc1), 8192n, B1), _ =>
  Sigma<&1, &1, M.Ps, ps => Sigma<&1, &1, List<&2, U32>, inp => Sigma<&1, &1, U32, th => Sigma<&1, &1, List<&2, Ft.Ev>, tr => Sigma<&1, &1, List<&2, Fs.Mut>, ms => Sigma<&1, &1, List<&2, Fs.Xe>, log =>
  LXFP(T, ps, inp, out1, vo1, th, tr, ms, log, w, roots0, CE19.C0(level, threads), CG5C.L1(level, threads), Pk.packr(DD(level, threads), rc1), 8192n, B1, U)>>>>>>>>>>>

# a next batch: before the end's zeros, its first state (NXB); in them
# (the seed's source CsZero / CsDone), at once the last batch's parts
def PNF(b: Bool, -T: Tar.Mt, +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat) -> Type:
  match b:
    case True{}:
      NXB(Tar.m_run(0n, T), level, threads, CG1.snoc(bs, xs), w, roots0, U)
    case False{}:
      Sigma<&1, &1, List<&2, U32>, xs2 =>
      CG8F.PI(Tar.m_run(0n, T), SB(level, CG1.snoc(bs, xs), xs2, True{}), GF(level, threads, CG1.snoc(bs, xs), xs2, True{}, w, roots0, CG5C.L1(level, threads)))>

def PNO(fin: Bool, -T: Tar.Mt, +level: U32, +threads: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +L: U32, +U: Nat) -> Type:
  match fin:
    case True{}:
      Sigma<&1, &1, ENDF(level, threads, bs, xs, w, roots0, L), _ =>
      CG8F.TI(Tar.m_run(0n, T), Lk.lapp(SB(level, bs, xs, True{}), CG1.trb(crcs(0, CG1.snoc(bs, xs)), tots(0, CG1.snoc(bs, xs)))), GF(level, threads, bs, xs, True{}, w, roots0, L))>
    case False{}:
      Sigma<&1, &1, Bool, b => PNF(b, T, level, threads, bs, xs, w, roots0, U)>

# at PNL: the trailer appended (fin) or the next batch seeded
def PNLT() -> Type:
  @level: U32 -> @threads: U32 -> @bs: List<&2, List<&2, U32>> -> @xs: List<&2, U32> -> @fin: Bool ->
  @w: Fs.World -> @roots0: List<&2, String> -> @L: U32 -> @U: Nat -> @eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat} -> @T: Tar.Mt ->
  @hi: {C30.im(C31.mst(T)) == True{} : Bool} ->
  @hej: EJT(T, w, roots0) ->
  @x: CG8F.PNL(T, SB(level, bs, xs, fin), GF(level, threads, bs, xs, fin, w, roots0, L)) ->
  PNO(fin, T, level, threads, bs, xs, w, roots0, L, U)

# the first batch's GB (at cg8d GSTARTF's frame; out: cg8f START's header)
def GB0T() -> Type:
  @level: U32 -> @threads: U32 -> @out: List<&2, U32> -> @hS: {Lk.rev_onto(out, []) == CG1.hdb(level) : List<&2, U32>} ->
  GB(level, threads, [], [], out, [], CE19.L0(level, threads), Pk.Zt(DD(level, threads)), 0n, CG3F.K(CG3.nb(Tar.Bx{0, 0, 0, U64.zero(), False{}, CG5C.Cz(level, threads)})))
