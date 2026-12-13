# tar_entries, create half, gzip (bridge-gzo 18), step 8h: the run
# invariant IZ of tar cz's run, by phase (ZPh), on bridge-gzo 17's batch
# facts (cg8g0: GB at a batch's scan states, SB / GF at its parts, ENDF at
# the end):
#   ZStart  T is the start (cg6 T0), with the first batch's GB;
#   ZScan   a scan/fill state: cg8e ZS with the batch's frame (C0, L, T0,
#           w0, B), GB(bs, rc, out, vo, ..), the gz flag (gzt), hBL at L;
#   ZParts  cg8f PI(T, SB(bs, xs, fin), GF(bs, xs, fin, L)): parts out;
#   ZTrail  cg8f TI at the whole stream SE(bs, xs) with ENDF;
#   ZEnd    cg8f EI (stopped) at SE(bs, xs) with ENDF.
# The batch end's lemmas (cg8g: TBET, TLET, PNLT) and the gz flag's step
# lemma (GZST: a step from a scan, batch start or parts state keeps it)
# are taken one copy per run step (Z8).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./ce19.bend as CE19
import ./cg1.bend as CG1
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg5.bend as CG5
import ./cg5c.bend as CG5C
import ./cg6.bend as CG6
import ./cg8c.bend as CG8C
import ./cg8f.bend as CG8F
import ./cg8g0.bend as G0
import ./cg8i0.bend as G0I
import ./cr31.bend as C31

# Phases
# ------

type ZPh is Data:
  ZStart{}
  ZScan{}
  ZParts{}
  ZTrail{}
  ZEnd{}

# the whole stream: the last batch's parts, then the trailer of all the batches' crc / length
def SE(+level: U32, +bs: List<&2, List<&2, U32>>, +xs: List<&2, U32>) -> List<&2, U32>:
  Lk.lapp(G0.SB(level, bs, xs, True{}), CG1.trb(G0.crcs(0, CG1.snoc(bs, xs)), G0.tots(0, CG1.snoc(bs, xs))))

# The gz flag's step lemma (mine, still to prove: a generated twin of cg3 over the create defs)
# ------------------------------------------------------------------------------------------

# the gz run's own states: the batch start, a part's append (and a scan / fill state, vs0b)
def gzp(st: Tar.St) -> Bool:
  match st:
    case Tar.SCrHead{sc, bx}:
      True{}
    case Tar.SCParts{parts, k, sc, bx}:
      True{}
    case _:
      False{}

# a step from such a state keeps the gz flag (y: a copy of the state)
def GZST() -> Type:
  @-T: Tar.Mt -> @y: Tar.Mt -> @e: {T == y : Tar.Mt} -> @hc: {Bool.or(CG5.vs0b(C31.mst(T)), gzp(C31.mst(T))) == True{} : Bool} -> @h: {G0.gzt(T) == True{} : Bool} ->
  {G0.gzt(Tar.m_run(0n, T)) == True{} : Bool}

# one run step's copies: cg8g's three lemmas, the gz flag's, and the scan /
# start steps with the end's facts (cg8i0, bridge-gzo 21), and the scan's
# end facts at the run's states (EJZT, PNLT's hej; bridge-gzo 25)
def Z8() -> Type:
  Sigma<&1, &1, G0.TBET(), _ => Sigma<&1, &1, G0.TLET(), _ => Sigma<&1, &1, G0.PNLT(), _ => Sigma<&1, &1, GZST(), _ =>
  Sigma<&1, &1, G0I.ZSTPT(), _ => Sigma<&1, &1, G0I.STARTPT(), _ => G0I.EJZT()>>>>>>

# The invariant
# -------------

def IZP(ph: ZPh, -T: Tar.Mt, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat) -> Type:
  match ph:
    case ZStart{}:
      Sigma<&1, &1, {T == CG6.T0(w, roots0, level, threads) : Tar.Mt}, _ =>
        G0.GB(level, threads, [], [], CG8F.o0(level), [], CE19.L0(level, threads), Pk.Zt(G0.DD(level, threads)), 0n, CG3F.K(CG3.nb(Tar.Bx{0, 0, 0, U64.zero(), False{}, CG5C.Cz(level, threads)})))>
    case ZScan{}:
      Sigma<&1, &1, List<&2, List<&2, U32>>, bs => Sigma<&1, &1, List<&2, U32>, rc =>
      Sigma<&1, &1, List<&2, U32>, out => Sigma<&1, &1, List<&2, U32>, vo => Sigma<&1, &1, U32, L => Sigma<&1, &1, Arr.D.BT, T0 => Sigma<&1, &1, Nat, w0 => Sigma<&1, &1, Tar.Bx, B =>
      Sigma<&1, &1, G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B), _ =>
      Sigma<&1, &1, {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool}, _ =>
      Sigma<&1, &1, {G0.gzt(T) == True{} : Bool}, _ =>
      Sigma<&1, &1, {G0.zsrc(T) == False{} : Bool}, _ =>
        G0.ZSF(T, out, vo, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U)>>>>>>>>>>>>
    case ZParts{}:
      Sigma<&1, &1, List<&2, List<&2, U32>>, bs => Sigma<&1, &1, List<&2, U32>, xs => Sigma<&1, &1, Bool, fin => Sigma<&1, &1, U32, L =>
        CG8F.PI(T, G0.SB(level, bs, xs, fin), G0.GF(level, threads, bs, xs, fin, w, roots0, L))>>>>
    case ZTrail{}:
      Sigma<&1, &1, List<&2, List<&2, U32>>, bs => Sigma<&1, &1, List<&2, U32>, xs => Sigma<&1, &1, U32, L =>
      Sigma<&1, &1, G0.ENDF(level, threads, bs, xs, w, roots0, L), _ =>
        CG8F.TI(T, SE(level, bs, xs), G0.GF(level, threads, bs, xs, True{}, w, roots0, L))>>>>
    case ZEnd{}:
      Sigma<&1, &1, List<&2, List<&2, U32>>, bs => Sigma<&1, &1, List<&2, U32>, xs => Sigma<&1, &1, U32, L =>
      Sigma<&1, &1, G0.ENDF(level, threads, bs, xs, w, roots0, L), _ =>
        CG8F.EI(T, SE(level, bs, xs))>>>>

def IZ(-T: Tar.Mt, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat) -> Type:
  Sigma<&1, &1, ZPh, ph => IZP(ph, T, w, roots0, level, threads, U)>

# TBO (a batch out, at the same state) is ZParts
def TBZ(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat, +bs: List<&2, List<&2, U32>>, -T: Tar.Mt, +L: U32,
    r: G0.TBO(level, threads, bs, T, w, roots0, L)) -> IZ(T, w, roots0, level, threads, U):
  match r:
    case (+xs, (fin, pi)):
      (ZParts{}, (bs, (xs, (fin, (L, pi)))))

def ZNI4(e: Bool, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat,
    +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, T: Tar.Mt,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    x: G0.LXEP(e, T, ps, inp, out, vo, th, tr, mu, log, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U),
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B), +hz: {G0.gzt(T) == True{} : Bool}, tbe: G0.TBET(), tle: G0.TLET()) -> IZ(T, w, roots0, level, threads, U):
  match e:
    case False{}:
      match x:
        case (lx, +hnz):
          TBZ(w, roots0, level, threads, U, bs, T, L, tbe(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, T, ps, inp, th, tr, mu, log, g, hz, hnz, lx))
    case True{}:
      TBZ(w, roots0, level, threads, U, bs, T, L, tle(level, threads, bs, rc, out, vo, w, roots0, L, T0, w0, B, U, T, ps, inp, th, tr, mu, log, g, hz, x))

# a batch's next state (cg8e ZN: a scan state again, or its out TB / TL by cg8g) is in IZ
def ZNI2(s: Bool, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat,
    +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, T: Tar.Mt,
    +ps: M.Ps, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    lx: G0.LXSFP(s, T, ps, inp, out, vo, th, tr, mu, log, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U),
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B),
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool},
    +hz: {G0.gzt(T) == True{} : Bool}, tbe: G0.TBET(), tle: G0.TLET()) -> IZ(T, w, roots0, level, threads, U):
  match s:
    case False{}:
      match lx:
        case (lf, +hnz):
          (ZScan{}, (bs, (rc, (out, (vo, (L, (T0, (w0, (B, (g, (hBL, (hz, (hnz, (ps, (inp, (th, (tr, (mu, (log, lf)))))))))))))))))))
    case True{}:
      match lx:
        case (e, x):
          ZNI4(e, w, roots0, level, threads, U, bs, rc, out, vo, L, T0, w0, B, T, ps, inp, th, tr, mu, log, x, g, hz, tbe, tle)

def ZNI(+w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat,
    +bs: List<&2, List<&2, U32>>, +rc: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +L: U32, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, T: Tar.Mt,
    zn: G0.ZNP(T, out, vo, w, roots0, CE19.C0(level, threads), L, T0, w0, B, U),
    g: G0.GB(level, threads, bs, rc, out, vo, L, T0, w0, B),
    +hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(CE19.C0(level, threads))))) == True{} : Bool},
    +hz: {G0.gzt(T) == True{} : Bool}, tbe: G0.TBET(), tle: G0.TLET()) -> IZ(T, w, roots0, level, threads, U):
  match zn:
    case (+ps, (+inp, (+th, (+tr, (+mu, (+log, (s, lx))))))):
      ZNI2(s, w, roots0, level, threads, U, bs, rc, out, vo, L, T0, w0, B, T, ps, inp, th, tr, mu, log, lx, g, hBL, hz, tbe, tle)
