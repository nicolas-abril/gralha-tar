# tar_entries, create half, gzip (bridge-gzo 27), step 8j: EJZ_MK, the
# scan's end facts at every run state of tar cz (cg8i0 EJZT, PNLT's hej).
# CG6.QPZ gives the run's invariant Q at SDZ(ds) (up to an equation); at a
# parts state SCParts{parts, k, sc, bx}: stopped is impossible (ended(True,
# SCParts) is False, create_ok is True), running gives J, whose SCParts case
# has cr8's SPT at sc; cg8i9 SPJ turns it and sc_done into ce14 EJ at F.
# Any other state: EJT is Unit.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./ce19.bend as CE19
import ./cg5c.bend as CG5C
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./cg6.bend as CG6
import ./cg8g0.bend as G0
import ./cg8i0.bend as G0I
import ./cg8i9.bend as G9

# a fact moved along an equation
def TR(-A: Type, -x: A, -y: A, +e: {x == y : A}, -P: A -> Type, p: P(x)) -> P(y):
  %e : P(_)
  p

# EJT at a state with the run's invariant Q
def EJR(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +hok: {Wo.create_ok(w, roots0) == True{} : Bool},
    y: Tar.Mt, q: C8.Q(w, roots0, U, B40, B64, y)) -> G0.EJT(y, w, roots0):
  match y:
    case Tar.Mt{st, r}:
      match st:
        case Tar.SCParts{parts, k, +sc, +bx}:
          match r:
            case Tar.Mr{a, mw, s}:
              match mw:
                case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
                  match s:
                    case True{}:
                      Arr.C1.Bool.clash.ft(G0.EJS(sc, w, roots0), Equal.trans(Bool, False{}, Wo.create_ok(w, roots0), True{}, q, hok))
                    case False{}:
                      match q:
                        case (+fds, (+eps, (+hak, js))):
                          match js:
                            case (dik, (spt, +hkz)):
                              hc => G9.SPJ(w, roots0, U, B40, B64, sc, bx, fds, hc, spt)
        case Tar.SArgs{}:
          Unit{}
        case Tar.SEnv{}:
          Unit{}
        case Tar.SThreads{x0, x1, x2, x3, x4}:
          Unit{}
        case Tar.SMan{x0, x1, x2, x3}:
          Unit{}
        case Tar.SManSay{x0, x1, x2}:
          Unit{}
        case Tar.SCreated{x0, x1}:
          Unit{}
        case Tar.SHead{x0, x1}:
          Unit{}
        case Tar.SFillW{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Unit{}
        case Tar.SPlainW{x0, x1, x2}:
          Unit{}
        case Tar.SParts{x0, x1, x2}:
          Unit{}
        case Tar.SXIn{x0, x1, x2}:
          Unit{}
        case Tar.SWalk{x0, x1, x2, x3, x4, x5, x6}:
          Unit{}
        case Tar.SXSay{x0, x1, x2, x3, x4, x5, x6, x7}:
          Unit{}
        case Tar.SXPut{x0, x1, x2, x3, x4, x5}:
          Unit{}
        case Tar.SLSize{x0}:
          Unit{}
        case Tar.SLFirst{x0, x1, x2}:
          Unit{}
        case Tar.SLNext{x0, x1, x2, x3}:
          Unit{}
        case Tar.SLHdr{x0, x1, x2, x3, x4}:
          Unit{}
        case Tar.SXSize{x0, x1, x2, x3}:
          Unit{}
        case Tar.SXFirst{x0, x1, x2, x3, x4, x5}:
          Unit{}
        case Tar.SOIn{x0, x1, x2, x3}:
          Unit{}
        case Tar.SLv{x0, x1, x2, x3}:
          Unit{}
        case Tar.SOArr{x0, x1, x2, x3, x4, x5}:
          Unit{}
        case Tar.SXa{x0, x1, x2, x3, x4, x5, x6, x7}:
          Unit{}
        case Tar.SXEnt{x0, x1, x2, x3, x4, x5}:
          Unit{}
        case Tar.SXEntW{x0, x1}:
          Unit{}
        case Tar.SX{x0, x1, x2, x3}:
          Unit{}
        case Tar.SXMeta{x0, x1, x2, x3, x4, x5, x6, x7}:
          Unit{}
        case Tar.SXClose{x0, x1, x2, x3, x4, x5, x6}:
          Unit{}
        case Tar.SXStop{x0, x1, x2, x3}:
          Unit{}
        case Tar.SXChk{x0, x1, x2}:
          Unit{}
        case Tar.SXChk2{x0, x1, x2}:
          Unit{}
        case Tar.SXWho{x0, x1, x2}:
          Unit{}
        case Tar.SOIn2{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Unit{}
        case Tar.SOFeed{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Unit{}
        case Tar.SOFeedIn{x0, x1, x2, x3, x4, x5, x6, x7, x8, x9}:
          Unit{}
        case Tar.SOYield{x0, x1, x2, x3, x4, x5, x6}:
          Unit{}
        case Tar.SOWin{x0, x1, x2, x3, x4, x5}:
          Unit{}
        case Tar.SORd{x0, x1, x2, x3, x4, x5}:
          Unit{}
        case Tar.SXOpen{x0, x1, x2}:
          Unit{}
        case Tar.SLOpen{}:
          Unit{}
        case Tar.SCrOut{x0, x1}:
          Unit{}
        case Tar.SCrId{x0, x1}:
          Unit{}
        case Tar.SCrHead{x0, x1}:
          Unit{}
        case Tar.SScan{x0, x1, x2, x3, x4}:
          Unit{}
        case Tar.SCRead{x0, x1, x2, x3, x4, x5, x6, x7, x8}:
          Unit{}
        case Tar.SCRd{x0, x1, x2, x3, x4, x5, x6, x7}:
          Unit{}
        case Tar.SCPlain{x0, x1, x2, x3}:
          Unit{}
        case Tar.SCTrail{x0}:
          Unit{}
        case Tar.SEnd{}:
          Unit{}
        case Tar.SDie{}:
          Unit{}

def EJQ(+ds: List<&2, Nat>, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +hok: {Wo.create_ok(w, roots0) == True{} : Bool}, mq: C8.MQ(w, roots0, U, B40, B64, CG6.SDZ(ds, w, roots0, level, threads)))
    -> G0.EJT(CG6.SDZ(ds, w, roots0, level, threads), w, roots0):
  match mq:
    case (y, (+e, q)):
      TR(Tar.Mt, y, CG6.SDZ(ds, w, roots0, level, threads), Equal.sym(Tar.Mt, CG6.SDZ(ds, w, roots0, level, threads), y, e), z => G0.EJT(z, w, roots0),
        EJR(w, roots0, U, B40, B64, hok, y, q))

def EJZ1(+ds: List<&2, Nat>, +w: Fs.World, +roots0: List<&2, String>, +level: U32, +threads: U32, +U: Nat, +B40: Nat, +B64: Nat,
    +eU: {U64.up(32n, 1n) == U : Nat}, +eB: {U64.up(64n, 1n) == B64 : Nat}, +e40: {U64.up(40n, 1n) == B40 : Nat},
    +hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool},
    +hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool},
    +hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool},
    +hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool},
    +hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool},
    +hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool},
    +hkb: {C7.kbr(roots0, w, B40) == True{} : Bool},
    +hok: {Wo.create_ok(w, roots0) == True{} : Bool})
    -> G0.EJT(CG6.SDZ(ds, w, roots0, level, threads), w, roots0):
  EJQ(ds, w, roots0, level, threads, U, B40, B64, hok,
    CG6.QPZ(ds, w, roots0, level, threads, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hkb))

# CG8I0's EJZT: the scan's end facts at SDZ
def EJZ_MK() -> G0I.EJZT():
  ds => w => roots0 => level => threads => U => B40 => B64 => eU => eB => e40 => hsm => hnl => hnlen => hsz => hno => hcd => hkb => Cn => eCn => hok =>
  N => eN => hr => hids => hd => h2 => hcap => hBL0 => hBL1 => hl => hD => h30 =>
    EJZ1(ds, w, roots0, level, threads, U, B40, B64, eU, eB, e40, hsm, hnl, hnlen, hsz, hno, hcd, hkb, hok)
