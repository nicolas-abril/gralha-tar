# tar_check/tar_dies: J duplicated (bridge-entries' request: a run step
# needs J twice, for C19.STEP and for ce15's OSTEPK). J is not Data (its
# state and answer are linear), so JDUP takes it apart and rebuilds it
# twice: every witness is Data (lists, numbers, strings: `+`), every
# equality between Data values is Data too; an equality between answers
# (Tar.Ans is a Type) is doubled by rewriting (EQD). The state and the
# machine's world are matched to see J's shape and handed back rebuilt,
# with their equations (JP: a package; rewrite the goal with them).
# The component dups are in continuation style (k gets both copies).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words

def D2(-T: Type) -> Type:
  Sigma<&1, &1, T, _ => T>

# an equality, twice
def EQD(-A: Type, -x: A, -y: A, e: {x == y : A}) -> D2({x == y : A}):
  %Equal.sym(A, x, y, e) : D2({_ == y : A})
  ({==}, {==})

def EQK2(-A: Type, -x: A, -y: A, p: D2({x == y : A}), -R: Type, k: @x1: {x == y : A} -> @x2: {x == y : A} -> R) -> R:
  match p:
    case (e1, e2):
      k(e1, e2)

def EQK(-A: Type, -x: A, -y: A, e: {x == y : A}, -R: Type, k: @x1: {x == y : A} -> @x2: {x == y : A} -> R) -> R:
  EQK2(A, x, y, EQD(A, x, y, e), R, k)

def BHD(+bad: Bool, +a: Bool, +b: Bool, h: C7.BH(bad, a, b), -R: Type, k: @x1: C7.BH(bad, a, b) -> @x2: C7.BH(bad, a, b) -> R) -> R:
  match bad:
    case True{}:
      EQK(Bool, a, False{}, h, R, k)
    case False{}:
      EQK(Bool, a, b, h, R, k)

def BOKD(+c: Tar.Cfg, h: C8.bok(c), -R: Type, k: @x1: C8.bok(c) -> @x2: C8.bok(c) -> R) -> R:
  match h:
    case (+e1, r1):
      match r1:
        case (+e2, +e3):
          k((e1, (e2, e3)), (e1, (e2, e3)))

def FRD(+frs: List<&2, Tar.Fr>, +mfs: List<&2, C4.Mf>, +w: Fs.World, +fds: List<&2, M.Fd>, +B: Nat, +U: Nat, h: C7.FR(frs, mfs, w, fds, B, U), -R: Type, k: @x1: C7.FR(frs, mfs, w, fds, B, U) -> @x2: C7.FR(frs, mfs, w, fds, B, U) -> R) -> R:
  match frs, mfs:
    case Nil{}, Nil{}:
      k(Unit{}, Unit{})
    case Con{Tar.Fr{+fdw, +pre, +names}, +ft}, Con{C4.Mf{+pre2, +ks, +f}, +mt}:
      match h:
        case (+n, q):
          match q:
            case (+d, q2):
              match q2:
                case (h1, ht):
                  match h1:
                    case (+e1, r1):
                      match r1:
                        case (+e2, r2):
                          match r2:
                            case (+e3, r3):
                              match r3:
                                case (+e4, +e5):
                                  FRD(ft, mt, w, fds, n, U, ht, R, t1 => t2 => k((n, (d, ((e1, (e2, (e3, (e4, e5)))), t1))), (n, (d, ((e1, (e2, (e3, (e4, e5)))), t2)))))
    case Nil{}, Con{m, mt}:
      Empty.absurd(R, h)
    case Con{fr, ft}, Nil{}:
      Empty.absurd(R, h)

def OPD(+open: U32, +B: Nat, +fds: List<&2, M.Fd>, +U: Nat, h: C7.OP(open, B, fds, U), -R: Type, k: @x1: C7.OP(open, B, fds, U) -> @x2: C7.OP(open, B, fds, U) -> R) -> R:
  match h:
    case Inl{+e}:
      k(Inl{e}, Inl{e})
    case Inr{q}:
      match q:
        case (+o, q2):
          match q2:
            case (+e, +hb):
              k(Inr{(o, (e, hb))}, Inr{(o, (e, hb))})

def NMD(+xs: List<&2, Tar.Nm>, +ac: List<&2, Fs.Acct>, h: C7.nmok(xs, ac), -R: Type, k: @x1: C7.nmok(xs, ac) -> @x2: C7.nmok(xs, ac) -> R) -> R:
  match xs:
    case Nil{}:
      k(Unit{}, Unit{})
    case Con{Tar.Nm{+id, +n}, +t}:
      match h:
        case (+e, ht):
          NMD(t, ac, ht, R, t1 => t2 => k((e, t1), (e, t2)))

def CMTD(+w: Fs.World, +U: Nat, +B64: Nat, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +tot: U64.U64, +odev: U64.U64, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +fds: List<&2, M.Fd>, h: C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds), -R: Type, k: @x1: C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds) -> @x2: C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds) -> R) -> R:
  match h:
    case (+e1, r1):
      match r1:
        case (+e2, r2):
          match r2:
            case (n1, r3):
              match r3:
                case (n2, r4):
                  match r4:
                    case (+e5, r5):
                      match r5:
                        case (+e6, r6):
                          match r6:
                            case (+e7, +e8):
                              NMD(users, Fs.users(w), n1, R, u1 => u2 => NMD(groups, Fs.groups(w), n2, R, g1 => g2 => k((e1, (e2, (u1, (g1, (e5, (e6, (e7, e8))))))), (e1, (e2, (u2, (g2, (e5, (e6, (e7, e8))))))))))

def CMD(+w: Fs.World, +U: Nat, +B64: Nat, +sc: Tar.Sc, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, h: C7.CM(w, U, B64, sc, fds, mfs, xs, hl, B), -R: Type, k: @x1: C7.CM(w, U, B64, sc, fds, mfs, xs, hl, B) -> @x2: C7.CM(w, U, B64, sc, fds, mfs, xs, hl, B) -> R) -> R:
  match sc:
    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:
      match h:
        case (+hB, r1):
          match r1:
            case (fr, r2):
              match r2:
                case (op, cmt):
                  FRD(frames, mfs, w, fds, B, U, fr, R, f1 => f2 => OPD(open, B, fds, U, op, R, o1 => o2 => CMTD(w, U, B64, links, users, groups, tot, odev, xs, hl, fds, cmt, R, c1 => c2 => k((hB, (f1, (o1, c1))), (hB, (f2, (o2, c2)))))))

def CWD(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va, h: C7.CW(w, roots0, B40, roots, mfs, va), -R: Type, k: @x1: C7.CW(w, roots0, B40, roots, mfs, va) -> @x2: C7.CW(w, roots0, B40, roots, mfs, va) -> R) -> R:
  match h:
    case (+e1, +e2):
      k((e1, e2), (e1, e2))

def CID(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bad: Bool, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, h: C7.CI(w, roots0, U, B40, B64, sc, bad, fds, mfs, xs, hl), -R: Type, k: @x1: C7.CI(w, roots0, U, B40, B64, sc, bad, fds, mfs, xs, hl) -> @x2: C7.CI(w, roots0, U, B40, B64, sc, bad, fds, mfs, xs, hl) -> R) -> R:
  match h:
    case (cw, r1):
      match r1:
        case (+B, r2):
          match r2:
            case (cm, bh):
              CWD(w, roots0, B40, Tar.sc_roots_of(sc), mfs, M.Va{xs, hl}, cw, R, w1 => w2 => CMD(w, U, B64, sc, fds, mfs, xs, hl, B, cm, R, m1 => m2 => BHD(bad, Wo.roots_hit(w, roots0), Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, R, b1 => b2 => k((w1, (B, (m1, b1))), (w2, (B, (m2, b2)))))))

def SPTD(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds), -R: Type, k: @x1: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds) -> @x2: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds) -> R) -> R:
  match h:
    case (+mfs, r1):
      match r1:
        case (+xs, r2):
          match r2:
            case (+hl, r3):
              match r3:
                case (ci, bk):
                  CID(w, roots0, U, B40, B64, sc, Tar.bx_is_bad(bx), fds, mfs, xs, hl, ci, R, c1 => c2 => BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => k((mfs, (xs, (hl, (c1, b1)))), (mfs, (xs, (hl, (c2, b2)))))))

def SPND(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPN(w, roots0, U, B40, B64, sc, bx, fds), -R: Type, k: @x1: C8.SPN(w, roots0, U, B40, B64, sc, bx, fds) -> @x2: C8.SPN(w, roots0, U, B40, B64, sc, bx, fds) -> R) -> R:
  match h:
    case (+mfs, r1):
      match r1:
        case (+xs, r2):
          match r2:
            case (+hl, r3):
              match r3:
                case (cw, r4):
                  match r4:
                    case (+B, r5):
                      match r5:
                        case (cm, r6):
                          match r6:
                            case (+e, bk):
                              CWD(w, roots0, B40, Tar.sc_roots_of(sc), mfs, M.Va{xs, hl}, cw, R, w1 => w2 => CMD(w, U, B64, sc, fds, mfs, xs, hl, B, cm, R, m1 => m2 => BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => k((mfs, (xs, (hl, (w1, (B, (m1, (e, b1))))))), (mfs, (xs, (hl, (w2, (B, (m2, (e, b2)))))))))))

def PKD(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat, h: C8.PK(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g), -R: Type, k: @x1: C8.PK(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g) -> @x2: C8.PK(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g) -> R) -> R:
  match h:
    case (cw, r1):
      match r1:
        case (bh, r2):
          match r2:
            case (bk, +e):
              CWD(w, roots0, B40, Tar.sc_roots_of(sc), C4.Mf{String.append(p, "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> mfs, M.vemit(True{}, M.nget(Fs.nodes(w), i), i, p, w, M.Va{xs, hl}), cw, R, w1 => w2 => BHD(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, R, h1 => h2 => BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => k((w1, (h1, (b1, e))), (w2, (h2, (b2, e)))))))

def PBD(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String, h: C8.PB(w, roots0, U, B40, B64, sc, bx, fdc, i, path), -R: Type, k: @x1: C8.PB(w, roots0, U, B40, B64, sc, bx, fdc, i, path) -> @x2: C8.PB(w, roots0, U, B40, B64, sc, bx, fdc, i, path) -> R) -> R:
  match h:
    case (+mfs, r1):
      match r1:
        case (+xs, r2):
          match r2:
            case (+hl, r3):
              match r3:
                case (+B, r4):
                  match r4:
                    case (+g, r5):
                      match r5:
                        case (pk, cm):
                          PKD(w, roots0, U, B40, B64, sc, bx, fdc, mfs, xs, hl, B, path, i, g, pk, R, p1 => p2 => CMD(w, U, B64, sc, fdc, mfs, xs, hl, B, cm, R, m1 => m2 => k((mfs, (xs, (hl, (B, (g, (p1, m1)))))), (mfs, (xs, (hl, (B, (g, (p2, m2)))))))))

def EOD(+pm: Tar.Pm, +x: Fs.Xe, +w: Fs.World, h: C8.em_ok(pm, x, w), -R: Type, k: @x1: C8.em_ok(pm, x, w) -> @x2: C8.em_ok(pm, x, w) -> R) -> R:
  match x:
    case Fs.Xe{e, +u, +g}:
      match e:
        case Fs.Ent{+p, +kd}:
          match h:
            case (+e1, r1):
              match r1:
                case (+e2, r2):
                  match r2:
                    case (+e3, r3):
                      match r3:
                        case (+e4, +e5):
                          k((e1, (e2, (e3, (e4, e5)))), (e1, (e2, (e3, (e4, e5)))))

def DRFD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +at: U64.U64, h: C8.DRF(w, fds, fd, size, at), -R: Type, k: @x1: C8.DRF(w, fds, fd, size, at) -> @x2: C8.DRF(w, fds, fd, size, at) -> R) -> R:
  match h:
    case (+i, r1):
      match r1:
        case (+m, r2):
          match r2:
            case (+data, r3):
              match r3:
                case (+e1, r4):
                  match r4:
                    case (+e2, r5):
                      match r5:
                        case (+e3, +e4):
                          k((i, (m, (data, (e1, (e2, (e3, e4)))))), (i, (m, (data, (e1, (e2, (e3, e4)))))))

def DRZD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, h: C8.DRZ(w, fds, fd, size), -R: Type, k: @x1: C8.DRZ(w, fds, fd, size) -> @x2: C8.DRZ(w, fds, fd, size) -> R) -> R:
  match h:
    case Inl{+e}:
      k(Inl{e}, Inl{e})
    case Inr{d}:
      DRFD(w, fds, fd, size, U64.zero(), d, R, d1 => d2 => k(Inr{d1}, Inr{d2}))

def EMD(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +pm: Tar.Pm, h: C8.EM(w, roots0, U, B40, B64, sc, bx, fds, pm), -R: Type, k: @x1: C8.EM(w, roots0, U, B40, B64, sc, bx, fds, pm) -> @x2: C8.EM(w, roots0, U, B40, B64, sc, bx, fds, pm) -> R) -> R:
  match sc:
    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:
      match h:
        case (+mfs, r1):
          match r1:
            case (+xs, r2):
              match r2:
                case (+hl, r3):
                  match r3:
                    case (+B, r4):
                      match r4:
                        case (+x, r5):
                          match r5:
                            case (+fds1, r6):
                              match r6:
                                case (cw, r7):
                                  match r7:
                                    case (+e1, r8):
                                      match r8:
                                        case (fr, r9):
                                          match r9:
                                            case (cmt, r10):
                                              match r10:
                                                case (+e2, r11):
                                                  match r11:
                                                    case (bh, r12):
                                                      match r12:
                                                        case (bk, r13):
                                                          match r13:
                                                            case (eo, r14):
                                                              match r14:
                                                                case (dz, op):
                                                                  CWD(w, roots0, B40, roots, mfs, M.Va{x <> xs, hl}, cw, R, w1 => w2 => FRD(frames, mfs, w, fds, B, U, fr, R, f1 => f2 => CMTD(w, U, B64, links, users, groups, tot, odev, xs, hl, fds1, cmt, R, c1 => c2 => BHD(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots), bh, R, h1 => h2 => BOKD(Tar.bx_cfg(bx), bk, R, b1 => b2 => EOD(pm, x, w, eo, R, o1 => o2 => DRZD(w, fds, C8.pm_fd(pm), C8.pm_sz(pm), dz, R, z1 => z2 => OPD(C8.pm_fd(pm), B, fds, U, op, R, p1 => p2 => k((mfs, (xs, (hl, (B, (x, (fds1, (w1, (e1, (f1, (c1, (e2, (h1, (b1, (o1, (z1, p1))))))))))))))), (mfs, (xs, (hl, (B, (x, (fds1, (w2, (e1, (f2, (c2, (e2, (h2, (b2, (o2, (z2, p2))))))))))))))))))))))))

# J twice, the state and the world handed back rebuilt
def JP(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, -st: Tar.St, -a: Tar.Ans, -mw: Tar.Mw) -> Type:
  Sigma<&1, &1, Tar.St, s => Sigma<&1, &1, Tar.Mw, m => Sigma<&1, &1, {s == st : Tar.St}, _ => Sigma<&1, &1, {m == mw : Tar.Mw}, _ =>
  Sigma<&1, &1, C8.J(w, roots0, U, B40, B64, s, a, m), _ => C8.J(w, roots0, U, B40, B64, s, a, m)>>>>>

def MK(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, s: Tar.St, -a: Tar.Ans, os: Tar.Oq, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}, +hos: {Bool.and(C8.is_oqm(os), C8.ak(s, a)) == True{} : Bool},
    x1: C8.JS(w, roots0, U, B40, B64, s, a, fds), x2: C8.JS(w, roots0, U, B40, B64, s, a, fds)) -> JP(w, roots0, U, B40, B64, s, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}):
  (s, (Tar.Mw{os, ps, inp, out, th, tr, ms, log}, ({==}, ({==}, ((fds, (hps, (hos, x1))), (fds, (hps, (hos, x2))))))))

# DI twice, the source rebuilt (with imp(zd(src), d), handed on twice)
def DIX(+w: Fs.World, +fds: List<&2, M.Fd>, src: Tar.Cs, h: C8.DI(w, fds, src), +d: Bool, +f: {C8.imp(C8.zd(src), d) == True{} : Bool}, -R: Tar.Cs -> Type, k: @s: Tar.Cs -> @x1: C8.DI(w, fds, s) -> @x2: C8.DI(w, fds, s) -> @f1: {C8.imp(C8.zd(s), d) == True{} : Bool} -> @f2: {C8.imp(C8.zd(s), d) == True{} : Bool} -> R(s)) -> R(src):
  match src:
    case Tar.CsNext{}:
      k(Tar.CsNext{}, Unit{}, Unit{}, f, f)
    case Tar.CsHead{+hh, +len, +fd, +size, +path}:
      DRZD(w, fds, fd, size, h, R(Tar.CsHead{hh, len, fd, size, path}), x1 => x2 => k(Tar.CsHead{hh, len, fd, size, path}, x1, x2, f, f))
    case Tar.CsData{+fd, +size, +at, +path}:
      DRFD(w, fds, fd, size, at, h, R(Tar.CsData{fd, size, at, path}), x1 => x2 => k(Tar.CsData{fd, size, at, path}, x1, x2, f, f))
    case Tar.CsPad{+left}:
      k(Tar.CsPad{left}, Unit{}, Unit{}, f, f)
    case Tar.CsZero{+left}:
      k(Tar.CsZero{left}, Unit{}, Unit{}, f, f)
    case Tar.CsDone{}:
      k(Tar.CsDone{}, Unit{}, Unit{}, f, f)

# a scan state, by its request
def JKX(k: Tar.Sk, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, -a: Tar.Ans, os: Tar.Oq, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}, +hos: {Bool.and(C8.is_oqm(os), C8.sk_ok(k, a)) == True{} : Bool}, js: C8.JK(w, roots0, U, B40, B64, k, a, sc, bx, fds)) -> JP(w, roots0, U, B40, B64, Tar.SScan{k, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}):
  match k:
    case Tar.KGo{}:
      SPTD(w, roots0, U, B40, B64, sc, bx, fds, js, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KGo{}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), x1 => x2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KGo{}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, x1, x2))
    case Tar.KErr{+line}:
      SPTD(w, roots0, U, B40, B64, sc, bx, fds, js, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KErr{line}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), x1 => x2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KErr{line}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, x1, x2))
    case Tar.KStat{+d, +name, +path}:
      match js:
        case Inl{q}:
          match q:
            case (+mfs, q1):
              match q1:
                case (+xs, q2):
                  match q2:
                    case (+hl, q3):
                      match q3:
                        case (+B, q4):
                          match q4:
                            case (+p, q5):
                              match q5:
                                case (+i, q6):
                                  match q6:
                                    case (+g, q7):
                                      match q7:
                                        case (pk, q8):
                                          match q8:
                                            case (cm, q9):
                                              match q9:
                                                case (+dd, q10):
                                                  match q10:
                                                    case (+cc, q11):
                                                      match q11:
                                                        case (+e1, q12):
                                                          match q12:
                                                            case (+e2, q13):
                                                              match q13:
                                                                case (+e3, ea):
                                                                  PKD(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g, pk, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), p1 => p2 => CMD(w, U, B64, sc, fds, mfs, xs, hl, B, cm, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), m1 => m2 => EQK(Tar.Ans, a, C8.sti(w, i), ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, Inl{(mfs, (xs, (hl, (B, (p, (i, (g, (p1, (m1, (dd, (cc, (e1, (e2, (e3, a1))))))))))))))}, Inl{(mfs, (xs, (hl, (B, (p, (i, (g, (p2, (m2, (dd, (cc, (e1, (e2, (e3, a2))))))))))))))}))))
        case Inr{q}:
          match q:
            case Inl{r}:
              match r:
                case (sp, r1):
                  match r1:
                    case (+e1, +e2):
                      SPND(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s1 => s2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, Inr{Inl{(s1, (e1, e2))}}, Inr{Inl{(s2, (e1, e2))}}))
            case Inr{r}:
              match r:
                case (sp, r1):
                  match r1:
                    case (+e1, r2):
                      match r2:
                        case (+e2, ea):
                          SPND(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s1 => s2 => EQK(Tar.Ans, a, C8.sti(w, Fs.cwd(w)), ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, Inr{Inr{(s1, (e1, (e2, a1)))}}, Inr{Inr{(s2, (e1, (e2, a2)))}})))
    case Tar.KOpenF{+path}:
      match js:
        case (+fds1, r0):
          match r0:
            case (+i, r1):
              match r1:
                case (+m, r2):
                  match r2:
                    case (+data, r3):
                      match r3:
                        case (+e1, r4):
                          match r4:
                            case (+e2, r5):
                              match r5:
                                case (ea, r6):
                                  match r6:
                                    case (+e4, pb):
                                      PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenF{path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), b1 => b2 => EQK(Tar.Ans, a, Tar.AKv{0, U32.from_nat(M.flen(fds1))}, ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenF{path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenF{path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (fds1, (i, (m, (data, (e1, (e2, (a1, (e4, b1)))))))), (fds1, (i, (m, (data, (e1, (e2, (a2, (e4, b2)))))))))))
    case Tar.KFstat{+fd, +path}:
      match js:
        case (+fds1, r0):
          match r0:
            case (+i, r1):
              match r1:
                case (+m, r2):
                  match r2:
                    case (+data, r3):
                      match r3:
                        case (+e1, r4):
                          match r4:
                            case (+e2, r5):
                              match r5:
                                case (+e3, r6):
                                  match r6:
                                    case (ea, r7):
                                      match r7:
                                        case (+e5, pb):
                                          PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KFstat{fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), b1 => b2 => EQK(Tar.Ans, a, C8.sti(w, i), ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KFstat{fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KFstat{fd, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (fds1, (i, (m, (data, (e1, (e2, (e3, (a1, (e5, b1))))))))), (fds1, (i, (m, (data, (e1, (e2, (e3, (a2, (e5, b2))))))))))))
    case Tar.KOpenD{+st, +path}:
      match js:
        case Inl{q}:
          match q:
            case (+fds1, r0):
              match r0:
                case (+i, r1):
                  match r1:
                    case (+m, r2):
                      match r2:
                        case (+ks, r3):
                          match r3:
                            case (+e1, r4):
                              match r4:
                                case (+e2, r5):
                                  match r5:
                                    case (ea, r6):
                                      match r6:
                                        case (+e4, r7):
                                          match r7:
                                            case (+e5, pb):
                                              PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), b1 => b2 => EQK(Tar.Ans, a, Tar.AKv{0, U32.from_nat(M.flen(fds1))}, ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, Inl{(fds1, (i, (m, (ks, (e1, (e2, (a1, (e4, (e5, b1)))))))))}, Inl{(fds1, (i, (m, (ks, (e1, (e2, (a2, (e4, (e5, b2)))))))))})))
        case Inr{q}:
          match q:
            case (sp, +e):
              SPND(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s1 => s2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, Inr{(s1, e)}, Inr{(s2, e)}))
    case Tar.KReadD{+st, +fd, +path}:
      match js:
        case (+fds1, r0):
          match r0:
            case (+i, r1):
              match r1:
                case (+m, r2):
                  match r2:
                    case (+ks, r3):
                      match r3:
                        case (+e1, r4):
                          match r4:
                            case (+e2, r5):
                              match r5:
                                case (+e3, r6):
                                  match r6:
                                    case (ea, r7):
                                      match r7:
                                        case (+e5, r8):
                                          match r8:
                                            case (+e6, pb):
                                              PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KReadD{st, fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), b1 => b2 => EQK(Tar.Ans, a, Tar.ANames{0, Tar.strs(M.knames(ks))}, ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KReadD{st, fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KReadD{st, fd, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (fds1, (i, (m, (ks, (e1, (e2, (e3, (a1, (e5, (e6, b1)))))))))), (fds1, (i, (m, (ks, (e1, (e2, (e3, (a2, (e5, (e6, b2)))))))))))))
    case Tar.KLink{+st, +path}:
      match js:
        case (+i, r0):
          match r0:
            case (+m, r1):
              match r1:
                case (+tg, r2):
                  match r2:
                    case (+e1, r3):
                      match r3:
                        case (+e2, r4):
                          match r4:
                            case (ea, pb):
                              PBD(w, roots0, U, B40, B64, sc, bx, fds, i, path, pb, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KLink{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), b1 => b2 => EQK(Tar.Ans, a, Tar.AStr{0, tg}, ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KLink{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KLink{st, path}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (i, (m, (tg, (e1, (e2, (a1, b1)))))), (i, (m, (tg, (e1, (e2, (a2, b2)))))))))
    case Tar.KUser{+pm}:
      match js:
        case (em, ea):
          EMD(w, roots0, U, B40, B64, sc, bx, fds, pm, em, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), m1 => m2 => EQK(Tar.Ans, a, Tar.AStr{0, M.acct_name(Fs.users(w), Tar.pm_uid(pm))}, ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (m1, a1), (m2, a2))))
    case Tar.KGroup{+pm, +un}:
      match js:
        case (em, r1):
          match r1:
            case (+e, ea):
              EMD(w, roots0, U, B40, B64, sc, bx, fds, pm, em, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KGroup{pm, un}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), m1 => m2 => EQK(Tar.Ans, a, Tar.AStr{0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm))}, ea, JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KGroup{pm, un}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), a1 => a2 => MK(w, roots0, U, B40, B64, Tar.SScan{Tar.KGroup{pm, un}, sc, fuel, ob, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (m1, (e, a1)), (m2, (e, a2)))))
    case Tar.KEmit{h, fd, size, path}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SScan{Tar.KEmit{h, fd, size, path}, sc, fuel, ob, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)

# a state, by its kind
def JSX(st: Tar.St, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, -a: Tar.Ans, os: Tar.Oq, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}, +hos: {Bool.and(C8.is_oqm(os), C8.ak(st, a)) == True{} : Bool}, js: C8.JS(w, roots0, U, B40, B64, st, a, fds)) -> JP(w, roots0, U, B40, B64, st, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}):
  match st:
    case Tar.SArgs{}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SArgs{}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SEnv{}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SEnv{}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SThreads{f0, f1, f2, f3, f4}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SThreads{f0, f1, f2, f3, f4}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SMan{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SMan{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SManSay{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SManSay{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCreated{f0, f1}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SCreated{f0, f1}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SHead{f0, f1}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SHead{f0, f1}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SFillW{f0, f1, f2, f3, f4, f5, f6, f7, f8}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SFillW{f0, f1, f2, f3, f4, f5, f6, f7, f8}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SPlainW{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SPlainW{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SParts{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SParts{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXIn{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXIn{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SWalk{f0, f1, f2, f3, f4, f5, f6}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SWalk{f0, f1, f2, f3, f4, f5, f6}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXSay{f0, f1, f2, f3, f4, f5, f6, f7}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXSay{f0, f1, f2, f3, f4, f5, f6, f7}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXPut{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXPut{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLSize{f0}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SLSize{f0}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLFirst{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SLFirst{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLNext{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SLNext{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLHdr{f0, f1, f2, f3, f4}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SLHdr{f0, f1, f2, f3, f4}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXSize{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXSize{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXFirst{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXFirst{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOIn{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOIn{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLv{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SLv{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOArr{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOArr{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXa{f0, f1, f2, f3, f4, f5, f6, f7}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXa{f0, f1, f2, f3, f4, f5, f6, f7}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXEnt{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXEnt{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXEntW{f0, f1}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXEntW{f0, f1}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SX{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SX{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXMeta{f0, f1, f2, f3, f4, f5, f6, f7}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXMeta{f0, f1, f2, f3, f4, f5, f6, f7}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXClose{f0, f1, f2, f3, f4, f5, f6}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXClose{f0, f1, f2, f3, f4, f5, f6}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXStop{f0, f1, f2, f3}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXStop{f0, f1, f2, f3}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXChk{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXChk{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXChk2{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXChk2{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXWho{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXWho{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOIn2{f0, f1, f2, f3, f4, f5, f6, f7, f8}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOIn2{f0, f1, f2, f3, f4, f5, f6, f7, f8}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOFeed{f0, f1, f2, f3, f4, f5, f6, f7, f8}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOFeed{f0, f1, f2, f3, f4, f5, f6, f7, f8}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOFeedIn{f0, f1, f2, f3, f4, f5, f6, f7, f8, f9}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOFeedIn{f0, f1, f2, f3, f4, f5, f6, f7, f8, f9}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOYield{f0, f1, f2, f3, f4, f5, f6}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOYield{f0, f1, f2, f3, f4, f5, f6}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOWin{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SOWin{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SORd{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SORd{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXOpen{f0, f1, f2}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SXOpen{f0, f1, f2}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLOpen{}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SLOpen{}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCrOut{f0, f1}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SCrOut{f0, f1}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCrId{f0, f1}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SCrId{f0, f1}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCrHead{+sc, +bx}:
      SPTD(w, roots0, U, B40, B64, sc, bx, fds, js, JP(w, roots0, U, B40, B64, Tar.SCrHead{sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), x1 => x2 => MK(w, roots0, U, B40, B64, Tar.SCrHead{sc, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, x1, x2))
    case Tar.SScan{k, +sc, fuel, ob, +bx}:
      JKX(k, w, roots0, U, B40, B64, sc, fuel, ob, bx, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, js)
    case Tar.SCRead{fuel, more, src, +cap, +pos, +n, +path, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, +ez):
              DIX(w, fds, src, di, Tar.sc_done(sc), ez, s => JP(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, s, cap, pos, n, path, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s => d1 => d2 => z1 => z2 => SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, s, cap, pos, n, path, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), t1 => t2 => MK(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, s, cap, pos, n, path, sc, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (d1, (t1, z1)), (d2, (t2, z2)))))
    case Tar.SCRd{fuel, more, src, arr, +cap, +pos, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, +ez):
              DIX(w, fds, src, di, Tar.sc_done(sc), ez, s => JP(w, roots0, U, B40, B64, Tar.SCRd{fuel, more, s, arr, cap, pos, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s => d1 => d2 => z1 => z2 => SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SCRd{fuel, more, s, arr, cap, pos, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), t1 => t2 => MK(w, roots0, U, B40, B64, Tar.SCRd{fuel, more, s, arr, cap, pos, sc, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (d1, (t1, z1)), (d2, (t2, z2)))))
    case Tar.SCPlain{src, done, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, r2):
              match r2:
                case (+ez, +ed):
                  DIX(w, fds, src, di, Tar.sc_done(sc), ez, s => JP(w, roots0, U, B40, B64, Tar.SCPlain{s, done, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s => d1 => d2 => z1 => z2 => SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SCPlain{s, done, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), t1 => t2 => MK(w, roots0, U, B40, B64, Tar.SCPlain{s, done, sc, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (d1, (t1, (z1, ed))), (d2, (t2, (z2, ed))))))
    case Tar.SCParts{parts, kk, +sc, +bx}:
      match kk:
        case Tar.KaTrailer{}:
          match js:
            case (di, r1):
              match r1:
                case (sp, +ez):
                  SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SCParts{parts, Tar.KaTrailer{}, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), t1 => t2 => MK(w, roots0, U, B40, B64, Tar.SCParts{parts, Tar.KaTrailer{}, sc, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (Unit{}, (t1, ez)), (Unit{}, (t2, ez))))
        case Tar.KaNext{src, dw}:
          match js:
            case (di, r1):
              match r1:
                case (sp, +ez):
                  DIX(w, fds, src, di, Tar.sc_done(sc), ez, s => JP(w, roots0, U, B40, B64, Tar.SCParts{parts, Tar.KaNext{s, dw}, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), s => d1 => d2 => z1 => z2 => SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JP(w, roots0, U, B40, B64, Tar.SCParts{parts, Tar.KaNext{s, dw}, sc, bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), t1 => t2 => MK(w, roots0, U, B40, B64, Tar.SCParts{parts, Tar.KaNext{s, dw}, sc, bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, (d1, (t1, z1)), (d2, (t2, z2)))))
    case Tar.SCTrail{+bx}:
      EQK(Bool, Bool.not(Tar.bx_is_bad(bx)), Wo.create_ok(w, roots0), js, JP(w, roots0, U, B40, B64, Tar.SCTrail{bx}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), x1 => x2 => MK(w, roots0, U, B40, B64, Tar.SCTrail{bx}, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, x1, x2))
    case Tar.SEnd{}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SEnd{}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SDie{}:
      Empty.absurd(JP(w, roots0, U, B40, B64, Tar.SDie{}, a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}), js)

# JDUP: J twice. Use: match JDUP(..) through a helper (s, (m, (es, (em, (j1, j2))))), rewrite the goal
# with es : {s == st} and em : {m == mw} (%es : T(_) turns T(st) into T(s)), then j1 and j2 are J at (s, a, m).
def JDUP(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, st: Tar.St, -a: Tar.Ans, mw: Tar.Mw, j: C8.J(w, roots0, U, B40, B64, st, a, mw)) -> JP(w, roots0, U, B40, B64, st, a, mw):
  match mw:
    case Tar.Mw{os, +ps, inp, out, +th, tr, ms, log}:
      match j:
        case (+fds, j1):
          match j1:
            case (+hps, j2):
              match j2:
                case (+hos, js):
                  JSX(st, w, roots0, U, B40, B64, a, os, ps, inp, out, th, tr, ms, log, fds, hps, hos, js)
