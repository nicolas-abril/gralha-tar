# tar_check, part 3: the scan's moves under the run invariant (cr8's G),
# from a scan point (cr8 SPT). SC_NEXT (sc_next): a member's descriptor
# still open is closed (cr8 SC_CLOSE); else by the innermost frame:
# SC_POP (no names left: its descriptor closed through the model, the
# frames below keep theirs, cr4 VK_END), SC_KID (its next name lstat'ed
# through the frame's word = the model's next kid: cr4 VK_KID/MF_KID, cr5
# KSTAT/AT_KID; cr8 JK's hit); no frames: the next root (ROOTW: the
# leading-'/' warning once, then its lstat from AT_FDCWD: RHIT (found,
# not free: cr4 VR_HIT, crw ROOT_MFULL, rl2 ROOT_PATH_EQ), RMISS (missed or
# free: the walk skips it, the stat fails: astat_bad), the empty root
# (the stat reads the cwd: JK's empty case)); no roots: the internal die.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr5.bend as C5
import ./cr7.bend as C7
import ./rl2.bend as R2
import ./cr8.bend as C8
import ./fsm1.bend as F1
import ./fsm2.bend as F2
import ./fsm3.bend as F3
import ./fsm11.bend as F11
import ./crw.bend as CRW
import ../fst.bend as Ft
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# FR1's bounds
def HB_NB(+n: Nat, +B: Nat, +U: Nat, +X: Bool, +h: {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), X) == True{} : Bool}) -> {Nat.is_lt(n, B) == True{} : Bool}:
  F1.andl(Nat.is_lt(n, B), Nat.is_lt(1n+n, U), F1.andl(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), X, h))

def HB_NU(+n: Nat, +B: Nat, +U: Nat, +X: Bool, +h: {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), X) == True{} : Bool}) -> {Nat.is_lt(1n+n, U) == True{} : Bool}:
  F1.andr(Nat.is_lt(n, B), Nat.is_lt(1n+n, U), F1.andl(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), X, h))

def HB_X(+n: Nat, +B: Nat, +U: Nat, +X: Bool, +h: {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), X) == True{} : Bool}) -> {X == True{} : Bool}:
  F1.andr(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), X, h)

# a frame's descriptor word read back
def FDW(+fdw: U32, +n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +e: {fdw == U32.from_nat(n) : U32}, +h: {Nat.is_lt(1n+n, U) == True{} : Bool})
    -> {U32.to_nat(fdw) == n : Nat}:
  Equal.trans(Nat, U32.to_nat(fdw), U32.to_nat(U32.from_nat(n)), n, Equal.cong(U32, Nat, z => U32.to_nat(z), fdw, U32.from_nat(n), e), C5.TN(n, U, eU, h))

# CW without a frame whose kids are done (its names were none)
def CW_POP(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +pre: String, ks: List<&2, Fs.Kid>, +f: Nat, +mt: List<&2, C4.Mf>, +va: M.Va,
    enm: {[] == M.knames(ks) : List<&2, String>},
    cw: C7.CW(w, roots0, B40, roots, C4.Mf{pre, ks, f} <> mt, va)) -> C7.CW(w, roots0, B40, roots, mt, va):
  match ks:
    case Con{k, r}:
      match k:
        case Fs.Kid{kn, ki}:
          Arr.C1.Bool.clash.ft(C7.CW(w, roots0, B40, roots, mt, va), Equal.sym(Bool, True{}, False{}, Equal.cong(List<&2, String>, Bool, z => Tar.s_nil(z), [], kn <> M.knames(r), enm)))
    case Nil{}:
      match cw:
        case (ev, +hm):
          +ns = Fs.nodes(w)
          +A = Bool.and(C7.kbs(C4.Mf{pre, [], f} <> mt, ns, B40), Sm.kb_roots(roots, w, B40))
          +hmf = F1.andl(C4.mfull(C4.Mf{pre, [], f} <> mt, ns), A, hm)
          +ha = F1.andr(C4.mfull(C4.Mf{pre, [], f} <> mt, ns), A, hm)
          +hk = F1.andl(C7.kbs(C4.Mf{pre, [], f} <> mt, ns, B40), Sm.kb_roots(roots, w, B40), ha)
          +hr = F1.andr(C7.kbs(C4.Mf{pre, [], f} <> mt, ns, B40), Sm.kb_roots(roots, w, B40), ha)
          +ev2 = Equal.trans(M.Va, M.vroots(roots, True{}, w, C4.vks(mt, w, va)), M.vroots(roots, True{}, w, C4.vks(C4.Mf{pre, [], f} <> mt, w, va)), M.vroots(roots0, True{}, w, M.Va{[], []}),
            Equal.cong(M.Va, M.Va, z => M.vroots(roots, True{}, w, z), C4.vks(mt, w, va), C4.vks(C4.Mf{pre, [], f} <> mt, w, va), Equal.sym(M.Va, C4.vks(C4.Mf{pre, [], f} <> mt, w, va), C4.vks(mt, w, va), C4.VK_END(pre, f, mt, w, va))),
            ev)
          (ev2, F11.ANDT(C4.mfull(mt, ns), Bool.and(C7.kbs(mt, ns, B40), Sm.kb_roots(roots, w, B40)),
            C4.MF_TAIL(C4.Mf{pre, [], f}, mt, ns, hmf),
            F11.ANDT(C7.kbs(mt, ns, B40), Sm.kb_roots(roots, w, B40), F1.andr(Sm.kb_w(f, [], ns, B40), C7.kbs(mt, ns, B40), hk), hr)))

# CM's parts (projections: no match-order constraints at the use)
# CM without its OP, split
def CMS(+w: Fs.World, +U: Nat, +B64: Nat, +frames: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +odev: U64.U64, +tot: U64.U64,
    +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat) -> Type:
  Sigma<&1, &1, {Nat.is_lt(B, 1n+M.flen(fds)) == True{} : Bool}, _ =>
  Sigma<&1, &1, C7.FR(frames, mfs, w, fds, B, U), _ =>
  C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds)>>

def CM_S(+w: Fs.World, +U: Nat, +B64: Nat, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat,
    cm: C7.CM(w, U, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fds, mfs, xs, hl, B)) -> CMS(w, U, B64, frames, links, users, groups, odev, tot, fds, mfs, xs, hl, B):
  match cm:
    case (hB, c1):
      match c1:
        case (fr, c2):
          match c2:
            case (op, c3):
              (hB, (fr, c3))

def CM_FR(+w: Fs.World, +U: Nat, +B64: Nat, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat,
    cm: C7.CM(w, U, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fds, mfs, xs, hl, B)) -> C7.FR(frames, mfs, w, fds, B, U):
  match cm:
    case (hB, c1):
      match c1:
        case (fr, c2):
          fr

def POP2(mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +fdw: U32, +pre: String, +rest: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    cw: C7.CW(w, roots0, B40, roots, mfs, M.Va{xs, hl}),
    cs: CMS(w, U, B64, Tar.Fr{fdw, pre, []} <> rest, links, users, groups, odev, tot, fds, mfs, xs, hl, B),
    bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots)),
    chk: C8.bok(Tar.bx_cfg(bx)))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_names([], fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, []} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match mfs:
    case Nil{}:
      match cs:
        case (+hB, cs2):
          match cs2:
            case (fr, ct):
              Empty.absurd(C8.G(w, roots0, U, B40, B64, Tar.sc_names([], fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, []} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), fr)
    case Con{mf, +mt}:
      match mf:
        case C4.Mf{+pre2, +ks, +f}:
          match cs:
            case (+hB, cs2):
              match cs2:
                case (fr, ct):
                  match fr:
                    case (+n, fq):
                      match fq:
                        case (+d, fq2):
                          match fq2:
                            case (fr1, ft):
                              match fr1:
                                case (efd, g1):
                                  match g1:
                                    case (eg, g2):
                                      match g2:
                                        case (epre, g3):
                                          match g3:
                                            case (enm, +hb):
                                              +X = Bool.and(M.is_dir(M.nget(Fs.nodes(w), d)), Bool.and(C4.kin(ks, M.kids_of(M.nget(Fs.nodes(w), d))), M.kids_ok(M.kids_of(M.nget(Fs.nodes(w), d)), Fs.nodes(w))))
                                              +hnB = HB_NB(n, B, U, X, hb)
                                              +hnU = HB_NU(n, B, U, X, hb)
                                              +k2 = U32.to_nat(fdw)
                                              +ek = FDW(fdw, n, U, eU, efd, hnU)
                                              +hBk = Nt.le.rwr(k2, n, n, ek, Nt.le.refl(n))
                                              +hnF = Nt.lt.le(B, n, M.flen(fds), hnB, hB)
                                              +hB2 = Nt.le.rwb(n, M.flen(fds), M.flen(M.fset(fds, k2, M.FdNone{})), Equal.sym(Nat, M.flen(M.fset(fds, k2, M.FdNone{})), M.flen(fds), F3.FLS(fds, k2, M.FdNone{})), Nt.lt.le1(n, M.flen(fds), hnF))
                                              (Tar.m_turn(Tar.sc_names([], fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, []} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), ({==}, (M.fset(fds, k2, M.FdNone{}), ({==}, ({==}, (mt, (xs, (hl, ((CW_POP(w, roots0, B40, roots, pre2, ks, f, mt, M.Va{xs, hl}, enm, cw), (n, ((hB2, (C7.FR_CLOSE(rest, mt, w, fds, k2, n, U, hBk, ft), (Inl{{==}}, C7.CMT_FS(w, U, B64, links, users, groups, tot, odev, xs, hl, fds, k2, M.FdNone{}, ct)))), bh))), chk)))))))))

# a frame with no names left: closed, popped
def SC_POP(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +fdw: U32, +pre: String, +rest: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, Tar.Fr{fdw, pre, []} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_names([], fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, []} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, chk):
                  match ci:
                    case (cw, ci2):
                      match ci2:
                        case (+B, ci3):
                          match ci3:
                            case (cm, bh):
                              POP2(mfs, xs, hl, B, w, roots0, U, B40, B64, eU, roots, fdw, pre, rest, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, cw,
                                CM_S(w, U, B64, roots, Tar.Fr{fdw, pre, []} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot, fds, mfs, xs, hl, B, cm), bh, chk)

# A frame's next kid
# ------------------

def mget(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{x}:
      x

def NOT_T(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def KOK.c(c: Bool, +n: String, +i: Nat, +t: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +b: String, +j: Nat, +hc: {String.eq(n, b) == c : Bool},
    +hk: {M.kids_ok(Fs.Kid{n, i} <> t, ns) == True{} : Bool}, +hf: {Bool.pick(Maybe<&2, Nat>, c, Some{i}, M.kfind(t, b)) == Some{j} : Maybe<&2, Nat>},
    ih: @+hk2: {M.kids_ok(t, ns) == True{} : Bool} -> @+e: {M.kfind(t, b) == Some{j} : Maybe<&2, Nat>} -> {Bool.and(M.cname_ok(b), Bool.not(M.is_free(M.nget(ns, j)))) == True{} : Bool})
    -> {Bool.and(M.cname_ok(b), Bool.not(M.is_free(M.nget(ns, j)))) == True{} : Bool}:
  match c:
    case True{}:
      +A = Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i))))
      +Bk = Bool.and(M.kfresh(t, n), M.kids_ok(t, ns))
      %F1.seqs(n, b, hc) : {Bool.and(M.cname_ok(_), Bool.not(M.is_free(M.nget(ns, j)))) == True{} : Bool}
      %Equal.cong(Maybe<&2, Nat>, Nat, z => mget(z), Some{i}, Some{j}, hf) : {Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, _)))) == True{} : Bool}
      F1.andl(A, Bk, hk)
    case False{}:
      ih(F1.andr(M.kfresh(t, n), M.kids_ok(t, ns), F1.andr(Bool.and(M.cname_ok(n), Bool.not(M.is_free(M.nget(ns, i)))), Bool.and(M.kfresh(t, n), M.kids_ok(t, ns)), hk)), hf)

# a name found among good kids: a component name, not free
def KF_OK(ks: List<&2, Fs.Kid>, +ns: List<&2, Fs.Node>, +b: String, +j: Nat, +hk: {M.kids_ok(ks, ns) == True{} : Bool}, +hf: {M.kfind(ks, b) == Some{j} : Maybe<&2, Nat>})
    -> {Bool.and(M.cname_ok(b), Bool.not(M.is_free(M.nget(ns, j)))) == True{} : Bool}:
  match ks:
    case Nil{}:
      F11.MCL({Bool.and(M.cname_ok(b), Bool.not(M.is_free(M.nget(ns, j)))) == True{} : Bool}, j, hf)
    case Con{Fs.Kid{+n, +i}, +t}:
      KOK.c(String.eq(n, b), n, i, t, ns, b, j, {==}, hk, hf, +hk2 => +e => KF_OK(t, ns, b, j, hk2, e))

# FR1's facts with the kid taken
def HB_TAIL(+n: Nat, +B: Nat, +U: Nat, +D: Bool, +k: Fs.Kid, +r: List<&2, Fs.Kid>, +K: List<&2, Fs.Kid>, +O: Bool,
    +hb: {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(D, Bool.and(C4.kin(k <> r, K), O))) == True{} : Bool})
    -> {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(D, Bool.and(C4.kin(r, K), O))) == True{} : Bool}:
  +L = Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U))
  +X = Bool.and(D, Bool.and(C4.kin(k <> r, K), O))
  +hx = F1.andr(L, X, hb)
  +hy = F1.andr(D, Bool.and(C4.kin(k <> r, K), O), hx)
  F11.ANDT(L, Bool.and(D, Bool.and(C4.kin(r, K), O)), F1.andl(L, X, hb),
    F11.ANDT(D, Bool.and(C4.kin(r, K), O), F1.andl(D, Bool.and(C4.kin(k <> r, K), O), hx),
      F11.ANDT(C4.kin(r, K), O, C4.KIN_TAIL(k, r, K, F1.andl(C4.kin(k <> r, K), O, hy)), F1.andr(C4.kin(k <> r, K), O, hy))))

# the kid's walk: its entry pending, its frame on top
def CW_KID(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +pre: String, +kn: String, +i: Nat, +r: List<&2, Fs.Kid>, +g: Nat, +mt: List<&2, C4.Mf>, +va: M.Va,
    cw: C7.CW(w, roots0, B40, roots, C4.Mf{pre, Fs.Kid{kn, i} <> r, 1n+g} <> mt, va))
    -> Sigma<&1, &1, C7.CW(w, roots0, B40, roots, C4.Mf{String.append(String.append(pre, kn), "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> (C4.Mf{pre, r, 1n+g} <> mt), M.vemit(True{}, M.nget(Fs.nodes(w), i), i, String.append(pre, kn), w, va)), _ =>
       {Sm.kb_node(M.nget(Fs.nodes(w), i), B40) == True{} : Bool}>:
  match cw:
    case (ev, +hm):
      +ns = Fs.nodes(w)
      +nd = M.nget(ns, i)
      +sk = M.subkids(nd)
      +p2 = String.append(String.append(pre, kn), "/")
      +KB = C7.kbs(C4.Mf{pre, Fs.Kid{kn, i} <> r, 1n+g} <> mt, ns, B40)
      +hmf = F1.andl(C4.mfull(C4.Mf{pre, Fs.Kid{kn, i} <> r, 1n+g} <> mt, ns), Bool.and(KB, Sm.kb_roots(roots, w, B40)), hm)
      +ha = F1.andr(C4.mfull(C4.Mf{pre, Fs.Kid{kn, i} <> r, 1n+g} <> mt, ns), Bool.and(KB, Sm.kb_roots(roots, w, B40)), hm)
      +hk = F1.andl(KB, Sm.kb_roots(roots, w, B40), ha)
      +hr = F1.andr(KB, Sm.kb_roots(roots, w, B40), ha)
      +W1 = Sm.kb_w(1n+g, Fs.Kid{kn, i} <> r, ns, B40)
      +hw1 = F1.andl(W1, C7.kbs(mt, ns, B40), hk)
      +hkt = F1.andr(W1, C7.kbs(mt, ns, B40), hk)
      +N1 = Bool.and(Sm.kb_node(nd, B40), Sm.kb_w(g, sk, ns, B40))
      +hn1 = F1.andl(N1, Sm.kb_w(1n+g, r, ns, B40), hw1)
      +hwr = F1.andr(N1, Sm.kb_w(1n+g, r, ns, B40), hw1)
      +hkn = F1.andl(Sm.kb_node(nd, B40), Sm.kb_w(g, sk, ns, B40), hn1)
      +hws = F1.andr(Sm.kb_node(nd, B40), Sm.kb_w(g, sk, ns, B40), hn1)
      +V0 = C4.vks(C4.Mf{pre, Fs.Kid{kn, i} <> r, 1n+g} <> mt, w, va)
      +V1 = C4.vks(C4.Mf{p2, sk, g} <> (C4.Mf{pre, r, 1n+g} <> mt), w, M.vemit(True{}, nd, i, String.append(pre, kn), w, va))
      +ev2 = Equal.trans(M.Va, M.vroots(roots, True{}, w, V1), M.vroots(roots, True{}, w, V0), M.vroots(roots0, True{}, w, M.Va{[], []}),
        Equal.cong(M.Va, M.Va, z => M.vroots(roots, True{}, w, z), V1, V0, Equal.sym(M.Va, V0, V1, C4.VK_KID(pre, kn, i, r, g, mt, w, va))), ev)
      +KB2 = C7.kbs(C4.Mf{p2, sk, g} <> (C4.Mf{pre, r, 1n+g} <> mt), ns, B40)
      +hkb2 = F11.ANDT(Sm.kb_w(g, sk, ns, B40), C7.kbs(C4.Mf{pre, r, 1n+g} <> mt, ns, B40), hws, F11.ANDT(Sm.kb_w(1n+g, r, ns, B40), C7.kbs(mt, ns, B40), hwr, hkt))
      ((ev2, F11.ANDT(C4.mfull(C4.Mf{p2, sk, g} <> (C4.Mf{pre, r, 1n+g} <> mt), ns), Bool.and(KB2, Sm.kb_roots(roots, w, B40)),
         C4.MF_KID(pre, kn, i, r, g, mt, ns, hmf, p2), F11.ANDT(KB2, Sm.kb_roots(roots, w, B40), hkb2, hr))), hkn)

# the next kid, in the model frame's terms (word from_nat(n), prefix and
# names the model frame's): lstat'ed through the frame's descriptor
def KID4(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +n: Nat, +d: Nat, +pre: String, +kn: String, +i: Nat, +r: List<&2, Fs.Kid>, +g: Nat, +mt: List<&2, C4.Mf>, +rest: List<&2, Tar.Fr>,
    +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat,
    q: Sigma<&1, &1, C7.CW(w, roots0, B40, roots, C4.Mf{String.append(String.append(pre, kn), "/"), M.subkids(M.nget(Fs.nodes(w), i)), g} <> (C4.Mf{pre, r, 1n+g} <> mt), M.vemit(True{}, M.nget(Fs.nodes(w), i), i, String.append(pre, kn), w, M.Va{xs, hl})), _ => {Sm.kb_node(M.nget(Fs.nodes(w), i), B40) == True{} : Bool}>,
    +hB: {Nat.is_lt(B, 1n+M.flen(fds)) == True{} : Bool},
    +eg: {M.fget(fds, n) == M.FdOpen{d, False{}, 0n} : M.Fd},
    +hb: {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(M.is_dir(M.nget(Fs.nodes(w), d)), Bool.and(C4.kin(Fs.Kid{kn, i} <> r, M.kids_of(M.nget(Fs.nodes(w), d))), M.kids_ok(M.kids_of(M.nget(Fs.nodes(w), d)), Fs.nodes(w))))) == True{} : Bool},
    ft: C7.FR(rest, mt, w, fds, n, U),
    ct: C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds),
    bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots)),
    chk: C8.bok(Tar.bx_cfg(bx)))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_names(kn <> M.knames(r), U32.from_nat(n), pre, rest, Tar.Sc{roots, Tar.Fr{U32.from_nat(n), pre, kn <> M.knames(r)} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match q:
    case (cw2, +hkn):
      +ns = Fs.nodes(w)
      +nd = M.nget(ns, d)
      +K = M.kids_of(nd)
      +X = Bool.and(M.is_dir(nd), Bool.and(C4.kin(Fs.Kid{kn, i} <> r, K), M.kids_ok(K, ns)))
      +hx = HB_X(n, B, U, X, hb)
      +hU = HB_NU(n, B, U, X, hb)
      +hdir = F1.andl(M.is_dir(nd), Bool.and(C4.kin(Fs.Kid{kn, i} <> r, K), M.kids_ok(K, ns)), hx)
      +hy = F1.andr(M.is_dir(nd), Bool.and(C4.kin(Fs.Kid{kn, i} <> r, K), M.kids_ok(K, ns)), hx)
      +hkin = F1.andl(C4.kin(Fs.Kid{kn, i} <> r, K), M.kids_ok(K, ns), hy)
      +hkok = F1.andr(C4.kin(Fs.Kid{kn, i} <> r, K), M.kids_ok(K, ns), hy)
      +hok = KF_OK(K, ns, kn, i, hkok, C4.KIN_HEAD(kn, i, r, K, hkin))
      +hc = F1.andl(M.cname_ok(kn), Bool.not(M.is_free(M.nget(ns, i))), hok)
      +hn = NOT_T(M.is_free(M.nget(ns, i)), F1.andr(M.cname_ok(kn), Bool.not(M.is_free(M.nget(ns, i))), hok))
      +hD = F2.DFD(w, fds, n, d, False{}, 0n, eg, hdir)
      +hat = Equal.trans(M.Rv, M.at(M.Ps{w, fds}, Tar.m_dir(U32.from_nat(n)), kn, False{}), M.at(M.Ps{w, fds}, M.DFd{n}, kn, False{}), M.VHit{d, kn, i},
        Equal.cong(M.Dir, M.Rv, z => M.at(M.Ps{w, fds}, z, kn, False{}), Tar.m_dir(U32.from_nat(n)), M.DFd{n}, C5.MDIR(n, U, eU, hU)),
        C5.AT_KID(M.Ps{w, fds}, M.DFd{n}, d, kn, i, r, hc, hD, hkin, hn))
      +ha = Equal.cong(M.Sr, Tar.Ans, z => Tar.st_ans(z), Tar.m_stat(Bool.and(String.is_empty(kn), Bool.not(U32.is_eq(U32.from_nat(n), 4294967295))), M.Ps{w, fds}, U32.from_nat(n), kn, Tar.u_nz(0)), M.st_node(M.nget(ns, i), i, M.nlink(ns, i)),
        C5.KSTAT(M.Ps{w, fds}, n, d, kn, i, r, U, eU, hU, hc, hD, hkin, hn))
      +hb2 = HB_TAIL(n, B, U, M.is_dir(nd), Fs.Kid{kn, i}, r, K, M.kids_ok(K, ns), hb)
      (Tar.m_turn(Tar.sc_names(kn <> M.knames(r), U32.from_nat(n), pre, rest, Tar.Sc{roots, Tar.Fr{U32.from_nat(n), pre, kn <> M.knames(r)} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), ({==}, (fds, ({==}, ({==}, Inl{(C4.Mf{pre, r, 1n+g} <> mt, (xs, (hl, (B, (String.append(pre, kn), (i, (g, ((cw2, (bh, (chk, F11.ANDT(Sm.kb_node(M.nget(ns, i), B40), Bool.not(M.is_free(M.nget(ns, i))), hkn, Equal.cong(Bool, Bool, z => Bool.not(z), M.is_free(M.nget(ns, i)), False{}, hn))))), ((hB, ((n, (d, (({==}, (eg, ({==}, ({==}, hb2)))), ft))), (Inl{{==}}, ct))), (d, (kn, (hat, (C5.EMPTY_NE(kn, hc), ({==}, ha))))))))))))))})))))

# the next kid, in the model frame's terms (word from_nat(n), prefix and
# names the model frame's): lstat'ed through the frame's descriptor
def KID3(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +n: Nat, +d: Nat, +pre: String, +kn: String, +i: Nat, +r: List<&2, Fs.Kid>, +g: Nat, +mt: List<&2, C4.Mf>, +rest: List<&2, Tar.Fr>,
    +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat,
    cw: C7.CW(w, roots0, B40, roots, C4.Mf{pre, Fs.Kid{kn, i} <> r, 1n+g} <> mt, M.Va{xs, hl}),
    +hB: {Nat.is_lt(B, 1n+M.flen(fds)) == True{} : Bool},
    +eg: {M.fget(fds, n) == M.FdOpen{d, False{}, 0n} : M.Fd},
    +hb: {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(M.is_dir(M.nget(Fs.nodes(w), d)), Bool.and(C4.kin(Fs.Kid{kn, i} <> r, M.kids_of(M.nget(Fs.nodes(w), d))), M.kids_ok(M.kids_of(M.nget(Fs.nodes(w), d)), Fs.nodes(w))))) == True{} : Bool},
    ft: C7.FR(rest, mt, w, fds, n, U),
    ct: C7.CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds),
    bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots)),
    chk: C8.bok(Tar.bx_cfg(bx)))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_names(kn <> M.knames(r), U32.from_nat(n), pre, rest, Tar.Sc{roots, Tar.Fr{U32.from_nat(n), pre, kn <> M.knames(r)} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  KID4(w, roots0, U, B40, B64, eU, roots, n, d, pre, kn, i, r, g, mt, rest, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, xs, hl, B, CW_KID(w, roots0, B40, roots, pre, kn, i, r, g, mt, M.Va{xs, hl}, cw), hB, eg, hb, ft, ct, bh, chk)

def KID2(mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat,
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +fdw: U32, +pre: String, +c: String, +nt: List<&2, String>, +rest: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    cw: C7.CW(w, roots0, B40, roots, mfs, M.Va{xs, hl}),
    cs: CMS(w, U, B64, Tar.Fr{fdw, pre, c <> nt} <> rest, links, users, groups, odev, tot, fds, mfs, xs, hl, B),
    bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots)),
    chk: C8.bok(Tar.bx_cfg(bx)))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_names(c <> nt, fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match mfs:
    case Nil{}:
      match cs:
        case (+hB, cs2):
          match cs2:
            case (fr, ct):
              Empty.absurd(C8.G(w, roots0, U, B40, B64, Tar.sc_names(c <> nt, fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), fr)
    case Con{mf, +mt}:
      match mf:
        case C4.Mf{+pre2, ks, f}:
          match ks:
            case Nil{}:
              match cs:
                case (+hB, cs2):
                  match cs2:
                    case (fr, ct):
                      match fr:
                        case (+n, fq):
                          match fq:
                            case (+d, fq2):
                              match fq2:
                                case (fr1, ft):
                                  match fr1:
                                    case (efd, g1):
                                      match g1:
                                        case (eg, g2):
                                          match g2:
                                            case (epre, g3):
                                              match g3:
                                                case (enm, +hb):
                                                  Arr.C1.Bool.clash.ft(C8.G(w, roots0, U, B40, B64, Tar.sc_names(c <> nt, fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), Equal.cong(List<&2, String>, Bool, z => Tar.s_nil(z), c <> nt, [], enm))
            case Con{k, +r}:
              match k:
                case Fs.Kid{+kn, +i}:
                  match f:
                    case 0n:
                      match cw:
                        case (ev, +hm):
                          Empty.absurd(C8.G(w, roots0, U, B40, B64, Tar.sc_names(c <> nt, fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), C4.MF_ZERO(pre2, Fs.Kid{kn, i}, r, mt, Fs.nodes(w), F1.andl(C4.mfull(C4.Mf{pre2, Fs.Kid{kn, i} <> r, 0n} <> mt, Fs.nodes(w)), Bool.and(C7.kbs(C4.Mf{pre2, Fs.Kid{kn, i} <> r, 0n} <> mt, Fs.nodes(w), B40), Sm.kb_roots(roots, w, B40)), hm)))
                    case 1n+(+g):
                      match cs:
                        case (+hB, cs2):
                          match cs2:
                            case (fr, ct):
                              match fr:
                                case (+n, fq):
                                  match fq:
                                    case (+d, fq2):
                                      match fq2:
                                        case (fr1, ft):
                                          match fr1:
                                            case (+efd, g1):
                                              match g1:
                                                case (+eg, g2):
                                                  match g2:
                                                    case (+epre, g3):
                                                      match g3:
                                                        case (+enm, +hb):
                                                          %Equal.sym(List<&2, String>, c <> nt, kn <> M.knames(r), enm) : C8.G(w, roots0, U, B40, B64, Tar.sc_names(_, fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, _} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log})
                                                          %Equal.sym(String, pre, pre2, epre) : C8.G(w, roots0, U, B40, B64, Tar.sc_names(kn <> M.knames(r), fdw, _, rest, Tar.Sc{roots, Tar.Fr{fdw, _, kn <> M.knames(r)} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log})
                                                          %Equal.sym(U32, fdw, U32.from_nat(n), efd) : C8.G(w, roots0, U, B40, B64, Tar.sc_names(kn <> M.knames(r), _, pre2, rest, Tar.Sc{roots, Tar.Fr{_, pre2, kn <> M.knames(r)} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log})
                                                          KID3(w, roots0, U, B40, B64, eU, roots, n, d, pre2, kn, i, r, g, mt, rest, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, xs, hl, B, cw, hB, eg, hb, ft, ct, bh, chk)

# a frame's next name: lstat'ed through its descriptor (the model's next kid)
def SC_KID(
    +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +roots: List<&2, String>, +fdw: U32, +pre: String, +c: String, +nt: List<&2, String>, +rest: List<&2, Tar.Fr>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_names(c <> nt, fdw, pre, rest, Tar.Sc{roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, chk):
                  match ci:
                    case (cw, ci2):
                      match ci2:
                        case (+B, ci3):
                          match ci3:
                            case (cm, bh):
                              KID2(mfs, xs, hl, B, w, roots0, U, B40, B64, eU, roots, fdw, pre, c, nt, rest, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, cw,
                                CM_S(w, U, B64, roots, Tar.Fr{fdw, pre, c <> nt} <> rest, Tar.no_fd(), links, users, groups, warned, odev, oino, tot, fds, mfs, xs, hl, B, cm), bh, chk)

# Roots
# -----

def VW_NIL(f: Nat, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {M.vw(f, [], cd, w, pre, acc) == acc : M.Va}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      {==}

def FREE_EQ(n: Fs.Node, +h: {M.is_free(n) == True{} : Bool}) -> {n == Fs.NFree{} : Fs.Node}:
  match n:
    case Fs.NFree{}:
      {==}
    case Fs.NReg{m, d}:
      Arr.C1.Bool.clash.ft({Fs.NReg{m, d} == Fs.NFree{} : Fs.Node}, h)
    case Fs.NDir{m, ks}:
      Arr.C1.Bool.clash.ft({Fs.NDir{m, ks} == Fs.NFree{} : Fs.Node}, h)
    case Fs.NSym{m, t}:
      Arr.C1.Bool.clash.ft({Fs.NSym{m, t} == Fs.NFree{} : Fs.Node}, h)
    case Fs.NFifo{m}:
      Arr.C1.Bool.clash.ft({Fs.NFifo{m} == Fs.NFree{} : Fs.Node}, h)
    case Fs.NDev{m, x, y, z}:
      Arr.C1.Bool.clash.ft({Fs.NDev{m, x, y, z} == Fs.NFree{} : Fs.Node}, h)

def RN(n: Fs.Node, +h: {M.is_free(n) == False{} : Bool}) -> {Wo.root_node(n) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({Wo.root_node(Fs.NFree{}) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case Fs.NReg{m, d}:
      {==}
    case Fs.NDir{m, ks}:
      {==}
    case Fs.NSym{m, t}:
      {==}
    case Fs.NFifo{m}:
      {==}
    case Fs.NDev{m, x, y, z}:
      {==}

def ERK(e: M.Er) -> {C8.astat_bad(Tar.st_ans(M.SErr{e})) == True{} : Bool}:
  match e:
    case M.ENoEnt{}:
      {==}
    case M.EExist{}:
      {==}
    case M.ENotDir{}:
      {==}
    case M.ENotEmpty{}:
      {==}
    case M.EIsDir{}:
      {==}
    case M.EOther{}:
      {==}

def EMPTY_EQ(s: String, +h: {String.is_empty(s) == True{} : Bool}) -> {s == "" : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{c, t}:
      Arr.C1.Bool.clash.ft({SCon{c, t} == "" : String}, h)

def BH_ROOT(bad: Bool, +a: Bool, +x: Bool, +y: Bool, +hx: {x == True{} : Bool}, bh: C7.BH(bad, a, Bool.and(x, y))) -> C7.BH(bad, a, y):
  match bad:
    case True{}:
      bh
    case False{}:
      Equal.trans(Bool, a, Bool.and(x, y), y, bh, Equal.cong(Bool, Bool, z => Bool.and(z, y), x, True{}, hx))

# a root missed (x False): roots_hit of roots0 is False, error or not
def RHF0(bad: Bool, +a: Bool, +x: Bool, +y: Bool, +hx: {x == False{} : Bool}, bh: C7.BH(bad, a, Bool.and(x, y))) -> {a == False{} : Bool}:
  match bad:
    case True{}:
      bh
    case False{}:
      Equal.trans(Bool, a, Bool.and(x, y), False{}, bh, Equal.cong(Bool, Bool, z => Bool.and(z, y), x, False{}, hx))

# a root the walk skips (its vroot adds nothing): the walk part over the rest
def CW_SKIP(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +b: String, +rt: List<&2, String>, +va: M.Va,
    +hv: {M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), va) == va : M.Va}, cw: C7.CW(w, roots0, B40, b <> rt, [], va)) -> C7.CW(w, roots0, B40, rt, [], va):
  match cw:
    case (ev, +hm):
      (Equal.trans(M.Va, M.vroots(rt, True{}, w, va), M.vroots(rt, True{}, w, M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), va)), M.vroots(roots0, True{}, w, M.Va{[], []}),
        Equal.cong(M.Va, M.Va, z => M.vroots(rt, True{}, w, z), va, M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), va), Equal.sym(M.Va, M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), va), va, hv)), ev),
       F1.andr(Sm.kb_root(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w), B40), Sm.kb_roots(rt, w, B40), hm))

# a root missed (the walk skips it, the stat fails)
def RMISS(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, cw: C7.CW(w, roots0, B40, b <> rt, [], M.Va{xs, hl}), cm: C7.CM(w, U, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fds, [], xs, hl, B), bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, b <> rt)), chk: C8.bok(Tar.bx_cfg(bx)),
    +hv: {M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), M.Va{xs, hl}) == M.Va{xs, hl} : M.Va}, +hrm: {Wo.root_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)) == False{} : Bool}, +hbad: {C8.astat_bad(Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0)))) == True{} : Bool}) -> C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  +hr = RHF0(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.root_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), Wo.roots_hit(w, rt), hrm, bh)
  Inr{Inl{(([], (xs, (hl, (CW_SKIP(w, roots0, B40, b, rt, M.Va{xs, hl}, hv, cw), (B, (cm, (hr, chk))))))), ({==}, hbad))}}

# a stat that failed: the root's lookup through the model
def ABAD(+w: Fs.World, +fds: List<&2, M.Fd>, +b: String, +hne: {String.is_empty(b) == False{} : Bool}, +h: {C8.astat_bad(Tar.st_ans(M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)))) == True{} : Bool})
    -> {C8.astat_bad(Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0)))) == True{} : Bool}:
  %Equal.sym(Tar.Ans, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.st_ans(M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w))), Equal.cong(M.Sr, Tar.Ans, z => Tar.st_ans(z), Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0)), M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), C5.ROOT_STAT(w, fds, b, hne))) : {C8.astat_bad(_) == True{} : Bool}
  h

# a root found (a node that is not free): its entry pending, its frame
def RHIT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, cw: C7.CW(w, roots0, B40, b <> rt, [], M.Va{xs, hl}), cm: C7.CM(w, U, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fds, [], xs, hl, B), bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, b <> rt)), chk: C8.bok(Tar.bx_cfg(bx)), +dd: Nat, +cc: String, +i: Nat,
    +hres: {M.res(w, Fs.cwd(w), b, False{}) == M.VHit{dd, cc, i} : M.Rv}, +hnf: {M.is_free(M.nget(Fs.nodes(w), i)) == False{} : Bool}, +hne: {String.is_empty(b) == False{} : Bool}) -> C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  match cw:
    case (ev, +hm):
      +ns = Fs.nodes(w)
      +n = M.nget(ns, i)
      +sk = M.subkids(n)
      +p = M.root_path(b)
      +V1 = M.vroots(rt, True{}, w, C4.vks([C4.Mf{String.append(p, "/"), sk, M.nlen(Fs.nodes(w))}], w, M.vemit(True{}, n, i, p, w, M.Va{xs, hl})))
      +ev2 = Equal.trans(M.Va, V1, M.vroots(b <> rt, True{}, w, M.Va{xs, hl}), M.vroots(roots0, True{}, w, M.Va{[], []}), Equal.sym(M.Va, M.vroots(b <> rt, True{}, w, M.Va{xs, hl}), V1, C4.VR_HIT(b, rt, w, M.Va{xs, hl}, dd, cc, i, hres)), ev)
      +hkr0 = F1.andl(Sm.kb_root(M.res(w, Fs.cwd(w), b, False{}), ns, B40), Sm.kb_roots(rt, w, B40), hm)
      +hkr = Equal.trans(Bool, Sm.kb_root(M.VHit{dd, cc, i}, ns, B40), Sm.kb_root(M.res(w, Fs.cwd(w), b, False{}), ns, B40), True{}, Equal.cong(M.Rv, Bool, z => Sm.kb_root(z, ns, B40), M.VHit{dd, cc, i}, M.res(w, Fs.cwd(w), b, False{}), Equal.sym(M.Rv, M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, hres)), hkr0)
      +hkn = F1.andl(Sm.kb_node(n, B40), Sm.kb_w(M.nlen(Fs.nodes(w)), sk, ns, B40), hkr)
      +hkw = F1.andr(Sm.kb_node(n, B40), Sm.kb_w(M.nlen(Fs.nodes(w)), sk, ns, B40), hkr)
      +hm2 = F11.ANDT(C4.mfull([C4.Mf{String.append(p, "/"), sk, M.nlen(Fs.nodes(w))}], ns), Bool.and(C7.kbs([C4.Mf{String.append(p, "/"), sk, M.nlen(Fs.nodes(w))}], ns, B40), Sm.kb_roots(rt, w, B40)), CRW.ROOT_MFULL(w, String.append(p, "/"), i, we),
        F11.ANDT(C7.kbs([C4.Mf{String.append(p, "/"), sk, M.nlen(Fs.nodes(w))}], ns, B40), Sm.kb_roots(rt, w, B40), F11.ANDT(Sm.kb_w(M.nlen(Fs.nodes(w)), sk, ns, B40), True{}, hkw, {==}), F1.andr(Sm.kb_root(M.res(w, Fs.cwd(w), b, False{}), ns, B40), Sm.kb_roots(rt, w, B40), hm)))
      +hx = Equal.trans(Bool, Wo.root_rv(M.res(w, Fs.cwd(w), b, False{}), ns), Wo.root_rv(M.VHit{dd, cc, i}, ns), True{}, Equal.cong(M.Rv, Bool, z => Wo.root_rv(z, ns), M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, hres), RN(n, hnf))
      +hkf = F11.ANDT(Sm.kb_node(n, B40), Bool.not(M.is_free(n)), hkn, Equal.cong(Bool, Bool, z => Bool.not(z), M.is_free(n), False{}, hnf))
      +hat = Equal.trans(M.Rv, M.at(M.Ps{w, fds}, Tar.m_dir(4294967295), b, False{}), M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, C5.ROOT_AT(w, fds, b, False{}), hres)
      +ha = Equal.trans(Tar.Ans, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.st_ans(M.st_rv(M.res(w, Fs.cwd(w), b, False{}), ns)), C8.sti(w, i),
        Equal.cong(M.Sr, Tar.Ans, z => Tar.st_ans(z), Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0)), M.st_rv(M.res(w, Fs.cwd(w), b, False{}), ns), C5.ROOT_STAT(w, fds, b, hne)),
        Equal.cong(M.Rv, Tar.Ans, z => Tar.st_ans(M.st_rv(z, ns)), M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, hres))
      Inl{([], (xs, (hl, (B, (p, (i, (M.nlen(Fs.nodes(w)), (((ev2, hm2), (BH_ROOT(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.root_rv(M.res(w, Fs.cwd(w), b, False{}), ns), Wo.roots_hit(w, rt), hx, bh), (chk, hkf))), (cm, (dd, (cc, (hat, (hne, (R2.ROOT_PATH_EQ(b), ha))))))))))))))}

# a root found, by whether its node is free
def RHF(c: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, cw: C7.CW(w, roots0, B40, b <> rt, [], M.Va{xs, hl}), cm: C7.CM(w, U, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fds, [], xs, hl, B), bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, b <> rt)), chk: C8.bok(Tar.bx_cfg(bx)), +dd: Nat, +cc: String, +i: Nat,
    +hres: {M.res(w, Fs.cwd(w), b, False{}) == M.VHit{dd, cc, i} : M.Rv}, +hc: {M.is_free(M.nget(Fs.nodes(w), i)) == c : Bool}, +hne: {String.is_empty(b) == False{} : Bool}) -> C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  match c:
    case False{}:
      RHIT(w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, dd, cc, i, hres, hc, hne)
    case True{}:
      +ns = Fs.nodes(w)
      +hfe = FREE_EQ(M.nget(ns, i), hc)
      +p = M.root_path(b)
      +hv0 = Equal.cong(Fs.Node, M.Va, z => M.vw(M.nlen(Fs.nodes(w)), M.subkids(z), True{}, w, String.append(p, "/"), M.vemit(True{}, z, i, p, w, M.Va{xs, hl})), M.nget(ns, i), Fs.NFree{}, hfe)
      +hv1 = Equal.trans(M.Va, M.vroot(M.VHit{dd, cc, i}, True{}, w, p, M.Va{xs, hl}), M.vw(M.nlen(Fs.nodes(w)), [], True{}, w, String.append(p, "/"), M.Va{xs, hl}), M.Va{xs, hl}, hv0, VW_NIL(M.nlen(Fs.nodes(w)), True{}, w, String.append(p, "/"), M.Va{xs, hl}))
      +hv = Equal.trans(M.Va, M.vroot(M.res(w, Fs.cwd(w), b, False{}), True{}, w, p, M.Va{xs, hl}), M.vroot(M.VHit{dd, cc, i}, True{}, w, p, M.Va{xs, hl}), M.Va{xs, hl}, Equal.cong(M.Rv, M.Va, z => M.vroot(z, True{}, w, p, M.Va{xs, hl}), M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, hres), hv1)
      +hb0 = Equal.cong(Fs.Node, Bool, z => C8.astat_bad(Tar.st_ans(M.st_node(z, i, M.nlink(ns, i)))), M.nget(ns, i), Fs.NFree{}, hfe)
      +hb1 = Equal.trans(Bool, C8.astat_bad(Tar.st_ans(M.st_rv(M.res(w, Fs.cwd(w), b, False{}), ns))), C8.astat_bad(Tar.st_ans(M.st_rv(M.VHit{dd, cc, i}, ns))), True{}, Equal.cong(M.Rv, Bool, z => C8.astat_bad(Tar.st_ans(M.st_rv(z, ns))), M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, hres), hb0)
      +hrm = Equal.trans(Bool, Wo.root_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), Wo.root_rv(M.VHit{dd, cc, i}, ns), False{}, Equal.cong(M.Rv, Bool, z => Wo.root_rv(z, ns), M.res(w, Fs.cwd(w), b, False{}), M.VHit{dd, cc, i}, hres), Equal.cong(Fs.Node, Bool, z => Wo.root_node(z), M.nget(ns, i), Fs.NFree{}, hfe))
      RMISS(w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, hv, hrm, ABAD(w, fds, b, hne, hb1))

# a root's lookup, by its result
def RRV(rv: M.Rv, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, cw: C7.CW(w, roots0, B40, b <> rt, [], M.Va{xs, hl}), cm: C7.CM(w, U, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fds, [], xs, hl, B), bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, b <> rt)), chk: C8.bok(Tar.bx_cfg(bx)), +hres: {M.res(w, Fs.cwd(w), b, False{}) == rv : M.Rv}, +hne: {String.is_empty(b) == False{} : Bool}) -> C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  match rv:
    case M.VHit{+dd, +cc, +i}:
      RHF(M.is_free(M.nget(Fs.nodes(w), i)), w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, dd, cc, i, hres, {==}, hne)
    case M.VMiss{+d, +nm}:
      +hv = Equal.cong(M.Rv, M.Va, z => M.vroot(z, True{}, w, M.root_path(b), M.Va{xs, hl}), M.res(w, Fs.cwd(w), b, False{}), M.VMiss{d, nm}, hres)
      +hb = Equal.cong(M.Rv, Bool, z => C8.astat_bad(Tar.st_ans(M.st_rv(z, Fs.nodes(w)))), M.res(w, Fs.cwd(w), b, False{}), M.VMiss{d, nm}, hres)
      +hrm = Equal.cong(M.Rv, Bool, z => Wo.root_rv(z, Fs.nodes(w)), M.res(w, Fs.cwd(w), b, False{}), M.VMiss{d, nm}, hres)
      RMISS(w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, hv, hrm, ABAD(w, fds, b, hne, hb))
    case M.VErr{+e}:
      +hv = Equal.cong(M.Rv, M.Va, z => M.vroot(z, True{}, w, M.root_path(b), M.Va{xs, hl}), M.res(w, Fs.cwd(w), b, False{}), M.VErr{e}, hres)
      +hb = Equal.trans(Bool, C8.astat_bad(Tar.st_ans(M.st_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)))), C8.astat_bad(Tar.st_ans(M.SErr{e})), True{}, Equal.cong(M.Rv, Bool, z => C8.astat_bad(Tar.st_ans(M.st_rv(z, Fs.nodes(w)))), M.res(w, Fs.cwd(w), b, False{}), M.VErr{e}, hres), ERK(e))
      +hrm = Equal.cong(M.Rv, Bool, z => Wo.root_rv(z, Fs.nodes(w)), M.res(w, Fs.cwd(w), b, False{}), M.VErr{e}, hres)
      RMISS(w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, hv, hrm, ABAD(w, fds, b, hne, hb))

# a root lstat'ed from AT_FDCWD, by whether it is empty
def RST(c: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, cw: C7.CW(w, roots0, B40, b <> rt, [], M.Va{xs, hl}), cm: C7.CM(w, U, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fds, [], xs, hl, B), bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, b <> rt)), chk: C8.bok(Tar.bx_cfg(bx)), +he: {String.is_empty(b) == c : Bool}) -> C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  match c:
    case False{}:
      RRV(M.res(w, Fs.cwd(w), b, False{}), w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, {==}, he)
    case True{}:
      +hv = Equal.cong(Bool, M.Va, z => M.vroot(M.res_go(z, w, Fs.cwd(w), b, False{}), True{}, w, M.root_path(b), M.Va{xs, hl}), String.is_empty(b), True{}, he)
      +hrm = Equal.cong(Bool, Bool, z => Wo.root_rv(M.res_go(z, w, Fs.cwd(w), b, False{}), Fs.nodes(w)), String.is_empty(b), True{}, he)
      +hr = RHF0(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.root_rv(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), Wo.roots_hit(w, rt), hrm, bh)
      %Equal.sym(String, b, "", EMPTY_EQ(b, he)) : C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, _, Tar.root_path(_)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(_), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, _, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds)
      Inr{Inr{(([], (xs, (hl, (CW_SKIP(w, roots0, B40, b, rt, M.Va{xs, hl}, hv, cw), (B, (cm, (hr, chk))))))), ({==}, ({==}, {==})))}}

# the root's lstat, from the scan point (no model frame: the machine has none)
def R2N(mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    cw: C7.CW(w, roots0, B40, b <> rt, mfs, M.Va{xs, hl}), cm: C7.CM(w, U, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fds, mfs, xs, hl, B),
    bh: C7.BH(Tar.bx_is_bad(bx), Wo.roots_hit(w, roots0), Wo.roots_hit(w, b <> rt)), chk: C8.bok(Tar.bx_cfg(bx))) -> C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  match mfs:
    case Con{mf, mt}:
      Empty.absurd(C8.JK(w, roots0, U, B40, B64, Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.st_ans(Tar.m_stat(Bool.and(String.is_empty(b), Bool.not(U32.is_eq(4294967295, 4294967295))), M.Ps{w, fds}, 4294967295, b, Tar.u_nz(0))), Tar.Sc{rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds),
        CM_FR(w, U, B64, b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot, fds, mf <> mt, xs, hl, B, cm))
    case Nil{}:
      RST(String.is_empty(b), w, roots0, U, B40, B64, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, xs, hl, B, cw, cm, bh, chk, {==})

# a root: the warning first (once), else its lstat from AT_FDCWD
def ROOTW(warn: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +b: String, +rt: List<&2, String>, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.sc_root(warn, b, rt, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match warn:
    case True{}:
      (Tar.m_turn(Tar.sc_root(True{}, b, rt, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), ({==}, (fds, ({==}, ({==}, h)))))
    case False{}:
      match h:
        case (+mfs, h1):
          match h1:
            case (+xs, h2):
              match h2:
                case (+hl, h3):
                  match h3:
                    case (ci, chk):
                      match ci:
                        case (cw, ci2):
                          match ci2:
                            case (+B, ci3):
                              match ci3:
                                case (cm, bh):
                                  (Tar.m_turn(Tar.sc_root(False{}, b, rt, Tar.Sc{b <> rt, [], Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}), ({==}, (fds, ({==}, ({==}, R2N(mfs, xs, hl, B, w, roots0, U, B40, B64, eU, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, cw, cm, bh, chk))))))

# the scan's next request with no descriptor open: by the innermost frame
def SC_FR(frames: List<&2, Tar.Fr>, roots: List<&2, String>, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hd: {Tar.sc_done(Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}) == False{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.sc_frames(frames, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match frames:
    case Con{f, +rest}:
      match f:
        case Tar.Fr{+fdw, +pre, ns}:
          match ns:
            case Nil{}:
              SC_POP(w, roots0, U, B40, B64, eU, roots, fdw, pre, rest, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, h)
            case Con{+c, +nt}:
              SC_KID(w, roots0, U, B40, B64, eU, roots, fdw, pre, c, nt, rest, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, h)
    case Nil{}:
      match roots:
        case Nil{}:
          C8.DIEF(w, roots0, U, B40, B64, "tar: internal: the scan is done", Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}, Equal.sym(Bool, True{}, False{}, hd))
        case Con{+b, +rt}:
          ROOTW(Bool.and(Ustar.head_is(b, 47), Bool.not(warned)), w, roots0, U, B40, B64, eU, we, b, rt, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, h)

# SPT along open == no_fd
def TSPT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>,
    +e: {open == Tar.no_fd() : U32}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, bx, fds):
  %e : C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, _, links, users, groups, warned, odev, oino, tot}, bx, fds)
  h

def NX(c: Bool, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hc: {U32.is_eq(open, Tar.no_fd()) == c : Bool}, +hd: {Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == False{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds))
    -> C8.G(w, roots0, U, B40, B64, Tar.sc_next_go(c, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  match c:
    case False{}:
      C8.SC_CLOSE(w, roots0, U, B40, B64, eU, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, hc, h)
    case True{}:
      +e = Nt.ueq(open, Tar.no_fd(), hc)
      +hd2 = Equal.trans(Bool, Tar.sc_done(Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}), Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), False{}, Equal.cong(U32, Bool, z => Tar.sc_done(Tar.Sc{roots, frames, z, links, users, groups, warned, odev, oino, tot}), Tar.no_fd(), open, Equal.sym(U32, open, Tar.no_fd(), e)), hd)
      %Equal.sym(U32, open, Tar.no_fd(), e) : C8.G(w, roots0, U, B40, B64, Tar.sc_frames(frames, Tar.Sc{roots, frames, _, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log})
      SC_FR(frames, roots, w, roots0, U, B40, B64, eU, we, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, hd2, TSPT(w, roots0, U, B40, B64, eU, we, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fds, e, h))

# the scan's next request (sc_next) from a scan point
def SC_NEXT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +we: {Sm.walks_end(w) == True{} : Bool}, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +fuel: Nat, ob: Words.Sink, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>,
    +hd: {Tar.sc_done(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == False{} : Bool}, h: C8.SPT(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fds)) -> C8.G(w, roots0, U, B40, B64, Tar.sc_next(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log}):
  NX(U32.is_eq(open, Tar.no_fd()), w, roots0, U, B40, B64, eU, we, roots, frames, open, links, users, groups, warned, odev, oino, tot, bx, fds, fuel, ob, inp, out, th, tr, ms, log, {==}, hd, h)
