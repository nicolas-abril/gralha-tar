# tar_dies phase 3: what cr8's J says that the potential's decrease needs,
# with J handed back (J is linear; JDUP's package shape). The facts are
# world-free Bools of the state and the answer, recomputed per state (not
# carried): jf(st, a). Every create state: the error flag is down (nb; BH
# with create_ok, as roots_hit(w, roots0) holds). The answer is the one
# the state's request succeeds with: a stat's of a node of the model
# (never a socket: stt_t != 7), an fstat's not the archive's own (the
# model's dev is 1, the output's odev 0), opens/readlinks with no error,
# a read in full (rd_ok), arrays for the batch writes; the stream's zero
# blocks only once the scan is done (as J). Under create_ok the scan's
# failure branches of J (a root missed, an open failed: SPN with
# roots_hit False) are refuted.
#   JFACT(w, roots0, U, B40, B64, st, -a, mw, +hok: {create_ok == True}, j: C8.J(.., st, a, mw))
#     : JFP = Sigma s m. {s == st} x {m == mw} x C8.J(.., s, a, m) x {jf(s, a) == True}
# Use as JDUP's: through a helper matching the package, rewrite the goal
# with the two equations.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../small.bend as Sm
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cr8.bend as C8
import ./crj.bend as CRJ
import ./rl1.bend as R1
import ../fst.bend as Ft
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr

# The facts
# ---------

# the error flag is down
def nb(+bx: Tar.Bx) -> Bool:
  Bool.not(Tar.bx_is_bad(bx))

# a stat that succeeded, of no socket
def kst(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AStat{k, v, ws}:
      Bool.and(U32.is_eq(k, 0), Bool.not(U32.is_eq(Tar.stt_t(Tar.stt_of(ws)), 7)))
    case _:
      False{}

# an fstat that succeeded, not of the archive itself
def kfs(a: Tar.Ans, +sc: Tar.Sc) -> Bool:
  match a:
    case Tar.AStat{k, v, ws}:
      Bool.and(U32.is_eq(k, 0), Bool.not(Tar.sc_self(sc, Tar.stt_of(ws))))
    case _:
      False{}

# an open that succeeded
def akv0(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AKv{k, v}:
      U32.is_eq(k, 0)
    case _:
      False{}

# a directory's names
def anm(a: Tar.Ans) -> Bool:
  match a:
    case Tar.ANames{err, names}:
      True{}
    case _:
      False{}

# a string with no error (readlink)
def astr0(a: Tar.Ans) -> Bool:
  match a:
    case Tar.AStr{err, s}:
      U32.is_eq(err, 0)
    case _:
      False{}

# per scan request
def skg(k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc) -> Bool:
  match k:
    case Tar.KGo{}:
      True{}
    case Tar.KStat{d, name, path}:
      kst(a)
    case Tar.KOpenF{path}:
      akv0(a)
    case Tar.KFstat{fd, path}:
      kfs(a, sc)
    case Tar.KOpenD{st, path}:
      akv0(a)
    case Tar.KReadD{st, fd, path}:
      anm(a)
    case Tar.KLink{st, path}:
      astr0(a)
    case Tar.KErr{line}:
      C8.is_str(a)
    case Tar.KUser{pm}:
      C8.is_str(a)
    case Tar.KGroup{pm, un}:
      C8.is_str(a)
    case Tar.KEmit{h, fd, size, path}:
      False{}

# per state (non-create states: J is Empty)
def jf(st: Tar.St, a: Tar.Ans) -> Bool:
  match st:
    case Tar.SCrHead{sc, +bx}:
      Bool.and(nb(bx), C8.is_arr(a))
    case Tar.SScan{k, +sc, fuel, ob, +bx}:
      Bool.and(nb(bx), skg(k, a, sc))
    case Tar.SCRead{fuel, more, src, cap, pos, +n, path, +sc, +bx}:
      Bool.and(nb(bx), Bool.and(C8.rd_ok(a, n), C8.imp(C8.zd(src), Tar.sc_done(sc))))
    case Tar.SCRd{fuel, more, src, arr, cap, pos, +sc, +bx}:
      Bool.and(nb(bx), Bool.and(C8.is_go(a), C8.imp(C8.zd(src), Tar.sc_done(sc))))
    case Tar.SCPlain{src, done, +sc, +bx}:
      Bool.and(nb(bx), Bool.and(C8.is_arr(a), Bool.and(C8.imp(C8.zd(src), Tar.sc_done(sc)), C8.imp(done, Tar.sc_done(sc)))))
    case Tar.SCParts{parts, kk, +sc, +bx}:
      Bool.and(nb(bx), Bool.and(C8.is_arr(a), C8.kz(kk, Tar.sc_done(sc))))
    case Tar.SCTrail{+bx}:
      Bool.and(nb(bx), C8.is_arr(a))
    case _:
      False{}

# Lemmas
# ------

def AND2(-a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

# roots_hit(w, roots0) False contradicts create_ok
def RHF(+w: Fs.World, +roots0: List<&2, String>, e: {Wo.roots_hit(w, roots0) == False{} : Bool}, +hok: {Wo.create_ok(w, roots0) == True{} : Bool}, -R: Type) -> R:
  +h = Equal.trans(Bool, False{}, Wo.create_ok(w, roots0), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, Wo.ents_fit(M.entries(w, roots0), U64.zero())), False{}, Wo.roots_hit(w, roots0), Equal.sym(Bool, Wo.roots_hit(w, roots0), False{}, e)), hok)
  Arr.C1.Bool.clash.ft(R, h)

# the error flag is down: BH up would make roots_hit(w, roots0) False
def NB(bad: Bool, +w: Fs.World, +roots0: List<&2, String>, +b: Bool, bh: C7.BH(bad, Wo.roots_hit(w, roots0), b), +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {Bool.not(bad) == True{} : Bool}:
  match bad:
    case True{}:
      RHF(w, roots0, bh, hok, {Bool.not(True{}) == True{} : Bool})
    case False{}:
      {==}

def NBS(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPT(w, roots0, U, B40, B64, sc, bx, fds), +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {nb(bx) == True{} : Bool}:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (ci, bk):
                  match ci:
                    case (cw, c1):
                      match c1:
                        case (+B, c2):
                          match c2:
                            case (cm, bh):
                              NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, hok)

def NBK(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat,
    h: C8.PK(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g), +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {nb(bx) == True{} : Bool}:
  match h:
    case (cw, h1):
      match h1:
        case (bh, h2):
          NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, hok)

def NBB(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String, h: C8.PB(w, roots0, U, B40, B64, sc, bx, fdc, i, path), +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {nb(bx) == True{} : Bool}:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (+B, h4):
                  match h4:
                    case (+g, h5):
                      match h5:
                        case (pk, cm):
                          NBK(w, roots0, U, B40, B64, sc, bx, fdc, mfs, xs, hl, B, path, i, g, pk, hok)

def NBE(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +pm: Tar.Pm, h: C8.EM(w, roots0, U, B40, B64, sc, bx, fds, pm), +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {nb(bx) == True{} : Bool}:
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
                                                      NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, roots), bh, hok)

# a scan point that missed a root: refuted under create_ok
def SPNX(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, h: C8.SPN(w, roots0, U, B40, B64, sc, bx, fds), +hok: {Wo.create_ok(w, roots0) == True{} : Bool}, -R: Type) -> R:
  match h:
    case (+mfs, h1):
      match h1:
        case (+xs, h2):
          match h2:
            case (+hl, h3):
              match h3:
                case (cw, h4):
                  match h4:
                    case (+B, h5):
                      match h5:
                        case (cm, h6):
                          match h6:
                            case (e, bk):
                              RHF(w, roots0, e, hok, R)

# the model's stat of a node that is not free: no error, no socket
def KSN(n: Fs.Node, +i: Nat, +nl: Nat, +B40: Nat, +h: {Bool.and(Sm.kb_node(n, B40), Bool.not(M.is_free(n))) == True{} : Bool}) -> {kst(Tar.st_ans(M.st_node(n, i, nl))) == True{} : Bool}:
  match n:
    case Fs.NReg{m, +d}:
      match m:
        case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:
          %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{1, Fs.Meta{mode, mt, ns, uid, gid}, List.length(&2, U32, d), i, nl, 0, 0})), Tar.Stt{1, mode, uid, gid, U64.from_nat(List.length(&2, U32, d)), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), 0, 0}, R1.STTV(1, mode, mt, ns, uid, gid, List.length(&2, U32, d), i, nl, 0, 0)) : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}
          {==}
    case Fs.NDir{m, ks}:
      match m:
        case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:
          %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{2, Fs.Meta{mode, mt, ns, uid, gid}, 0n, i, nl, 0, 0})), Tar.Stt{2, mode, uid, gid, U64.from_nat(0n), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), 0, 0}, R1.STTV(2, mode, mt, ns, uid, gid, 0n, i, nl, 0, 0)) : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}
          {==}
    case Fs.NSym{m, +t}:
      match m:
        case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:
          %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{3, Fs.Meta{mode, mt, ns, uid, gid}, String.length(t), i, nl, 0, 0})), Tar.Stt{3, mode, uid, gid, U64.from_nat(String.length(t)), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), 0, 0}, R1.STTV(3, mode, mt, ns, uid, gid, String.length(t), i, nl, 0, 0)) : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}
          {==}
    case Fs.NFifo{m}:
      match m:
        case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:
          %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{4, Fs.Meta{mode, mt, ns, uid, gid}, 0n, i, nl, 0, 0})), Tar.Stt{4, mode, uid, gid, U64.from_nat(0n), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), 0, 0}, R1.STTV(4, mode, mt, ns, uid, gid, 0n, i, nl, 0, 0)) : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}
          {==}
    case Fs.NDev{m, blk, +x, +y}:
      match m:
        case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:
          match blk:
            case False{}:
              %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{5, Fs.Meta{mode, mt, ns, uid, gid}, 0n, i, nl, x, y})), Tar.Stt{5, mode, uid, gid, U64.from_nat(0n), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), x, y}, R1.STTV(5, mode, mt, ns, uid, gid, 0n, i, nl, x, y)) : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}
              {==}
            case True{}:
              %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{6, Fs.Meta{mode, mt, ns, uid, gid}, 0n, i, nl, x, y})), Tar.Stt{6, mode, uid, gid, U64.from_nat(0n), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(nl), x, y}, R1.STTV(6, mode, mt, ns, uid, gid, 0n, i, nl, x, y)) : {Bool.and(U32.is_eq(0, 0), Bool.not(U32.is_eq(Tar.stt_t(_), 7))) == True{} : Bool}
              {==}
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({kst(Tar.st_ans(M.st_node(n, i, nl))) == True{} : Bool}, h)

def KSF(+w: Fs.World, +i: Nat, +B40: Nat, -a: Tar.Ans, ea: {a == C8.sti(w, i) : Tar.Ans},
    +e: {Bool.and(Sm.kb_node(M.nget(Fs.nodes(w), i), B40), Bool.not(M.is_free(M.nget(Fs.nodes(w), i)))) == True{} : Bool}) -> {kst(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, C8.sti(w, i), ea) : {kst(_) == True{} : Bool}
  KSN(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i), B40, e)

# KStat's fact from the member pending
def KSTF(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat, +p: String, +i: Nat, +g: Nat,
    -a: Tar.Ans, h: C8.PK(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g), ea: {a == C8.sti(w, i) : Tar.Ans}, +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {Bool.and(nb(bx), kst(a)) == True{} : Bool}:
  match h:
    case (cw, h1):
      match h1:
        case (bh, h2):
          match h2:
            case (bk, +e):
              AND2(nb(bx), kst(a), NB(Tar.bx_is_bad(bx), w, roots0, Wo.roots_hit(w, Tar.sc_roots_of(sc)), bh, hok), KSF(w, i, B40, a, ea, e))

# the fstat of the member's regular file: not the output (odev 0, the
# model's dev 1)
def KFS2(m: Fs.Meta, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +w: Fs.World, +i: Nat, +data: List<&2, U32>, -a: Tar.Ans, +e5: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, ea: {a == C8.sti(w, i) : Tar.Ans},
    +e7: {odev == U64.zero() : U64.U64}) -> {kfs(a, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == True{} : Bool}:
  match m:
    case Fs.Meta{+mode, +mt, +ns, +uid, +gid}:
      %Equal.sym(Tar.Ans, a, C8.sti(w, i), ea) : {kfs(_, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == True{} : Bool}
      %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{Fs.Meta{mode, mt, ns, uid, gid}, data}, e5) : {kfs(Tar.st_ans(M.st_node(_, i, M.nlink(Fs.nodes(w), i))), Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}) == True{} : Bool}
      %Equal.sym(Tar.Stt, Tar.stt_of(Tar.st_words(M.St{1, Fs.Meta{mode, mt, ns, uid, gid}, List.length(&2, U32, data), i, M.nlink(Fs.nodes(w), i), 0, 0})), Tar.Stt{1, mode, uid, gid, U64.from_nat(List.length(&2, U32, data)), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(M.nlink(Fs.nodes(w), i)), 0, 0}, R1.STTV(1, mode, mt, ns, uid, gid, List.length(&2, U32, data), i, M.nlink(Fs.nodes(w), i), 0, 0)) : {Bool.and(U32.is_eq(0, 0), Bool.not(Tar.sc_self(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, _))) == True{} : Bool}
      %Equal.sym(U64.U64, odev, U64.zero(), e7) : {Bool.and(U32.is_eq(0, 0), Bool.not(Tar.sc_self(Tar.Sc{roots, frames, open, links, users, groups, warned, _, oino, tot}, Tar.Stt{1, mode, uid, gid, U64.from_nat(List.length(&2, U32, data)), mt, ns, U64.U64{0, 1}, U64.from_nat(i), U32.from_nat(M.nlink(Fs.nodes(w), i)), 0, 0}))) == True{} : Bool}
      {==}

def KFF(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bx: Tar.Bx, +fdc: List<&2, M.Fd>, +i: Nat, +path: String, -a: Tar.Ans, h: C8.PB(w, roots0, U, B40, B64, sc, bx, fdc, i, path), +m: Fs.Meta, +data: List<&2, U32>,
    +e5: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, ea: {a == C8.sti(w, i) : Tar.Ans}, +hok: {Wo.create_ok(w, roots0) == True{} : Bool}) -> {Bool.and(nb(bx), kfs(a, sc)) == True{} : Bool}:
  match sc:
    case Tar.Sc{+roots, +frames, +open, +links, +users, +groups, +warned, +odev, +oino, +tot}:
      match h:
        case (+mfs, h1):
          match h1:
            case (+xs, h2):
              match h2:
                case (+hl, h3):
                  match h3:
                    case (+B, h4):
                      match h4:
                        case (+g, h5):
                          match h5:
                            case (pk, cm):
                              match cm:
                                case (hB, c1):
                                  match c1:
                                    case (fr, c2):
                                      match c2:
                                        case (op, ct):
                                          match ct:
                                            case (t1, u1):
                                              match u1:
                                                case (t2, u2):
                                                  match u2:
                                                    case (t3, u3):
                                                      match u3:
                                                        case (t4, u4):
                                                          match u4:
                                                            case (t5, u5):
                                                              match u5:
                                                                case (t6, u6):
                                                                  match u6:
                                                                    case (+e7, t8):
                                                                      AND2(nb(bx), kfs(a, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), NBK(w, roots0, U, B40, B64, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, bx, fdc, mfs, xs, hl, B, path, i, g, pk, hok), KFS2(m, roots, frames, open, links, users, groups, warned, odev, oino, tot, w, i, data, a, e5, ea, e7))

# an answer equal to a good one
def AKV(-a: Tar.Ans, -x: U32, ea: {a == Tar.AKv{0, x} : Tar.Ans}) -> {akv0(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.AKv{0, x}, ea) : {akv0(_) == True{} : Bool}
  {==}

def ANM(-a: Tar.Ans, -xs: List<String>, ea: {a == Tar.ANames{0, xs} : Tar.Ans}) -> {anm(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.ANames{0, xs}, ea) : {anm(_) == True{} : Bool}
  {==}

def AS0(-a: Tar.Ans, -s: String, ea: {a == Tar.AStr{0, s} : Tar.Ans}) -> {astr0(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.AStr{0, s}, ea) : {astr0(_) == True{} : Bool}
  {==}

def ASS(-a: Tar.Ans, -s: String, ea: {a == Tar.AStr{0, s} : Tar.Ans}) -> {C8.is_str(a) == True{} : Bool}:
  %Equal.sym(Tar.Ans, a, Tar.AStr{0, s}, ea) : {C8.is_str(_) == True{} : Bool}
  {==}

# The package
# -----------

def JFP(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, -st: Tar.St, -a: Tar.Ans, -mw: Tar.Mw) -> Type:
  Sigma<&1, &1, Tar.St, s => Sigma<&1, &1, Tar.Mw, m => Sigma<&1, &1, {s == st : Tar.St}, _ => Sigma<&1, &1, {m == mw : Tar.Mw}, _ =>
  Sigma<&1, &1, C8.J(w, roots0, U, B40, B64, s, a, m), _ => {jf(s, a) == True{} : Bool}>>>>>

def MKF(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, s: Tar.St, -a: Tar.Ans, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps},
    +hak: {C8.ak(s, a) == True{} : Bool}, x: C8.JS(w, roots0, U, B40, B64, s, a, fds), +f: {jf(s, a) == True{} : Bool}) -> JFP(w, roots0, U, B40, B64, s, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}):
  (s, (Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}, ({==}, ({==}, ((fds, (hps, (hak, x))), f)))))

# a scan state, by its request
def JKX(k: Tar.Sk, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, -a: Tar.Ans, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}, +hak: {C8.sk_ok(k, a) == True{} : Bool}, +hok: {Wo.create_ok(w, roots0) == True{} : Bool},
    js: C8.JK(w, roots0, U, B40, B64, k, a, sc, bx, fds)) -> JFP(w, roots0, U, B40, B64, Tar.SScan{k, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}):
  match k:
    case Tar.KGo{}:
      CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, js, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KGo{}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KGo{}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, x1, AND2(nb(bx), True{}, NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), {==})))
    case Tar.KStat{+d, +name, +path}:
      match js:
        case Inl{q}:
          match q:
            case (+mfs, r0):
              match r0:
                case (+xs, r1):
                  match r1:
                    case (+hl, r2):
                      match r2:
                        case (+B, r3):
                          match r3:
                            case (+p, r4):
                              match r4:
                                case (+i, r5):
                                  match r5:
                                    case (+g, r6):
                                      match r6:
                                        case (pk, r7):
                                          match r7:
                                            case (cm, r8):
                                              match r8:
                                                case (+dd, r9):
                                                  match r9:
                                                    case (+cc, r10):
                                                      match r10:
                                                        case (+e1, r11):
                                                          match r11:
                                                            case (+e2, r12):
                                                              match r12:
                                                                case (+e3, ea):
                                                                  CRJ.PKD(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g, pk, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), p1 => p2 => CRJ.EQK(Tar.Ans, a, C8.sti(w, i), ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, Inl{(mfs, (xs, (hl, (B, (p, (i, (g, (p1, (cm, (dd, (cc, (e1, (e2, (e3, a1))))))))))))))}, KSTF(w, roots0, U, B40, B64, sc, bx, fds, mfs, xs, hl, B, p, i, g, a, p2, a2, hok))))
        case Inr{q}:
          match q:
            case Inl{r}:
              match r:
                case (sp, r1):
                  SPNX(w, roots0, U, B40, B64, sc, bx, fds, sp, hok, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
            case Inr{r}:
              match r:
                case (sp, r1):
                  SPNX(w, roots0, U, B40, B64, sc, bx, fds, sp, hok, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KStat{d, name, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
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
                                      CRJ.PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenF{path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), b1 => b2 => CRJ.EQK(Tar.Ans, a, Tar.AKv{0, U32.from_nat(M.flen(fds1))}, ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenF{path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenF{path}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (fds1, (i, (m, (data, (e1, (e2, (a1, (e4, b1)))))))), AND2(nb(bx), akv0(a), NBB(w, roots0, U, B40, B64, sc, bx, fds1, i, path, b2, hok), AKV(a, U32.from_nat(M.flen(fds1)), a2)))))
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
                                          CRJ.PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KFstat{fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), b1 => b2 => CRJ.EQK(Tar.Ans, a, C8.sti(w, i), ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KFstat{fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KFstat{fd, path}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (fds1, (i, (m, (data, (e1, (e2, (e3, (a1, (e5, b1))))))))), KFF(w, roots0, U, B40, B64, sc, bx, fds1, i, path, a, b2, m, data, e5, a2, hok))))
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
                                              CRJ.PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), b1 => b2 => CRJ.EQK(Tar.Ans, a, Tar.AKv{0, U32.from_nat(M.flen(fds1))}, ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, Inl{(fds1, (i, (m, (ks, (e1, (e2, (a1, (e4, (e5, b1)))))))))}, AND2(nb(bx), akv0(a), NBB(w, roots0, U, B40, B64, sc, bx, fds1, i, path, b2, hok), AKV(a, U32.from_nat(M.flen(fds1)), a2)))))
        case Inr{q}:
          match q:
            case (sp, e):
              SPNX(w, roots0, U, B40, B64, sc, bx, fds, sp, hok, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KOpenD{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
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
                                              CRJ.PBD(w, roots0, U, B40, B64, sc, bx, fds1, i, path, pb, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KReadD{st, fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), b1 => b2 => CRJ.EQK(Tar.Ans, a, Tar.ANames{0, Tar.strs(M.knames(ks))}, ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KReadD{st, fd, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KReadD{st, fd, path}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (fds1, (i, (m, (ks, (e1, (e2, (e3, (a1, (e5, (e6, b1)))))))))), AND2(nb(bx), anm(a), NBB(w, roots0, U, B40, B64, sc, bx, fds1, i, path, b2, hok), ANM(a, Tar.strs(M.knames(ks)), a2)))))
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
                              CRJ.PBD(w, roots0, U, B40, B64, sc, bx, fds, i, path, pb, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KLink{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), b1 => b2 => CRJ.EQK(Tar.Ans, a, Tar.AStr{0, tg}, ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KLink{st, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KLink{st, path}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (i, (m, (tg, (e1, (e2, (a1, b1)))))), AND2(nb(bx), astr0(a), NBB(w, roots0, U, B40, B64, sc, bx, fds, i, path, b2, hok), AS0(a, tg, a2)))))
    case Tar.KErr{+line}:
      CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, js, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KErr{line}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KErr{line}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, x1, AND2(nb(bx), C8.is_str(a), NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), hak)))
    case Tar.KUser{+pm}:
      match js:
        case (em, ea):
          CRJ.EMD(w, roots0, U, B40, B64, sc, bx, fds, pm, em, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), m1 => m2 => CRJ.EQK(Tar.Ans, a, Tar.AStr{0, M.acct_name(Fs.users(w), Tar.pm_uid(pm))}, ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KUser{pm}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (m1, a1), AND2(nb(bx), C8.is_str(a), NBE(w, roots0, U, B40, B64, sc, bx, fds, pm, m2, hok), ASS(a, M.acct_name(Fs.users(w), Tar.pm_uid(pm)), a2)))))
    case Tar.KGroup{+pm, +un}:
      match js:
        case (em, r1):
          match r1:
            case (+e, ea):
              CRJ.EMD(w, roots0, U, B40, B64, sc, bx, fds, pm, em, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KGroup{pm, un}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), m1 => m2 => CRJ.EQK(Tar.Ans, a, Tar.AStr{0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm))}, ea, JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KGroup{pm, un}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), a1 => a2 => MKF(w, roots0, U, B40, B64, Tar.SScan{Tar.KGroup{pm, un}, sc, fuel, ob, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (m1, (e, a1)), AND2(nb(bx), C8.is_str(a), NBE(w, roots0, U, B40, B64, sc, bx, fds, pm, m2, hok), ASS(a, M.acct_name(Fs.groups(w), Tar.pm_gid(pm)), a2)))))
    case Tar.KEmit{h, fd, size, path}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SScan{Tar.KEmit{h, fd, size, path}, sc, fuel, ob, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)

# a state, by its kind
def JSX(st: Tar.St, +w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, -a: Tar.Ans, +ps: M.Ps, inp: List<&2, U32>, out: List<&2, U32>, +th: U32, tr: List<&2, Ft.Ev>, ms: List<&2, Fs.Mut>, log: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>, +hps: {ps == M.Ps{w, fds} : M.Ps}, +hak: {C8.ak(st, a) == True{} : Bool}, +hok: {Wo.create_ok(w, roots0) == True{} : Bool}, js: C8.JS(w, roots0, U, B40, B64, st, a, fds)) -> JFP(w, roots0, U, B40, B64, st, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}):
  match st:
    case Tar.SArgs{}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SArgs{}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SEnv{}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SEnv{}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SThreads{f0, f1, f2, f3, f4}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SThreads{f0, f1, f2, f3, f4}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SMan{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SMan{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SManSay{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SManSay{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCreated{f0, f1}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SCreated{f0, f1}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SHead{f0, f1}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SHead{f0, f1}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SFillW{f0, f1, f2, f3, f4, f5, f6, f7, f8}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SFillW{f0, f1, f2, f3, f4, f5, f6, f7, f8}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SPlainW{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SPlainW{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SParts{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SParts{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXIn{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXIn{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SWalk{f0, f1, f2, f3, f4, f5, f6}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SWalk{f0, f1, f2, f3, f4, f5, f6}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXSay{f0, f1, f2, f3, f4, f5, f6, f7}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXSay{f0, f1, f2, f3, f4, f5, f6, f7}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXPut{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXPut{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLSize{f0}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SLSize{f0}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLFirst{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SLFirst{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLNext{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SLNext{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLHdr{f0, f1, f2, f3, f4}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SLHdr{f0, f1, f2, f3, f4}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXSize{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXSize{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXFirst{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXFirst{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOIn{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOIn{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLv{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SLv{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOArr{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOArr{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXa{f0, f1, f2, f3, f4, f5, f6, f7}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXa{f0, f1, f2, f3, f4, f5, f6, f7}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXEnt{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXEnt{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXEntW{f0, f1}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXEntW{f0, f1}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SX{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SX{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXMeta{f0, f1, f2, f3, f4, f5, f6, f7}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXMeta{f0, f1, f2, f3, f4, f5, f6, f7}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXClose{f0, f1, f2, f3, f4, f5, f6}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXClose{f0, f1, f2, f3, f4, f5, f6}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXStop{f0, f1, f2, f3}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXStop{f0, f1, f2, f3}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXChk{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXChk{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXChk2{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXChk2{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXWho{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXWho{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOIn2{f0, f1, f2, f3, f4, f5, f6, f7, f8}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOIn2{f0, f1, f2, f3, f4, f5, f6, f7, f8}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOFeed{f0, f1, f2, f3, f4, f5, f6, f7, f8}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOFeed{f0, f1, f2, f3, f4, f5, f6, f7, f8}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOFeedIn{f0, f1, f2, f3, f4, f5, f6, f7, f8, f9}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOFeedIn{f0, f1, f2, f3, f4, f5, f6, f7, f8, f9}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOYield{f0, f1, f2, f3, f4, f5, f6}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOYield{f0, f1, f2, f3, f4, f5, f6}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SOWin{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SOWin{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SORd{f0, f1, f2, f3, f4, f5}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SORd{f0, f1, f2, f3, f4, f5}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SXOpen{f0, f1, f2}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SXOpen{f0, f1, f2}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SLOpen{}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SLOpen{}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCrOut{f0, f1}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SCrOut{f0, f1}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCrId{f0, f1}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SCrId{f0, f1}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SCrHead{+sc, +bx}:
      CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, js, JFP(w, roots0, U, B40, B64, Tar.SCrHead{sc, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SCrHead{sc, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, x1, AND2(nb(bx), C8.is_arr(a), NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), hak)))
    case Tar.SScan{k, +sc, fuel, ob, +bx}:
      JKX(k, w, roots0, U, B40, B64, sc, fuel, ob, bx, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, hok, js)
    case Tar.SCRead{fuel, more, src, +cap, +pos, +n, +path, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, +ez):
              CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JFP(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (di, (x1, ez)), AND2(nb(bx), Bool.and(C8.rd_ok(a, n), C8.imp(C8.zd(src), Tar.sc_done(sc))), NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), AND2(C8.rd_ok(a, n), C8.imp(C8.zd(src), Tar.sc_done(sc)), hak, ez))))
    case Tar.SCRd{fuel, more, src, arr, +cap, +pos, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, +ez):
              CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JFP(w, roots0, U, B40, B64, Tar.SCRd{fuel, more, src, arr, cap, pos, sc, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SCRd{fuel, more, src, arr, cap, pos, sc, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (di, (x1, ez)), AND2(nb(bx), Bool.and(C8.is_go(a), C8.imp(C8.zd(src), Tar.sc_done(sc))), NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), AND2(C8.is_go(a), C8.imp(C8.zd(src), Tar.sc_done(sc)), hak, ez))))
    case Tar.SCPlain{src, done, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, r2):
              match r2:
                case (+ez, +ed):
                  CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JFP(w, roots0, U, B40, B64, Tar.SCPlain{src, done, sc, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SCPlain{src, done, sc, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (di, (x1, (ez, ed))), AND2(nb(bx), Bool.and(C8.is_arr(a), Bool.and(C8.imp(C8.zd(src), Tar.sc_done(sc)), C8.imp(done, Tar.sc_done(sc)))), NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), AND2(C8.is_arr(a), Bool.and(C8.imp(C8.zd(src), Tar.sc_done(sc)), C8.imp(done, Tar.sc_done(sc))), hak, AND2(C8.imp(C8.zd(src), Tar.sc_done(sc)), C8.imp(done, Tar.sc_done(sc)), ez, ed)))))
    case Tar.SCParts{parts, kk, +sc, +bx}:
      match js:
        case (di, r1):
          match r1:
            case (sp, +ez):
              CRJ.SPTD(w, roots0, U, B40, B64, sc, bx, fds, sp, JFP(w, roots0, U, B40, B64, Tar.SCParts{parts, kk, sc, bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SCParts{parts, kk, sc, bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, (di, (x1, ez)), AND2(nb(bx), Bool.and(C8.is_arr(a), C8.kz(kk, Tar.sc_done(sc))), NBS(w, roots0, U, B40, B64, sc, bx, fds, x2, hok), AND2(C8.is_arr(a), C8.kz(kk, Tar.sc_done(sc)), hak, ez))))
    case Tar.SCTrail{+bx}:
      CRJ.EQK(Bool, Bool.not(Tar.bx_is_bad(bx)), Wo.create_ok(w, roots0), js, JFP(w, roots0, U, B40, B64, Tar.SCTrail{bx}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), x1 => x2 => MKF(w, roots0, U, B40, B64, Tar.SCTrail{bx}, a, ps, inp, out, th, tr, ms, log, fds, hps, hak, x1, AND2(nb(bx), C8.is_arr(a), Equal.trans(Bool, Bool.not(Tar.bx_is_bad(bx)), Wo.create_ok(w, roots0), True{}, x2, hok), hak)))
    case Tar.SEnd{}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SEnd{}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)
    case Tar.SDie{}:
      Empty.absurd(JFP(w, roots0, U, B40, B64, Tar.SDie{}, a, Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}), js)

# JFACT: J handed back with jf. The oracle is the model's (J's is_oqm);
# create_ok rules out the error paths.
def JFACT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, st: Tar.St, -a: Tar.Ans, mw: Tar.Mw, +hok: {Wo.create_ok(w, roots0) == True{} : Bool}, j: C8.J(w, roots0, U, B40, B64, st, a, mw)) -> JFP(w, roots0, U, B40, B64, st, a, mw):
  match mw:
    case Tar.Mw{os, +ps, inp, out, +th, tr, ms, log}:
      match os:
        case Tar.OqM{}:
          match j:
            case (+fds, j1):
              match j1:
                case (+hps, j2):
                  match j2:
                    case (+hos, js):
                      JSX(st, w, roots0, U, B40, B64, a, ps, inp, out, th, tr, ms, log, fds, hps, hos, hok, js)
        case Tar.OqL{xs}:
          match j:
            case (+fds, j1):
              match j1:
                case (+hps, j2):
                  match j2:
                    case (+hos, js):
                      Arr.C1.Bool.clash.ft(JFP(w, roots0, U, B40, B64, st, a, Tar.Mw{Tar.OqL{xs}, ps, inp, out, th, tr, ms, log}), hos)
        case Tar.OqY{n}:
          match j:
            case (+fds, j1):
              match j1:
                case (+hps, j2):
                  match j2:
                    case (+hos, js):
                      Arr.C1.Bool.clash.ft(JFP(w, roots0, U, B40, B64, st, a, Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}), hos)
