# bridge-clitgt, part 3: ct2's Bool facts as bridge-cli 7's interface
# types (cl19: tnm, tst, TQ). TNM: tn as tnm; TQS: a good name's lstat
# QStatAt{d, name, 0} as TQ; ROOTQ: sc_root's request as TQ (ct2's
# ROOTF pieces: rs's roots_ok, F fresh in c, J's CW, rt_ok).
# (Hand-written.)
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../core.bend as Tar
import ./fsm1.bend as F1
import ./cr4.bend as C4
import ./cr7.bend as C7
import ./cl16.bend as CL16
import ./cl19.bend as CL19
import ./ct2.bend as T2

def TNM(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {T2.tn(d, name, w, fds, F) == True{} : Bool}) -> CL19.tnm(d, name, w, fds, F):
  (T2.TNC(d, name, w, fds, F, h), (T2.TNX(d, name, w, fds, F, h), T2.TNR(d, name, w, fds, F, h)))

def TQS(+d: U32, +name: String, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +h: {T2.tn(d, name, w, fds, F) == True{} : Bool}) -> CL19.TQ(Tar.QStatAt{d, name, 0}, w, fds, F):
  %Equal.sym(Bool, String.is_empty(name), False{}, F1.cn_ne(name, T2.TNC(d, name, w, fds, F, h))) : CL19.tst(Bool.and(_, Bool.not(U32.is_eq(d, 4294967295))), d, name, 0, w, fds, F)
  ({==}, TNM(d, name, w, fds, F, h))

def ROOTQ(+w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +roots0: List<&2, String>, +B40: Nat, +b: String, +rt: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va,
    +hrt: {M.rt_ok(w, roots0) == True{} : Bool}, cw: C7.CW(w, roots0, B40, b <> rt, mfs, va),
    +hro: {M.roots_ok(b <> rt, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool},
    +hF: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool})
    -> CL19.TQ(Tar.QStatAt{4294967295, b, 0}, w, fds, F):
  +ks = M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))
  +A = Bool.and(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)))
  +B = Bool.and(M.sfresh(rt, b), M.roots_ok(rt, ks))
  +ha = F1.andl(A, B, hro)
  +hc = F1.andl(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), ha)
  +hs = F1.andr(M.cname_ok(b), Maybe.is_some(&2, Nat, M.kfind(ks, b)), ha)
  TQS(4294967295, b, w, fds, F, T2.TNI(4294967295, b, w, fds, F, hc, T2.DNOK(Fs.nodes(w), Fs.cwd(w), Fs.cwd(w), F, b, hF, hs), T2.HNR(w, Fs.cwd(w), b, hc, T2.NOCR(w, roots0, B40, b, rt, mfs, va, hrt, cw, hc))))
