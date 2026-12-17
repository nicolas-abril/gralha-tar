# walk kit, the model's instance (OqM) of the file loop: xf10's DL (the
# member's data read from the archive file and written to the regular file
# open on fd, hf/hn) is wk5's DL at the sink SkM{fd, w, fds, i, md, t0, x0,
# u0, g0, data, hf, hn}, repacked (wkm's twin for the file).
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl34.bend as RL34
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf10.bend as XF10
import ./rl36.bend as RL36
import ./wk0.bend as WK0
import ./wk5.bend as WK5
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def DL.a(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: U32, +x: Tar.Xs, +v: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +data: List<&2, U32>, +inp: List<&2, U32>, +sz: U64.U64, +B: List<&2, U32>, +iF: Nat, +out: List<&2, U32>, +th: U32, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +D: List<&2, U32>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +R: List<&2, U32>, +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}, r: WK5.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkM{fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}, inp, sz, B, iF, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, log)) -> XF10.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, sz, B, iF, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, log):
  match r:
    case (+C, q1):
      match q1:
        case (+f2, q2):
          match q2:
            case (+o2, q3):
              match q3:
                case (+tr2, q4):
                  match q4:
                    case (+ms2, q5):
                      match q5:
                        case (+log2, q6):
                          match q6:
                            case (+T2, q7):
                              match q7:
                                case (+t2, q8):
                                  match q8:
                                    case (+n2, q9):
                                      match q9:
                                        case (+base2, q10):
                                          match q10:
                                            case (+e, q11):
                                              match q11:
                                                case (j, q12):
                                                  match q12:
                                                    case (+aq2, q13):
                                                      match q13:
                                                        case (+ae2, q14):
                                                          match q14:
                                                            case (+na2, +fu):
                                                              XF10.MKDLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, sz, B, iF, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, log, C, f2, o2, tr2, ms2, log2, T2, t2, n2, base2, e, j, aq2, ae2, na2, fu)

def DL(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: U32, +x: Tar.Xs, +v: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +data: List<&2, U32>, +inp: List<&2, U32>, +sz: U64.U64, +B: List<&2, U32>, +iF: Nat, +out: List<&2, U32>, +th: U32, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +D: List<&2, U32>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +R: List<&2, U32>, +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>}, +hI: {inp == B : List<&2, U32>}, hW: XF7.WJF(T, t, n, base, sz, B, List.append(&2, U32, R, rest)), +aq: Nat, +ae: {U64.to_nat(base) == RL41.dd(aq) : Nat}, +na: {Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, Tar.wcap())) == True{} : Bool}, +hR: {List.length(&2, U32, R) == U64.to_nat(left) : Nat}, +hDF: {List.append(&2, U32, D, R) == DF : List<&2, U32>}, +hk: {Nat.is_lt(Nat.add(XF10.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k) == True{} : Bool}, +hL: {Nat.is_lt(2n+XF10.k5(k), RL29.lw(f, o)) == True{} : Bool}) -> XF10.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, sz, B, iF, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, log):
  DL.a(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, sz, B, iF, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, log, R, hf, hn,
    WK5.DL(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkM{fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}, inp, sz, B, iF, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, log, R, {==}, hS, h8, hI, hW, aq, ae, na, hR, hDF, hk, hL))
