# walk kit, the model's instance (OqM): rl46's loop DL (the stdin member's
# data written to the regular file open on fd, hf/hn) is wk3's DL at the
# sink SkM{fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}: wk0's smw and
# send there are rl36's mwd and the Mw after rl6's fmc, by computation.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl34.bend as RL34
import ./rl37.bend as RL37
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl46.bend as RL46
import ./wk0.bend as WK0
import ./wk3.bend as WK3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def DL.a(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: String, +x: Tar.Xs, +v: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +data: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +D: List<&2, U32>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +R: List<&2, U32>, +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}, r: WK3.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkM{fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, log)) -> RL46.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, log):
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
                                            case (+eof2, q11):
                                              match q11:
                                                case (+e, q12):
                                                  match q12:
                                                    case (j, q13):
                                                      match q13:
                                                        case (+aq2, q14):
                                                          match q14:
                                                            case (+ae2, q15):
                                                              match q15:
                                                                case (+na2, +fu):
                                                                  RL46.MKDLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, log, C, f2, o2, tr2, ms2, log2, T2, t2, n2, base2, eof2, e, j, aq2, ae2, na2, fu)

def DL(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: String, +x: Tar.Xs, +v: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32, +data: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +eof: Bool, +D: List<&2, U32>, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +R: List<&2, U32>, +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, List.length(&2, U32, data)} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, data} : Fs.Node}, +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}, hW: RL45.WJ(T, t, n, base, eof, inp, List.append(&2, U32, R, rest)), +aq: Nat, +ae: {U64.to_nat(base) == RL41.dd(aq) : Nat}, +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool}, +hR: {List.length(&2, U32, R) == U64.to_nat(left) : Nat}, +hDF: {List.append(&2, U32, D, R) == DF : List<&2, U32>}, +hk: {Nat.is_lt(Nat.add(RL46.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k) == True{} : Bool}, +hL: {Nat.is_lt(2n+RL46.k5(k), RL29.lw(f, o)) == True{} : Bool}) -> RL46.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, log):
  DL.a(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, w, fds, i, md, t0, x0, u0, g0, data, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, log, R, hf, hn,
    WK3.DL(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkM{fd, w, fds, i, md, t0, x0, u0, g0, data, hf, hn}, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, log, R, {==}, hI, h8, hW, aq, ae, na, hR, hDF, hk, hL))
