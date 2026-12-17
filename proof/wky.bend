# walk kit, tar t's instance (OqY{ky}): ls8's loop DL (the stdin member's
# data appended to the entry log's head xe_data(Ee, D)) is wk3's DL at the
# sink SkY{ky, ps, tr, ms, Ee, Lg}: wk0's smw and send there are ls6's mwl,
# by computation; the trace, mutation log and entry log wk3 returns are
# the sink's (dropped). ls8 keeps its own k5/nb (copies): K58, NB.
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
import ./ls6.bend as L6
import ./ls8.bend as L8
import ./wk0.bend as WK0
import ./wk3.bend as WK3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def K58(k: Nat) -> {L8.k5(k) == RL46.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Nat, Nat, z => 5n+z, L8.k5(q), RL46.k5(q), K58(q))

def NB(b: Bool) -> {RL46.nb(b) == L8.nb(b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def DL.a(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: String, +x: Tar.Xs, +v: Bool, +ky: U32, +ps: M.Ps, +Ee: Fs.Xe, +Lg: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +qa: Nat, +eof: Bool, +D: List<&2, U32>, +R: List<&2, U32>, r: WK3.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkY{ky, ps, tr, ms, Ee, Lg}, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, Lg)) -> L8.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, qa, eof, D):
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
                                                                  +fu2 = Equal.trans(Bool, Nat.is_lt(RL29.lw(f, o), Nat.add(L8.k5(k), RL29.lw(f2, o2))), Nat.is_lt(RL29.lw(f, o), Nat.add(RL46.k5(k), RL29.lw(f2, o2))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(RL29.lw(f, o), Nat.add(z, RL29.lw(f2, o2))), L8.k5(k), RL46.k5(k), K58(k)), fu)
                                                                  L8.MKDLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, qa, eof, D, C, f2, o2, T2, t2, n2, base2, eof2, e, j, aq2, ae2, na2, fu2)

def DL(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: String, +x: Tar.Xs, +v: Bool, +ky: U32, +ps: M.Ps, +Ee: Fs.Xe, +Lg: List<&2, Fs.Xe>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +qa: Nat, +eof: Bool, +D: List<&2, U32>, +R: List<&2, U32>, +hI: {Nat.is_lt(List.length(&2, U32, inp), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(inp) == inp : List<&2, U32>}, hW: RL45.WJ(T, t, n, base, eof, inp, List.append(&2, U32, R, rest)), +hQ: {U64.to_nat(base) == RL41.dd(qa) : Nat}, +na: {Bool.or(eof, U32.is_eq(n, Tar.wcap())) == True{} : Bool}, +hR: {List.length(&2, U32, R) == U64.to_nat(left) : Nat}, +hDF: {List.append(&2, U32, D, R) == DF : List<&2, U32>}, +hk: {Nat.is_lt(Nat.add(L8.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k) == True{} : Bool}, +hL: {Nat.is_lt(2n+L8.k5(k), RL29.lw(f, o)) == True{} : Bool}) -> L8.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, qa, eof, D):
  +hk2 = Equal.trans(Bool, Nat.is_lt(Nat.add(RL46.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k), Nat.is_lt(Nat.add(L8.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Nat.double(U64.to_nat(left))), k), RL46.nb(U32.is_lt(t, n)), L8.nb(U32.is_lt(t, n)), NB(U32.is_lt(t, n))), hk)
  +hL2 = Equal.trans(Bool, Nat.is_lt(2n+RL46.k5(k), RL29.lw(f, o)), Nat.is_lt(2n+L8.k5(k), RL29.lw(f, o)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(2n+z, RL29.lw(f, o)), RL46.k5(k), L8.k5(k), Equal.sym(Nat, L8.k5(k), RL46.k5(k), K58(k))), hL)
  DL.a(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, qa, eof, D, R,
    WK3.DL(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkY{ky, ps, tr, ms, Ee, Lg}, inp, out, th, rest, DF, f, o, left, t, T, n, base, eof, D, tr, ms, Lg, R, {==}, hI, h8, hW, qa, hQ, na, hR, hDF, hk2, hL2))
