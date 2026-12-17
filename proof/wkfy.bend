# walk kit, tar t's instance (OqY{ky}) of the file loop: lf8's DL (the
# member's data read from the archive file appended to the entry log's
# head xe_data(Ee, D)) is wk5's DL at the sink SkY{ky, ps, tr, ms, Ee, Lg},
# repacked (wky's twin for the file; wk5's iF is not used: 0n). lf8 states
# its measure and fuel with ls8's k5/nb copies: K8F, NBF.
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
import ./ls6.bend as L6
import ./ls8.bend as L8
import ./lf8.bend as LF8
import ./wk0.bend as WK0
import ./wk5.bend as WK5
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def K8F(k: Nat) -> {L8.k5(k) == XF10.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Nat, Nat, z => 5n+z, L8.k5(q), XF10.k5(q), K8F(q))

def NBF(b: Bool) -> {XF10.nb(b) == L8.nb(b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def DL.a(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: U32, +x: Tar.Xs, +v: Bool, +ky: U32, +ps: M.Ps, +Ee: Fs.Xe, +Lg: List<&2, Fs.Xe>, +inp: List<&2, U32>, +sz: U64.U64, +B: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +D: List<&2, U32>, +R: List<&2, U32>, r: WK5.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkY{ky, ps, tr, ms, Ee, Lg}, inp, sz, B, 0n, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, Lg)) -> LF8.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, sz, B, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, D):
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
                                                              +fu2 = Equal.trans(Bool, Nat.is_lt(RL29.lw(f, o), Nat.add(L8.k5(k), RL29.lw(f2, o2))), Nat.is_lt(RL29.lw(f, o), Nat.add(XF10.k5(k), RL29.lw(f2, o2))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(RL29.lw(f, o), Nat.add(z, RL29.lw(f2, o2))), L8.k5(k), XF10.k5(k), K8F(k)), fu)
                                                              LF8.MKDLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, sz, B, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, D, C, f2, o2, T2, t2, n2, base2, e, j, aq2, ae2, na2, fu2)

def DL(+k: Nat, +fd: U32, +path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32, +pad: U32, +ip: U32, +x: Tar.Xs, +v: Bool, +ky: U32, +ps: M.Ps, +Ee: Fs.Xe, +Lg: List<&2, Fs.Xe>, +inp: List<&2, U32>, +sz: U64.U64, +B: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +rest: List<&2, U32>, +DF: List<&2, U32>, +f: Nat, +o: U64.U64, +left: U64.U64, +t: U32, +T: Arr.D.BT, +n: U32, +base: U64.U64, +D: List<&2, U32>, +R: List<&2, U32>, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>}, +hI: {inp == B : List<&2, U32>}, hW: XF7.WJF(T, t, n, base, sz, B, List.append(&2, U32, R, rest)), +aq: Nat, +ae: {U64.to_nat(base) == RL41.dd(aq) : Nat}, +na: {Bool.or(XF4.eof(sz, base, n), U32.is_eq(n, Tar.wcap())) == True{} : Bool}, +hR: {List.length(&2, U32, R) == U64.to_nat(left) : Nat}, +hDF: {List.append(&2, U32, D, R) == DF : List<&2, U32>}, +hk: {Nat.is_lt(Nat.add(L8.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k) == True{} : Bool}, +hL: {Nat.is_lt(2n+L8.k5(k), RL29.lw(f, o)) == True{} : Bool}) -> LF8.DLT(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, sz, B, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, D):
  +hk2 = Equal.trans(Bool, Nat.is_lt(Nat.add(XF10.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k), Nat.is_lt(Nat.add(L8.nb(U32.is_lt(t, n)), Nat.double(U64.to_nat(left))), k), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, Nat.double(U64.to_nat(left))), k), XF10.nb(U32.is_lt(t, n)), L8.nb(U32.is_lt(t, n)), NBF(U32.is_lt(t, n))), hk)
  +hL2 = Equal.trans(Bool, Nat.is_lt(2n+XF10.k5(k), RL29.lw(f, o)), Nat.is_lt(2n+L8.k5(k), RL29.lw(f, o)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(2n+z, RL29.lw(f, o)), XF10.k5(k), L8.k5(k), Equal.sym(Nat, L8.k5(k), XF10.k5(k), K8F(k))), hL)
  DL.a(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, ky, ps, Ee, Lg, inp, sz, B, out, th, tr, ms, rest, DF, f, o, left, t, T, n, base, D, R,
    WK5.DL(k, fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, pad, ip, x, v, WK0.SkY{ky, ps, tr, ms, Ee, Lg}, inp, sz, B, 0n, out, th, rest, DF, f, o, left, t, T, n, base, D, tr, ms, Lg, R, {==}, hS, h8, hI, hW, aq, ae, na, hR, hDF, hk2, hL2))
