# bridge-xfile, layer 30: a regular member's data over the archive FILE
# (tar x, OqM, any v): rl58 DATA's twin over CFile{n, base, fsize B, ip},
# landing in xf24's lookF with INVF there (xf29 SKIPF's shape).
#   FXM / FXC / FXP: xf8's frame FX survives the member's fmeta and close,
#     so FX holds at rl58 PSF (the file written, its metadata set, closed).
#   OFFE: an SJF window's stream sits at the file's end: (base + t) + |S|
#     == |B| (xf12 TALF's arithmetic).
#   AFTERF: xf10 DL's end (xf7 WJF at t2 for zeros(pad) ++ R, base2
#     aligned, na2) gives INVF at t2 + pad for R (xf12 SJF_PAD, rl58 ALNN).
#   DATAF(.., hf/hn: fd open at 0 on an empty regular file, d the data
#     (|d| == size), j: xf12 SJF at off + 512 for d ++ (zeros(pad) ++ R),
#     off a multiple of 4, n >= off + 512, fsize B == |B|, m8 B, inp == B,
#     FXA at Ps{w, fds}, RX(x2, PSF, X), xq(x2), fuel 2 + k5(2 + 2 size) <
#     lw(f, o)): rl36 FIRST (the first chunk), rl38 TK1/TK2, xf10 DL (k = 2
#     + 2 size) reach lookF at nxf(f3, o3, T2, t2 + pad, n2, base2, ..,
#     PSF, ..) with INVF for R at X; lw(f, o) < k5(2 + 2 size) + lw(f3, o3).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./sk1.bend as SK1
import ./rl4.bend as RL4
import ./rl6.bend as RL6
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl34.bend as RL34
import ./rl35.bend as RL35
import ./rl36.bend as RL36
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl53.bend as RL53
import ./rl56.bend as RL56
import ./rl58.bend as RL58
import ./xf1.bend as XF1
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf8.bend as XF8
import ./xf10.bend as XF10
import ./wkfm.bend as WKFM
import ./xf12.bend as XF12
import ./xf24.bend as XF24
import ./xf29.bend as XF29
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/proof/head.bend as UH
import ../../bend2-libs/ustar/proof/hx.bend as HX
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP

def NB2(b: Bool) -> {Nat.is_lt(XF10.nb(b), 2n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The frame after the member's data
# ---------------------------------

def FXM(ps: M.Ps, +fd: Nat, +ch: Bool, +U: U32, +G: U32, +mo: U32, +mt: U64.U64, +nx: U32, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B))
    -> XF8.FX(M.pr_ps(M.fmeta(ps, fd, ch, U, G, mo, mt, nx)), F, iF, B):
  match ps:
    case M.Ps{+w, +fds}:
      match fx:
        case (+hk, fx1):
          match fx1:
            case (+hb, +hw):
              XF8.FMF(M.fget(fds, fd), w, fds, ch, U, G, mo, mt, nx, F, iF, B, hk, hb, hw)

def FXC(ps: M.Ps, +fd: Nat, +F: String, +iF: Nat, +B: List<&2, U32>, fx: XF8.FX(ps, F, iF, B)) -> XF8.FX(M.pr_ps(M.close(ps, fd)), F, iF, B):
  match ps:
    case M.Ps{+w, +fds}:
      match fx:
        case (+hk, fx1):
          match fx1:
            case (+hb, +hw):
              (hk, (hb, XF8.FSET(fds, fd, M.FdNone{}, iF, hw, {==})))

def FXP(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +d: List<&2, U32>, +x2: Tar.Xs, +uid: U32, +gid: U32, +mode: U32, +mtime: U64.U64, +ns: U32,
    +F: String, +iF: Nat, +B: List<&2, U32>,
    +hk: {M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F) == Some{iF} : Maybe<&2, Nat>},
    +hb: {Tar.node_bytes(M.nget(Fs.nodes(w), iF)) == Some{B} : Maybe<&2, List<&2, U32>>},
    +hw: {XF8.fdw_ok(fds, iF) == True{} : Bool})
    -> XF8.FX(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), F, iF, B):
  FXC(M.pr_ps(M.fmeta(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), d)), U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x2))), uid, gid, mode, mtime, ns)), U32.to_nat(fd), F, iF, B,
    FXM(M.pr_ps(M.write(M.Ps{w, fds}, U32.to_nat(fd), d)), U32.to_nat(fd), Tar.u_nz(Ustar.b2u(Tar.xs_root(x2))), uid, gid, mode, mtime, ns, F, iF, B,
      XF8.WRITE_F(w, fds, U32.to_nat(fd), d, F, iF, B, hk, hb, hw)))

# The stream's place in the file
# ------------------------------

def OFFE(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +B: List<&2, U32>, +S: List<&2, U32>, +hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat},
    +hJ: {List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(B, base, n)), U32.to_nat(t)) == S : List<&2, U32>},
    +hfw: {SK1.LA(T, U32.to_nat(n), 0n) == List.take(&2, U32, List.drop(&2, U32, B, U64.to_nat(base)), U32.to_nat(n)) : List<&2, U32>},
    +hbs: {Nat.is_lt(U64.to_nat(sz), U64.to_nat(base)) == False{} : Bool},
    +htz: {Nat.is_lt(Nat.sub(U64.to_nat(sz), U64.to_nat(base)), U32.to_nat(t)) == False{} : Bool})
    -> {Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), List.length(&2, U32, S)) == List.length(&2, U32, B) : Nat}:
  +BT = Nat.add(U64.to_nat(base), U32.to_nat(t))
  +LB = List.length(&2, U32, B)
  +eS = Equal.trans(List<&2, U32>, S, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(B, base, n)), U32.to_nat(t)), List.drop(&2, U32, B, BT),
    Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, U32.to_nat(n), 0n), RL43.bin(B, base, n)), U32.to_nat(t)), S, hJ), XF12.SJE(T, n, base, B, U32.to_nat(t), hfw))
  +eL = Equal.trans(Nat, List.length(&2, U32, S), List.length(&2, U32, List.drop(&2, U32, B, BT)), Nat.sub(LB, BT),
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), S, List.drop(&2, U32, B, BT), eS), XF1.LDR(B, BT))
  +h1 = Nt.add.le.r(U64.to_nat(base), U32.to_nat(t), Nat.sub(U64.to_nat(sz), U64.to_nat(base)), Nt.nlt.le(U32.to_nat(t), Nat.sub(U64.to_nat(sz), U64.to_nat(base)), htz))
  +h2 = Nt.le.rwb(BT, Nat.add(U64.to_nat(base), Nat.sub(U64.to_nat(sz), U64.to_nat(base))), U64.to_nat(sz), RL36.ADDSUB(U64.to_nat(base), U64.to_nat(sz), hbs), h1)
  +h3 = Nt.le.rwb(BT, U64.to_nat(sz), LB, hS, h2)
  Equal.trans(Nat, Nat.add(BT, List.length(&2, U32, S)), Nat.add(BT, Nat.sub(LB, BT)), LB,
    Equal.cong(Nat, Nat, z => Nat.add(BT, z), List.length(&2, U32, S), Nat.sub(LB, BT), eL), RL36.ADDSUB(BT, LB, Nt.le.flip(BT, LB, h3)))

# The look after DL
# -----------------

# xf10 DL's window at t2 (REST = zeros(pad) ++ R) gives INVF at t2 + pad;
# e1: the stream at off + 512 sits at dd q2 + dd qs of B
def AFTERF(+size: U64.U64, +T2: Arr.D.BT, +t2: U32, +n2: U32, +base2: U64.U64, +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat, +inp: List<&2, U32>, +R: List<&2, U32>,
    +x2: Tar.Xs, +ps: M.Ps, +X: M.Xs, +f3: Nat, +o3: U64.U64, +tr2: List<&2, Ft.Ev>, +ms2: List<&2, Fs.Mut>, +log2: List<&2, Fs.Xe>,
    j: XF7.WJF(T2, t2, n2, base2, Tar.fsize(B), B, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R)),
    +aq2: Nat, +ae2: {U64.to_nat(base2) == RL41.dd(aq2) : Nat}, +na2: {Bool.or(XF4.eof(Tar.fsize(B), base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool},
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +q2: Nat, +qs: Nat,
    +e1: {Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(U64.to_nat(size), List.length(&2, U32, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R)))) == List.length(&2, U32, B) : Nat},
    rx: RL4.RX(x2, ps, X), +hx: {RL53.xq(x2) == True{} : Bool}, +hI: {inp == B : List<&2, U32>}, fx: XF24.FXA(ps, iF, B))
    -> XF24.INVF(XF29.nxf(f3, o3, T2, (t2 + Ustar.padding(size) : U32), n2, base2, B, x2, ps, tr2, ms2, log2), v, ip, B, iF, inp, R, X):
  match j:
    case (+hp, j1):
      match j1:
        case (+hJ, j2):
          match j2:
            case (+htn, j3):
              match j3:
                case (+hN, j4):
                  match j4:
                    case (+hfw, j5):
                      match j5:
                        case (+hl, +hbs):
                          +sz = Tar.fsize(B)
                          +PAD = Ustar.padding(size)
                          +PN = U32.to_nat(PAD)
                          +SN = U64.to_nat(size)
                          +REST = BL.app(BL.zeros(PN), R)
                          +Rn = List.length(&2, U32, REST)
                          +I = List.length(&2, U32, B)
                          +t2N = U32.to_nat(t2)
                          +n2N = U32.to_nat(n2)
                          +BIN = RL43.bin(B, base2, n2)
                          +hJ2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T2, n2N, 0n), BIN), t2N), List.append(&2, U32, RL37.rw(T2, t2, n2), BIN), REST,
                            RL48.DSPLIT(T2, t2N, n2N, BIN, htn), hJ)
                          +htz = Lk.ge.trans(Nat.sub(U64.to_nat(sz), U64.to_nat(base2)), n2N, t2N, hl, htn)
                          jS = XF12.MKSJF(T2, t2, n2, base2, sz, B, REST, hp, hJ2, hN, hfw, hl, hbs, htz, na2, aq2, ae2)
                          +eP2 = OFFE(T2, t2, n2, base2, sz, B, REST, hS, hJ2, hfw, hbs, htz)
                          +hPL = HX.PDL(U64.low(size))
                          +ea = RL56.EA(t2, n2, PAD, htn, hN, hPL)
                          j3 = XF12.SJF_PAD(T2, t2, n2, base2, sz, B, REST, PAD, ea, hS, XF29.LZL(PN, R), jS)
                          +eR = RL56.DPZ(PN, R)
                          j4 : XF12.SJF(T2, (t2 + PAD : U32), n2, base2, sz, B, R) =
                            %eR : XF12.SJF(T2, (t2 + PAD : U32), n2, base2, sz, B, _)
                            j3
                          +h1 = Nt.lt.add2(PN, 512n, t2N, n2N, hPL, Nt.nlt.le(t2N, n2N, htn))
                          +ec = Equal.trans(Nat, U32.to_nat((t2 + PAD : U32)), Nat.add(t2N, PN), Nat.add(PN, t2N), ea, Arr.C4.Nat.add_comm(t2N, PN))
                          +ht = Nt.lt.sub(U32.to_nat((t2 + PAD : U32)), Nat.add(PN, t2N), Nat.add(512n, n2N), ec, h1)
                          +e2 = RL58.R3(U64.to_nat(base2), RL41.dd(aq2), t2N, t2N, Rn, Rn, I, ae2, {==}, {==}, eP2)
                          +QP = Pk.q4(Nat.add(SN, PN))
                          +ep = Equal.sym(Nat, RL41.dd(QP), Nat.add(SN, PN), UH.PADW(size))
                          +al = RL58.ALNN(q2, qs, aq2, QP, t2N, SN, Rn, PN, I, e1, e2, ep)
                          +QQ = Nat.sub(Nat.add(Nat.add(q2, qs), QP), aq2)
                          +eqt = Equal.trans(Nat, U32.to_nat((t2 + PAD : U32)), Nat.add(t2N, PN), RL41.dd(QQ), ea, al)
                          (j4, ({==}, (ht, ((QQ, eqt), (rx, (hx, (hI, fx)))))))

# The member's data
# -----------------

def S0F(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +x2: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +v: Bool, +ip: U32, +B: List<&2, U32>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +off: U32, +n: U32, +base: U64.U64, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mt:
  Tar.m_turn(Tar.x_out(Tar.FxData{x2, fd, RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min)}, Tar.CxWalk{Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}, f, o, v, off, size, n}), Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, ms, log})

def DRTF(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +x2: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +off: U32, +n: U32, +base: U64.U64, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +d: List<&2, U32>, +R: List<&2, U32>, +X: M.Xs) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f3 => Sigma<&1, &1, U64.U64, o3 =>
  Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, t2 => Sigma<&1, &1, U32, n2 => Sigma<&1, &1, U64.U64, base2 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(C, S0F(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, v, ip, B, inp, out, th, f, o, T, off, n, base, tr, ms, log))
    == XF24.lookF(XF29.nxf(f3, o3, T2, (t2 + Ustar.padding(size) : U32), n2, base2, B, x2, RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), tr2, ms2, log2), v, ip, B, iF, inp, out, th) : Tar.Mt}, e =>
  Sigma<&1, &1, XF24.INVF(XF29.nxf(f3, o3, T2, (t2 + Ustar.padding(size) : U32), n2, base2, B, x2, RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), tr2, ms2, log2), v, ip, B, iF, inp, R, X), i =>
  {Nat.is_lt(RL29.lw(f, o), Nat.add(XF10.k5(RL58.kd(size)), RL29.lw(f3, o3))) == True{} : Bool}>>>>>>>>>>>>

def DATAF.d(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +x2: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32,
    +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +off: U32, +n: U32, +base: U64.U64, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +d: List<&2, U32>, +R: List<&2, U32>, +X: M.Xs, rx: RL4.RX(x2, RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), X), +hx: {RL53.xq(x2) == True{} : Bool},
    +hI: {inp == B : List<&2, U32>}, fx: XF24.FXA(RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), iF, B),
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat},
    +q2: Nat, +qs: Nat,
    +e1: {Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(U64.to_nat(size), List.length(&2, U32, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R)))) == List.length(&2, U32, B) : Nat},
    +eF: {Tar.m_steps(1n, S0F(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, v, ip, B, inp, out, th, f, o, T, off, n, base, tr, ms, log))
      == Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), U64.sub_u32(size, RL58.mmk(size, off, n)), ((off + 512 : U32) + RL58.mmk(size, off, n) : U32), Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, x2, v),
           RL36.mwd(w, fds, U32.to_nat(fd), RL58.wbk(T, size, off, n), inp, out, th, RL58.trk(T, size, off, n, fd, tr), ms, RL58.logk(T, size, off, n, fd, log))) : Tar.Mt},
    dl: XF10.DLT(RL58.kd(size), fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, Ustar.padding(size), ip, x2, v, w, fds, i, md, t0, x0, u0, g0, [], inp, Tar.fsize(B), B, iF, out, th,
      BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R), d, f, o, U64.sub_u32(size, RL58.mmk(size, off, n)), ((off + 512 : U32) + RL58.mmk(size, off, n) : U32), T, n, base, RL58.wbk(T, size, off, n), RL58.trk(T, size, off, n, fd, tr), ms, RL58.logk(T, size, off, n, fd, log)))
    -> DRTF(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, v, ip, B, iF, inp, out, th, f, o, T, off, n, base, tr, ms, log, d, R, X):
  match dl:
    case (+C, l1):
      match l1:
        case (+f3, l2):
          match l2:
            case (+o3, l3):
              match l3:
                case (+tr2, l4):
                  match l4:
                    case (+ms2, l5):
                      match l5:
                        case (+log2, l6):
                          match l6:
                            case (+T2, l7):
                              match l7:
                                case (+t2, l8):
                                  match l8:
                                    case (+n2, l9):
                                      match l9:
                                        case (+base2, l10):
                                          match l10:
                                            case (+e, l11):
                                              match l11:
                                                case (j, l12):
                                                  match l12:
                                                    case (+aq2, l13):
                                                      match l13:
                                                        case (+ae2, l14):
                                                          match l14:
                                                            case (+na2, +fu):
                                                              (Nat.add(1n, C), (f3, (o3, (T2, (t2, (n2, (base2, (tr2, (ms2, (log2, (RL58.COMP(C, S0F(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, v, ip, B, inp, out, th, f, o, T, off, n, base, tr, ms, log), Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WData{fd, RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), U64.sub_u32(size, RL58.mmk(size, off, n)), ((off + 512 : U32) + RL58.mmk(size, off, n) : U32), Ustar.padding(size)}, Arr.AR.toArr(T), Tar.CFile{n, base, Tar.fsize(B), ip}}, x2, v), RL36.mwd(w, fds, U32.to_nat(fd), RL58.wbk(T, size, off, n), inp, out, th, RL58.trk(T, size, off, n, fd, tr), ms, RL58.logk(T, size, off, n, fd, log))), XF24.lookF(XF29.nxf(f3, o3, T2, (t2 + Ustar.padding(size) : U32), n2, base2, B, x2, RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), tr2, ms2, log2), v, ip, B, iF, inp, out, th), eF, e),
                                                                (AFTERF(size, T2, t2, n2, base2, v, ip, B, iF, inp, R, x2, RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), X, f3, o3, tr2, ms2, log2, j, aq2, ae2, na2, hS, q2, qs, e1, rx, hx, hI, fx),
                                                                 fu))))))))))))

def DATAF(+path: String, +kind: U32, +mode: U32, +uid: U32, +gid: U32, +size: U64.U64, +mtime: U64.U64, +ns: U32, +uname: String, +gname: String, +link: String, +maj: U32, +min: U32,
    +fd: U32, +x2: Tar.Xs, +w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +md: U32, +t0: U64.U64, +x0: U32, +u0: U32, +g0: U32,
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, True{}, 0n} : M.Fd},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{Fs.Meta{md, t0, x0, u0, g0}, []} : Fs.Node},
    +v: Bool, +ip: U32, +B: List<&2, U32>, +iF: Nat, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32,
    +hS: {U64.to_nat(Tar.fsize(B)) == List.length(&2, U32, B) : Nat}, +h8: {RL40.m8(B) == B : List<&2, U32>},
    +hI: {inp == B : List<&2, U32>}, fx: XF24.FXA(M.Ps{w, fds}, iF, B),
    +f: Nat, +o: U64.U64, +T: Arr.D.BT, +off: U32, +n: U32, +base: U64.U64, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +d: List<&2, U32>, +R: List<&2, U32>, +X: M.Xs,
    +hd: {List.length(&2, U32, d) == U64.to_nat(size) : Nat},
    j: XF12.SJF(T, (off + 512 : U32), n, base, Tar.fsize(B), B, BL.app(d, BL.app(BL.zeros(U32.to_nat(Ustar.padding(size))), R))),
    +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},
    +ho: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool},
    rx: RL4.RX(x2, RL58.PSF(w, fds, fd, d, x2, uid, gid, mode, mtime, ns), X), +hx: {RL53.xq(x2) == True{} : Bool},
    +hL: {Nat.is_lt(2n+XF10.k5(RL58.kd(size)), RL29.lw(f, o)) == True{} : Bool})
    -> DRTF(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, v, ip, B, iF, inp, out, th, f, o, T, off, n, base, tr, ms, log, d, R, X):
  match fx:
    case (+F, fx0):
      match fx0:
        case (+hkF, fx1):
          match fx1:
            case (+hbF, +hwF):
              match j:
                case (+hp, j1):
                  match j1:
                    case (+hJs, j2):
                      match j2:
                        case (+hN, j3):
                          match j3:
                            case (+hfw, j4):
                              match j4:
                                case (+hl, j5):
                                  match j5:
                                    case (+hbs, j6):
                                      match j6:
                                        case (+htz, j7):
                                          match j7:
                                            case (+hna, j8):
                                              match j8:
                                                case (+qb, +eqb):
                                                  +sz = Tar.fsize(B)
                                                  +s0 = (off + 512 : U32)
                                                  +s0N = U32.to_nat(s0)
                                                  +nN = U32.to_nat(n)
                                                  +SN = U64.to_nat(size)
                                                  +PN = U32.to_nat(Ustar.padding(size))
                                                  +REST = BL.app(BL.zeros(PN), R)
                                                  +Rn = List.length(&2, U32, REST)
                                                  +RM = Tar.room_at(s0, n)
                                                  +RN = U32.to_nat(RM)
                                                  +mm = RL58.mmk(size, off, n)
                                                  +mmN = U32.to_nat(mm)
                                                  +BIN = RL43.bin(B, base, n)
                                                  +DR = List.drop(&2, U32, d, mmN)
                                                  +L1 = U64.sub_u32(size, mm)
                                                  +t1 = (s0 + mm : U32)
                                                  +eo = RL56.OFFA(off, n, 512, ho, hN)
                                                  +htn0 = RL42.RWR(nN, Nat.add(U32.to_nat(off), 512n), s0N, False{}, Equal.sym(Nat, s0N, Nat.add(U32.to_nat(off), 512n), eo), ho)
                                                  +hJ0 = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T, s0, n), BIN), List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, nN, 0n), BIN), s0N), BL.app(d, REST),
                                                    Equal.sym(List<&2, U32>, List.drop(&2, U32, List.append(&2, U32, SK1.LA(T, nN, 0n), BIN), s0N), List.append(&2, U32, RL37.rw(T, s0, n), BIN), RL48.DSPLIT(T, s0N, nN, BIN, htn0)), hJs)
                                                  +hJ1 = Equal.trans(List<&2, U32>, List.append(&2, U32, RL37.rw(T, s0, n), BIN), BL.app(d, REST), List.append(&2, U32, d, REST), hJ0, RL58.APL(d, REST))
                                                  +hm = Nt.le.rw(mmN, Nat.min(SN, RN), RN, RL35.CLAMP(size, RM), RL36.MINLE(SN, RN))
                                                  +hKr = RL58.RMLE(U32.is_lt(s0, n), s0, n, mmN, {==}, hm)
                                                  +hk1 = Nt.le.flip(mmN, Nat.sub(nN, s0N), hKr)
                                                  +hb = Nt.le.lt(Nat.add(s0N, mmN), Nat.add(s0N, RN), Arr.C4.Nat.up(32n, 1n), Nt.add.le.r(s0N, mmN, RN, hm), RL36.RB(s0, n))
                                                  +hmS = Nt.le.rw(mmN, Nat.min(SN, RN), SN, RL35.CLAMP(size, RM), RL58.MINA(SN, RN))
                                                  +hRd = Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, d), mmN), Nat.is_lt(SN, mmN), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, mmN), List.length(&2, U32, d), SN, hd), Nt.le.flip(mmN, SN, hmS))
                                                  +s1 = RL38.TK1(T, s0, n, mm, BIN, d, REST, hJ1, hk1, hb, hRd)
                                                  +s2 = RL38.TK2(T, s0, n, mm, BIN, d, REST, hJ1, hk1, hb, hRd)
                                                  +h6 = Nt.le.rwb(Nat.add(s0N, mmN), Nat.add(s0N, Nat.sub(nN, s0N)), nN, RL36.ADDSUB(s0N, nN, htn0), Nt.add.le.r(s0N, mmN, Nat.sub(nN, s0N), hKr))
                                                  +htn1 = Equal.trans(Bool, Nat.is_lt(nN, U32.to_nat(t1)), Nat.is_lt(nN, Nat.add(s0N, mmN)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(nN, z), U32.to_nat(t1), Nat.add(s0N, mmN), Arr.BP.U.add(s0, mm, hb)), Nt.le.flip(Nat.add(s0N, mmN), nN, h6))
                                                  +eL = UP.SUBU32LE(size, mm, Nt.le.flip(mmN, SN, hmS))
                                                  +hR = Equal.trans(Nat, List.length(&2, U32, DR), Nat.sub(List.length(&2, U32, d), mmN), U64.to_nat(L1), RL45.DROPLEN(d, mmN),
                                                    Equal.trans(Nat, Nat.sub(List.length(&2, U32, d), mmN), Nat.sub(SN, mmN), U64.to_nat(L1), Equal.cong(Nat, Nat, z => Nat.sub(z, mmN), List.length(&2, U32, d), SN, hd), Equal.sym(Nat, U64.to_nat(L1), Nat.sub(SN, mmN), eL)))
                                                  +hL1 = Nt.le.rw(U64.to_nat(L1), Nat.sub(SN, mmN), SN, eL, RL43.SUBLE(SN, mmN))
                                                  +hk = Nt.lt.add2(XF10.nb(U32.is_lt(t1, n)), 2n, Nat.double(U64.to_nat(L1)), Nat.double(SN), NB2(U32.is_lt(t1, n)), Nt.DM(U64.to_nat(L1), SN, hL1))
                                                  +es0 = Equal.trans(Nat, s0N, Nat.add(U32.to_nat(off), 512n), RL41.dd(Nat.add(qo, 128n)), eo,
                                                    Equal.trans(Nat, Nat.add(U32.to_nat(off), 512n), Nat.add(RL41.dd(qo), 512n), RL41.dd(Nat.add(qo, 128n)),
                                                      Equal.cong(Nat, Nat, y => Nat.add(y, 512n), U32.to_nat(off), RL41.dd(qo), eqo),
                                                      Equal.sym(Nat, RL41.dd(Nat.add(qo, 128n)), Nat.add(RL41.dd(qo), 512n), Nt.DDA(qo, 128n))))
                                                  +elen = Equal.trans(Nat, List.length(&2, U32, BL.app(d, REST)), Nat.add(List.length(&2, U32, d), Rn), Nat.add(SN, Rn), RL58.LENB(d, REST), Equal.cong(Nat, Nat, z => Nat.add(z, Rn), List.length(&2, U32, d), SN, hd))
                                                  +e1 = RL58.R3(U64.to_nat(base), RL41.dd(qb), s0N, RL41.dd(Nat.add(qo, 128n)), List.length(&2, U32, BL.app(d, REST)), Nat.add(SN, Rn), List.length(&2, U32, B), eqb, es0, elen,
                                                    OFFE(T, s0, n, base, sz, B, BL.app(d, REST), hS, hJs, hfw, hbs, htz))
                                                  +eF = RL36.FIRST(T, fd, RL34.mh(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min), x2, Tar.CFile{n, base, sz, ip}, f, o, v, off, size, n, w, fds, i, 0n, inp, out, th, tr, ms, log, hf)
                                                  +hDF = Equal.sym(List<&2, U32>, d, List.append(&2, U32, RL58.wbk(T, size, off, n), DR), s1)
                                                  hW = XF7.MKWJF(T, t1, n, base, sz, B, List.append(&2, U32, DR, REST), hp, s2, htn1, hN, hfw, hl, hbs)
                                                  DATAF.d(path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, fd, x2, w, fds, i, md, t0, x0, u0, g0, v, ip, B, iF, inp, out, th,
                                                    f, o, T, off, n, base, tr, ms, log, d, R, X, rx, hx, hI, (F, FXP(w, fds, fd, d, x2, uid, gid, mode, mtime, ns, F, iF, B, hkF, hbF, hwF)),
                                                    hS, qb, Nat.add(qo, 128n), e1, eF,
                                                    WKFM.DL(RL58.kd(size), fd, path, kind, mode, uid, gid, size, mtime, ns, uname, gname, link, maj, min, Ustar.padding(size), ip, x2, v, w, fds, i, md, t0, x0, u0, g0, [], inp, sz, B, iF, out, th,
                                                      REST, d, f, o, L1, t1, T, n, base, RL58.wbk(T, size, off, n), RL58.trk(T, size, off, n, fd, tr), ms, RL58.logk(T, size, off, n, fd, log), DR,
                                                      hf, hn, hS, h8, hI, hW, qb, eqb, hna, hR, hDF, hk, hL))
