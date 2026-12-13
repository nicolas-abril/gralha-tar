# bridge-xfile, layer 33: FK', the fs layer as the archive FILE's member
# steps need it (types only + small lemmas; no machine steps here). The
# shape is bridge-real 29's RL120 FSRW/FSPW/FKW (rl72 FSR + iF, a premise
# hw on the input descriptors, fw on ps2 paired with the last field),
# generic in the verbose flag v (over rl76 FSRV: the file walk runs at any
# v; at v = False FSRV's body is rl72 FSR's, vn(False, Fk) = Fk) and with
# one more premise hu: iF < nlen(nodes of ps's world) (a regular member
# opens FdOpen{nlen(nodes), True, 0}: fw is false for that iF).
#   FSRW(h, a, src, f, o, x, v, off, n, g, kv, ps, inp, .., log, X, E, Fk, G, iF)
#   FSPW(h, x, ps, X, v, Fk, G, iF)   (hf: vn(v, Fk) <= lw(f, o))
#   FKW(h, X, U, v, Fk, G, iF)        (x, ps, rx, hx, fb, hw, hu)
#   FSRWV: forget fw (FSRW -> FSRV).  NBL: iF holding bytes is below nlen.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as SM
import ./rl4.bend as RL4
import ./rl13.bend as RL13
import ./rl28.bend as RL28
import ./rl29.bend as RL29
import ./rl31.bend as RL31
import ./rl51.bend as RL51
import ./rl53.bend as RL53
import ./rl75.bend as RL75
import ./rl76.bend as RL76
import ./ce1.bend as CE1
import ./xf8.bend as XF8
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64

# rl76 FSRV with fw on ps2 (paired with the last field, as RL120.FSRW)
def FSRW(+h: Hd.Mh, -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +X: M.Xs, +E: Fs.Xe, +Fk: Nat, +G: Nat, +iF: Nat) -> Type:
  Sigma<&1, &1, Nat, N => Sigma<&1, &1, Tar.Xs, x2 => Sigma<&1, &1, M.Ps, ps2 =>
  Sigma<&1, &1, List<&2, Ft.Ev>, tr2 => Sigma<&1, &1, List<&2, Fs.Mut>, ms2 => Sigma<&1, &1, List<&2, Fs.Xe>, log2 =>
  Sigma<&1, &1, {Tar.m_steps(Nat.add(1n, N), Tar.m_turn(RL51.XQE(h, a, src, f, o, x, v, off, n, g, kv), Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}))
    == Tar.m_turn(Tar.x_out(Tar.FxSkip{x2}, Tar.CxWalk{a, src, RL28.ksf(N, f, o), RL28.kso(N, f, o), v, off, UT.mh_size(h), n}), Tar.Mw{Tar.OqM{}, ps2, inp, out, th, tr2, ms2, log2}) : Tar.Mt}, e =>
  Sigma<&1, &1, RL4.RX(x2, ps2, M.x_ent(E, X)), rx =>
  Sigma<&1, &1, {RL53.xq(x2) == True{} : Bool}, hx =>
  Sigma<&1, &1, {Nat.is_lt(Nat.add(M.flen(M.ps_fds(ps2)), RL53.dresX(M.x_ent(E, X))), 1n+Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(E), RL53.dresX(X)))) == True{} : Bool}, fb =>
  Sigma<&1, &1, {Nat.is_lt(RL31.fc(Tar.xs_take_defer(x2), RL13.slen(Tar.xs_stk(x2))), 1n+Nat.add(RL31.fc(Tar.xs_take_defer(x), RL13.slen(Tar.xs_stk(x))), G)) == True{} : Bool}, hc =>
  Sigma<&1, &1, {Nat.is_lt(N, 1n+RL75.vn(v, Fk)) == True{} : Bool}, hN =>
  Sigma<&1, &1, {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(N, RL29.lw(RL28.ksf(N, f, o), RL28.kso(N, f, o)))) == True{} : Bool}, lw =>
  {XF8.fdw_ok(M.ps_fds(ps2), iF) == True{} : Bool}>>>>>>>>>>>>>

# the fs layer at a state (rl77 FSP at v, with fw)
def FSPW(+h: Hd.Mh, +x: Tar.Xs, +ps: M.Ps, +X: M.Xs, +v: Bool, +Fk: Nat, +G: Nat, +iF: Nat) -> Type:
  @a: Array<U32> -> @src: Tar.Src -> @+f: Nat -> @+o: U64.U64 -> @+off: U32 -> @+n: U32 -> @+g: U32 -> @+kv: List<&2, Tar.Kv> ->
  @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 -> @+tr: List<&2, Ft.Ev> -> @+ms: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> ->
  @+hf: {Nat.is_lt(RL75.vn(v, Fk), 1n+RL29.lw(f, o)) == True{} : Bool} ->
  FSRW(h, a, src, f, o, x, v, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, CE1.rd(CE1.Mm{h, []}), Fk, G, iF)

# FSPW at every state related to X with no write descriptor on iF, a node in use: FK'
def FKW(+h: Hd.Mh, +X: M.Xs, +U: Nat, +v: Bool, +Fk: Nat, +G: Nat, +iF: Nat) -> Type:
  @+x: Tar.Xs -> @+ps: M.Ps -> @rx: RL4.RX(x, ps, X) -> @+hx: {RL53.xq(x) == True{} : Bool} ->
  @+fb: {Nat.is_lt(Nat.add(M.flen(M.ps_fds(ps)), Nat.add(SM.x_one(CE1.rd(CE1.Mm{h, []})), RL53.dresX(X))), U) == True{} : Bool} ->
  @+hw: {XF8.fdw_ok(M.ps_fds(ps), iF) == True{} : Bool} ->
  @+hu: {Nat.is_lt(iF, M.nlen(Fs.nodes(M.ps_w(ps)))) == True{} : Bool} ->
  FSPW(h, x, ps, X, v, Fk, G, iF)

# forget fw
def FSRWV(+h: Hd.Mh, -a: Array<U32>, -src: Tar.Src, +f: Nat, +o: U64.U64, +x: Tar.Xs, +v: Bool, +off: U32, +n: U32, +g: U32, +kv: List<&2, Tar.Kv>, +ps: M.Ps,
    +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +X: M.Xs, +E: Fs.Xe, +Fk: Nat, +G: Nat, +iF: Nat,
    s: FSRW(h, a, src, f, o, x, v, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, E, Fk, G, iF)) -> RL76.FSRV(h, a, src, f, o, x, v, off, n, g, kv, ps, inp, out, th, tr, ms, log, X, E, Fk, G):
  match s:
    case (+N, s1):
      match s1:
        case (+x2, s2):
          match s2:
            case (+ps2, s3):
              match s3:
                case (+tr2, s4):
                  match s4:
                    case (+ms2, s5):
                      match s5:
                        case (+log2, s6):
                          match s6:
                            case (+e, s7):
                              match s7:
                                case (rx, s8):
                                  match s8:
                                    case (+hx, s9):
                                      match s9:
                                        case (+fb, s10):
                                          match s10:
                                            case (+hc, s11):
                                              match s11:
                                                case (+hN, s12):
                                                  match s12:
                                                    case (+lw, +fw):
                                                      (N, (x2, (ps2, (tr2, (ms2, (log2, (e, (rx, (hx, (fb, (hc, (hN, lw))))))))))))

# iF holding bytes is a node in use
def NBL(ns: List<&2, Fs.Node>, iF: Nat, +B: List<&2, U32>, +h: {Tar.node_bytes(M.nget(ns, iF)) == Some{B} : Maybe<&2, List<&2, U32>>})
    -> {Nat.is_lt(iF, M.nlen(ns)) == True{} : Bool}:
  match ns, iF:
    case Nil{}, i:
      Arr.C1.Bool.clash.tf({Nat.is_lt(i, 0n) == True{} : Bool}, Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Maybe.is_none(&2, List<&2, U32>, z), None{}, Some{B}, h))
    case Con{x, t}, 0n:
      {==}
    case Con{x, t}, 1n+p:
      NBL(t, p, B, h)
