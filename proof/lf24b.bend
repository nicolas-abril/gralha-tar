# tar t of an archive FILE, part 24b: the members (HYPBF: wr HYP at the file by
# recursion over ls24d MSK at RsF{F, AB, ip}), the start's state LQ0F(P, o) (the first
# window of P, xf5 t1 at K = clamp(fsize P, wcap()), CFile{K, 0, fsize P,
# ip}, xs_new(False), OqY{0}) with wr INV there (INV0F: xf12 SJF0), and
# RUNPF: wr RUN from LQ0F(plain(ms, 512 + e2z), o) (o = u64_max(), kept a variable) to the stop (fuel: ls28
# LFUELF at the first fuel xinner(fsize P): LFUELG).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./fsm1.bend as F1
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./ls13.bend as L13
import ./wr.bend as WR
import ./ls24b.bend as L24B
import ./ls27.bend as L27
import ./ls28.bend as L28
import ./xf4.bend as XF4
import ./xf5.bend as XF5
import ./xf12.bend as XF12
import ./lf13.bend as LF13
import ./lf14.bend as LF14
import ./ls24d.bend as L24D
import ./lf9.bend as LF9
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64

def HYPBF(ms: List<&2, CE1.Mm>, +z: Nat, +B: Nat, +F: String, +AB: List<&2, U32>, +ip: U32, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mss: List<&2, Fs.Mut>,
    +hms: {CE21.msok(ms) == True{} : Bool}, +hb: {L24B.allB(ms, B) == True{} : Bool},
    +hS: {U64.to_nat(Tar.len64(AB, U64.U64{0, 0})) == List.length(&2, U32, AB) : Nat}, +h8: {RL40.m8(AB) == AB : List<&2, U32>})
    -> WR.HYP(WR.RsF{F, AB, ip}, ms, L24B.csl(ms, B), z, B, inp, out, th, tr, mss):
  match ms:
    case Nil{}:
      Unit{}
    case Con{m, +t}:
      match m:
        case CE1.Mm{h, +d}:
          match h:
            case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
              +mk = F1.andl(CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), CE21.msok(t), hms)
              +pb = F1.andl(L24B.pbB(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, B), L24B.allB(t, B), hb)
              (L24D.MSK(WR.RsF{F, AB, ip}, path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min, d, t, z, B, inp, out, th, tr, mss, mk,
                 F1.andl(Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B), Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(link))), 1n+B), pb),
                 F1.andr(Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(path))), 1n+B), Nat.is_lt(Tar.lnat(Tar.ini(Tar.comps(link))), 1n+B), pb),
                 AB, LF9.TRI(Tar.len64(AB, U64.U64{0, 0}), AB, AB, {==}, hS), h8, {==}, hS, Unit{}),
               HYPBF(t, z, B, F, AB, ip, inp, out, th, tr, mss, F1.andr(CE21.mokm(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}), CE21.msok(t), hms), F1.andr(L24B.pbB(CE1.Mm{Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}, d}, B), L24B.allB(t, B), hb), hS, h8))

# the start's state: P's first window
def LQ0F(+P: List<&2, U32>, +o: U64.U64) -> L13.Lq:
  L13.Lq{Tar.xinner(Tar.fsize(P)), o, XF5.t1(P, U32.to_nat(U64.clamp(Tar.fsize(P), Tar.wcap()))), 0, U64.clamp(Tar.fsize(P), Tar.wcap()), U64.zero(), XF4.eof(Tar.fsize(P), U64.zero(), U64.clamp(Tar.fsize(P), Tar.wcap())), Tar.xs_new(False{}), 0}

# xf12 SJF0 at the file's size spelled as INVF spells it (a rigid mismatch
# sends SJF to a full compare, where the stock checker overflows)
def SJ0G(+P: List<&2, U32>, +hS: {U64.to_nat(Tar.fsize(P)) == List.length(&2, U32, P) : Nat}, +h8: {RL40.m8(P) == P : List<&2, U32>},
    +sz: U64.U64, +esz: {Tar.fsize(P) == sz : U64.U64})
    -> XF12.SJF(XF5.t1(P, U32.to_nat(U64.clamp(Tar.fsize(P), Tar.wcap()))), 0, U64.clamp(Tar.fsize(P), Tar.wcap()), U64.zero(), sz, P, P):
  %esz : XF12.SJF(XF5.t1(P, U32.to_nat(U64.clamp(Tar.fsize(P), Tar.wcap()))), 0, U64.clamp(Tar.fsize(P), Tar.wcap()), U64.zero(), _, P, P)
  XF12.SJF0(P, hS, h8)

def INV0F(+P: List<&2, U32>, +o: U64.U64, +F: String, +ip: U32, +hS: {U64.to_nat(Tar.fsize(P)) == List.length(&2, U32, P) : Nat}, +h8: {RL40.m8(P) == P : List<&2, U32>}, +Bd: Nat)
    -> WR.INV(WR.RsF{F, P, ip}, LQ0F(P, o), P, P, Bd):
  (SJ0G(P, hS, h8, Tar.len64(P, U64.U64{0, 0}), {==}), ({==}, ({==}, ((0n, {==}), ({==}, (({==}, ({==}, {==})), {==}))))))

# ls27 LF at the first fuel xinner(a) (any a; xinner is never computed)
def LFG(+ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +a: U64.U64)
    -> {Nat.is_lt(L27.fs(L27.csl(ms, L27.bmx(ms)), 8n), RL29.lw(Tar.xinner(a), o)) == True{} : Bool}:
  +L = Pk.lenn(CE2.tarb(ms))
  +Y = U64.to_nat(o)
  +XI = Tar.xinner(o)
  +f1 = L27.FSB(ms, L27.bmx(ms), 8n, hms, L27.BMX(ms, U64.up(Nat.add(7n, 7n), 4n), L27.BD4(14n, 7n, 7n, {==}), hms))
  +hLP = Nt.le.rwb(L, Nat.add(L, Pk.lenn(BL.zeros(z))), Pk.lenn(CE2.plain(ms, z)), Equal.sym(Nat, Pk.lenn(CE2.plain(ms, z)), Nat.add(L, Pk.lenn(BL.zeros(z))), L27.LAPP(CE2.tarb(ms), BL.zeros(z))),
    Nt.le.addr(L, Pk.lenn(BL.zeros(z))))
  +hLY = Nt.le.trans(L, U64.to_nat(T), Y, Nt.le.trans(L, Pk.lenn(CE2.plain(ms, z)), U64.to_nat(T), hLP, hT), L27.TLE(T, o, ho))
  +hU = Nt.le.trans(U64.up(15n, L), U64.up(15n, Y), U64.up(20n, Y), L27.UPM(15n, L, Y, hLY), L27.LIFTN(U64.up(15n, Y), 5n, 15n, Y, Nt.le.refl(U64.up(15n, Y))))
  +hM = Nt.le.trans(U64.up(15n, L), U64.up(20n, Y), Nat.mul(Y, XI), hU,
    Nt.le.rw(U64.up(20n, Y), Nat.mul(Y, U64.up(20n, 1n)), Nat.mul(Y, XI), Equal.sym(Nat, Nat.mul(Y, U64.up(20n, 1n)), U64.up(20n, Y), L27.MULUP(Y, 20n)),
      Nt.MR(Y, U64.up(20n, 1n), XI, RL29.XGE(o, 20n, {==}))))
  +XA = Tar.xinner(a)
  +h8 = Nt.lt.le(U64.up(20n, 1n), 8n, XA, L27.E8(), RL29.XGE(a, 20n, {==}))
  +f4 = Nt.lt.add2(8n, XA, U64.up(15n, L), Nat.mul(Y, XI), h8, hM)
  Nt.le.lt(L27.fs(L27.csl(ms, L27.bmx(ms)), 8n), Nat.add(U64.up(15n, L), 8n), RL29.lw(XA, o), f1,
    Nt.lt.sub(Nat.add(U64.up(15n, L), 8n), Nat.add(8n, U64.up(15n, L)), RL29.lw(XA, o), Nt.add.comm(U64.up(15n, L), 8n), f4))

# ls28 LFUELF at the first fuel xinner(a)
def LFUELG(+ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +a: U64.U64)
    -> {Nat.is_lt(L13.fs(L24B.csl(ms, L24B.bmx(ms)), 8n), RL29.lw(Tar.xinner(a), o)) == True{} : Bool}:
  +A = L24B.csl(ms, L24B.bmx(ms))
  +e = Equal.trans(Nat, L13.fs(A, 8n), L27.fs(A, 8n), L27.fs(L27.csl(ms, L27.bmx(ms)), 8n), L28.FS(A, 8n),
    Equal.trans(Nat, L27.fs(A, 8n), L27.fs(L27.csl(ms, L24B.bmx(ms)), 8n), L27.fs(L27.csl(ms, L27.bmx(ms)), 8n),
      Equal.cong(List<&2, Nat>, Nat, y => L27.fs(y, 8n), A, L27.csl(ms, L24B.bmx(ms)), L28.CSL(ms, L24B.bmx(ms))),
      Equal.cong(Nat, Nat, b => L27.fs(L27.csl(ms, b), 8n), L24B.bmx(ms), L27.bmx(ms), L28.BMX(ms))))
  Nt.lt.rw(L13.fs(A, 8n), L27.fs(L27.csl(ms, L27.bmx(ms)), 8n), RL29.lw(Tar.xinner(a), o), e, LFG(ms, z, hms, T, hT, o, ho, a))

# the run from the start to the stop
def RUNPF(+xt: U32, +ms: List<&2, CE1.Mm>, +e2z: Nat, +hms: {CE21.msok(ms) == True{} : Bool}, +F: String, +ip: U32,
    +hS: {U64.to_nat(Tar.fsize(CE2.plain(ms, Nat.add(512n, e2z)))) == List.length(&2, U32, CE2.plain(ms, Nat.add(512n, e2z))) : Nat},
    +h8: {RL40.m8(CE2.plain(ms, Nat.add(512n, e2z))) == CE2.plain(ms, Nat.add(512n, e2z)) : List<&2, U32>},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, Nat.add(512n, e2z))), 1n+U64.to_nat(T)) == True{} : Bool}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> WR.RT(WR.RsF{F, CE2.plain(ms, Nat.add(512n, e2z)), ip}, ms, LQ0F(CE2.plain(ms, Nat.add(512n, e2z)), o), [], CE2.plain(ms, Nat.add(512n, e2z)), [], xt, [], []):
  +P = CE2.plain(ms, Nat.add(512n, e2z))
  +B = L24B.bmx(ms)
  WR.RUN(WR.RsF{F, P, ip}, ms, L24B.csl(ms, B), Nat.add(512n, e2z), 8n, B, P, [], xt, [], [], LQ0F(P, o), [],
    HYPBF(ms, Nat.add(512n, e2z), B, F, P, ip, P, [], xt, [], [], hms, L24B.ALLB(ms, B, Nt.le.refl(B)), hS, h8),
    LF14.ESP(e2z, F, P, ip, P, [], xt, [], [], hS, h8, B), INV0F(P, o, F, ip, hS, h8, B),
    LFUELG(ms, Nat.add(512n, e2z), hms, T, hT, o, ho, Tar.fsize(P)))
