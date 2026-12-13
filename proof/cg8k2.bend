# tar_entries, create half, gzip (bridge-gzo 32), step 8k2: the TYPES of KEBX
# / KELBX, the keb emission chains (keb7 KEB.KEB, keb12 KELB.KELB) at tar cz's
# gzip run with cg8g0's LXFP outcome (cg8k0 GX) instead of KEB0.PO, and the
# pieces every twin uses:
#   KERBX / KELRBX   KEB0.KERB / KELRB with G8K0.GX (image frame -> LXFP);
#   KEBXT / KELBXT   KEB0.KEBT / KELBT + the gzip output gout, a COPY of the
#                    image's J at the scan point (jc, for C19.STEP: the image
#                    move's G, whose scan point at the emission's fill gives
#                    the fill's hej), the gzip run's flag hgz and the pre-state
#                    frame fsi (cg8b FSI: the sink's FW, the image Bx's BXR);
#   GXJ              the twins' Pi goal: image frame, image move's G -> LXFP;
#   POGX             a never-TL keb leaf (KEB0.PO + zsrc False) is GXJ;
#   GEJ              the image's G at a fill cr_emit(.., sc', ..) gives G0.EJS
#                    at sc' (the fill's request / batch out is answered by the
#                    model without a stop; the state after it carries cr8 SPT
#                    at sc'; cg8i9 SPJ).
# D is fixed to U32.to_nat(Tar.cfg_depth(C)) (cg8k0 POG, cg8k1 KFILLX).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ./cr8.bend as C8
import ./ce9.bend as CE9
import ./cg3.bend as CG3
import ./cg3f.bend as CG3F
import ./cg5.bend as CG5
import ./cg8b.bend as CG8B
import ./cg8g0.bend as G0
import ./cg8i5.bend as G8I5
import ./cg8i9.bend as G9
import ./cg8k0.bend as G8K0
import ./keb0.bend as KEB0

# The types (for bridge-gzo 33)
# -----------------------------

def KERBX(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  match k:
    case Tar.KUser{+pm}:
      match a:
        case Tar.AStr{+err, +s}:
          G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KUser{pm}, Tar.AStr{err, s}, sc, fuel, ob, bx), Tar.sk_step(Tar.KUser{pm}, Tar.AStr{err, s}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)
        case _:
          Unit
    case Tar.KGroup{+pm, +un}:
      match a:
        case Tar.AStr{+err, +s}:
          G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KGroup{pm, un}, Tar.AStr{err, s}, sc, fuel, ob, bx), Tar.sk_step(Tar.KGroup{pm, un}, Tar.AStr{err, s}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)
        case _:
          Unit
    case _:
      Unit

def KELRBX(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, k: Tar.Sk, a: Tar.Ans, +sc: Tar.Sc, +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +gout: List<&2, U32>, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat) -> Type:
  match k:
    case Tar.KStat{+d, +name, +path}:
      match a:
        case Tar.AStat{+k2, +v, ws}:
          G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KStat{d, name, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, bx), Tar.sk_step(Tar.KStat{d, name, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)
        case _:
          Unit
    case Tar.KFstat{+fd, +path}:
      match a:
        case Tar.AStat{+k2, +v, ws}:
          G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KFstat{fd, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, bx), Tar.sk_step(Tar.KFstat{fd, path}, Tar.AStat{k2, v, ws}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)
        case _:
          Unit
    case Tar.KReadD{+st, +fd, +path}:
      match a:
        case Tar.ANames{+e, ns}:
          G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KReadD{st, fd, path}, Tar.ANames{e, ns}, sc, fuel, ob, bx), Tar.sk_step(Tar.KReadD{st, fd, path}, Tar.ANames{e, ns}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)
        case _:
          Unit
    case Tar.KLink{+st, +path}:
      match a:
        case Tar.AStr{+e, +s}:
          G8K0.GX(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, Tar.sk_step(Tar.KLink{st, path}, Tar.AStr{e, s}, sc, fuel, ob, bx), Tar.sk_step(Tar.KLink{st, path}, Tar.AStr{e, s}, sc, fuel, ob, CG3.nb(bx)), fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)
        case _:
          Unit
    case _:
      Unit

# KEBX's type (k in KUser / KGroup). out is the IMAGE output (LXFP's vo),
# gout the gzip run's; j, o, kx as KEB0.KEBT (image at CG3.nb(bx)); jc a copy
# of the image's J at the scan point (as G8I6.EMT's jv, ps = Ps{w, fds}).
def KEBXT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx) -> Type:
  @k: Tar.Sk -> @a: Tar.Ans -> @+sc: Tar.Sc -> @+fuel: Nat -> @ob: Words.Sink -> @+bx: Tar.Bx ->
  @fds: List<&2, M.Fd> -> @inp: List<&2, U32> -> @out: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @mu: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> -> @gout: List<&2, U32> ->
  @hak: {C8.sk_ok(k, a) == True{} : Bool} -> @j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds) ->
  @jc: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), a, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}) ->
  @o: CE9.OSCN(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, ob, CG3.nb(bx), out) -> @kx: CE9.KXS(w, roots0, fds, Tar.sc_tot(sc), k) ->
  @hgz: {Tar.cfg_gz(Tar.bx_cfg(bx)) == True{} : Bool} -> @fsi: CG8B.FSI(CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), U32.to_nat(Tar.cfg_depth(C)), T0, w0, L, B, U) ->
  KERBX(w, roots0, C, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)

# KELBX's type (the pm_link sites), the same binders without kx
def KELBXT(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat, +T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx) -> Type:
  @k: Tar.Sk -> @a: Tar.Ans -> @+sc: Tar.Sc -> @+fuel: Nat -> @ob: Words.Sink -> @+bx: Tar.Bx ->
  @fds: List<&2, M.Fd> -> @inp: List<&2, U32> -> @out: List<&2, U32> -> @th: U32 -> @tr: List<&2, Ft.Ev> -> @mu: List<&2, Fs.Mut> -> @log: List<&2, Fs.Xe> -> @gout: List<&2, U32> ->
  @hak: {C8.sk_ok(k, a) == True{} : Bool} -> @j: C8.JK(w, roots0, U, B40, B64, k, a, sc, CG3.nb(bx), fds) ->
  @jc: C8.J(w, roots0, U, B40, B64, CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), a, Tar.Mw{Tar.OqM{}, M.Ps{w, fds}, inp, out, th, tr, mu, log}) ->
  @o: CE9.OSCN(w, roots0, C, U32.to_nat(Tar.cfg_depth(C)), L, sc, ob, CG3.nb(bx), out) ->
  @hgz: {Tar.cfg_gz(Tar.bx_cfg(bx)) == True{} : Bool} -> @fsi: CG8B.FSI(CG3.cs(Tar.SScan{k, sc, fuel, ob, bx}), U32.to_nat(Tar.cfg_depth(C)), T0, w0, L, B, U) ->
  KELRBX(w, roots0, C, L, k, a, sc, fuel, ob, bx, fds, inp, out, th, tr, mu, log, gout, T0, w0, B, U)

# the statements, closed (bridge-gzo 33 takes them as typed parameters):
# G8K6.KEBX : KEBXS(), G8K7.KELBX : KELBXS() -- KELB.KELB's parameters + T0, w0, B
def KEBXS() -> Type:
  @+w: Fs.World -> @+roots0: List<&2, String> -> @+U: Nat -> @+B40: Nat -> @+B64: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+eB: {U64.up(64n, 1n) == B64 : Nat} -> @+e40: {U64.up(40n, 1n) == B40 : Nat} ->
  @+hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool} -> @+hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool} -> @+hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool} ->
  @+hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool} -> @+hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool} -> @+hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool} ->
  @+C: Tar.Cfg -> @+L: U32 -> @+hd0: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool} -> @+h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool} -> @+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool} ->
  @+hg: {Tar.cfg_gz(C) == False{} : Bool} -> @+hout: {Tar.cfg_out(C) == "/dev/stdout" : String} -> @+hchk: {Tar.cfg_chk(C) == True{} : Bool} -> @+hverb: {Tar.cfg_verbose(C) == False{} : Bool} ->
  @+N: Nat -> @+eN: {1n+Lk.Bd(14n) == N : Nat} -> @+hr: {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool} -> @+hids: {M.ids_ok(w) == True{} : Bool} ->
  @+T0: Arr.D.BT -> @+w0: Nat -> @+B: Tar.Bx ->
  KEBXT(w, roots0, C, L, U, B40, B64, T0, w0, B)

def KELBXS() -> Type:
  @+w: Fs.World -> @+roots0: List<&2, String> -> @+U: Nat -> @+B40: Nat -> @+B64: Nat -> @+eU: {U64.up(32n, 1n) == U : Nat} -> @+eB: {U64.up(64n, 1n) == B64 : Nat} -> @+e40: {U64.up(40n, 1n) == B40 : Nat} ->
  @+hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool} -> @+hnl: {Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool} -> @+hnlen: {Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool} ->
  @+hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool} -> @+hno: {M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool} -> @+hcd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool} ->
  @+C: Tar.Cfg -> @+L: U32 -> @+hd0: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool} -> @+h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool} -> @+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool} ->
  @+hg: {Tar.cfg_gz(C) == False{} : Bool} -> @+hout: {Tar.cfg_out(C) == "/dev/stdout" : String} -> @+hchk: {Tar.cfg_chk(C) == True{} : Bool} -> @+hverb: {Tar.cfg_verbose(C) == False{} : Bool} ->
  @+N: Nat -> @+eN: {1n+Lk.Bd(14n) == N : Nat} -> @+hr: {M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool} -> @+hids: {M.ids_ok(w) == True{} : Bool} ->
  @+T0: Arr.D.BT -> @+w0: Nat -> @+B: Tar.Bx ->
  KELBXT(w, roots0, C, L, U, B40, B64, T0, w0, B)
