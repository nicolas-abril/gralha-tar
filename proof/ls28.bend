# tar t (run_list), part 28: the fuel premise discharged.
#   K6/K8    rp6's and ls8's k5 are ls27's k5.
#   CM/CSL/BM/BMX/FS   ls24b's cm/csl/bm/bmx and ls13's fs are ls27's copies.
#   LFUEL    : L24B.LFT()   (ls27 LF moved onto ls24b/ls13's names)
#   LS_PLAIN : CL27.PLS(xt)   = L25.LS_PLAINF(xt, LFUEL)   (no parameters)
#   LS_GZW(xt, gw: L26.XGW(xt)) : CE24.LGZ()'s text = L26.LS_GZP(xt, gw, LS_PLAIN)  (gw: bridge-xgz's walk)
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ./ce21.bend as CE21
import ./cl27.bend as CL27
import ./rl29.bend as RL29
import ./rp6.bend as RP6
import ./rp7.bend as RP7
import ./ls8.bend as L8
import ./ls13.bend as L13
import ./ls24.bend as L24
import ./ls24b.bend as L24B
import ./ls25.bend as L25
import ./ls26.bend as L26
import ./ls27.bend as L27
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/gzip-frame/SPEC.bend as G

def K6(k: Nat) -> {RP6.k5(k) == L27.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 5n+z, RP6.k5(q), L27.k5(q), K6(q))

def K8(k: Nat) -> {L8.k5(k) == L27.k5(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 5n+z, L8.k5(q), L27.k5(q), K8(q))

def CM(m: CE1.Mm, +B: Nat) -> {L24B.cm(m, B) == L27.cm(m, B) : Nat}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          +H : Hd.Mh = Hd.Mh{path, k, mode, uid, gid, sz, mtime, ns, uname, gname, link, maj, min}
          +A1 = RP7.kk(H)
          +A2 = Nat.add(2n, Nat.double(U64.to_nat(sz)))
          Equal.trans(Nat, L24.cu(RP7.pc(H), B, sz),
            Nat.add(Nat.add(4n, 3n+(6n+L27.k5(A1))), Nat.add(L24.gbu(B), 2n+L8.k5(A2))),
            L27.cu(L27.pc(H), B, sz),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(4n, 3n+(6n+z)), Nat.add(L24.gbu(B), 2n+L8.k5(A2))), RP6.k5(A1), L27.k5(A1), K6(A1)),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(4n, 3n+(6n+L27.k5(A1))), Nat.add(L27.gbu(B), 2n+z)), L8.k5(A2), L27.k5(A2), K8(A2)))

def CSL(ms: List<&2, CE1.Mm>, +B: Nat) -> {L24B.csl(ms, B) == L27.csl(ms, B) : List<&2, Nat>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      Equal.trans(List<&2, Nat>, Con{L24B.cm(m, B), L24B.csl(t, B)}, Con{L27.cm(m, B), L24B.csl(t, B)}, Con{L27.cm(m, B), L27.csl(t, B)},
        Equal.cong(Nat, List<&2, Nat>, z => Con{z, L24B.csl(t, B)}, L24B.cm(m, B), L27.cm(m, B), CM(m, B)),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Con{L27.cm(m, B), z}, L24B.csl(t, B), L27.csl(t, B), CSL(t, B)))

def BM(m: CE1.Mm) -> {L24B.bm(m) == L27.bm(m) : Nat}:
  match m:
    case CE1.Mm{h, +d}:
      match h:
        case Hd.Mh{+path, +k, +mode, +uid, +gid, +sz, +mtime, +ns, +uname, +gname, +link, +maj, +min}:
          {==}

def BMX(ms: List<&2, CE1.Mm>) -> {L24B.bmx(ms) == L27.bmx(ms) : Nat}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      Equal.trans(Nat, Nat.max(L24B.bm(m), L24B.bmx(t)), Nat.max(L27.bm(m), L24B.bmx(t)), Nat.max(L27.bm(m), L27.bmx(t)),
        Equal.cong(Nat, Nat, z => Nat.max(z, L24B.bmx(t)), L24B.bm(m), L27.bm(m), BM(m)),
        Equal.cong(Nat, Nat, z => Nat.max(L27.bm(m), z), L24B.bmx(t), L27.bmx(t), BMX(t)))

def FS(cs: List<&2, Nat>, +E: Nat) -> {L13.fs(cs, E) == L27.fs(cs, E) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Equal.cong(Nat, Nat, z => Nat.add(c, z), L13.fs(r, E), L27.fs(r, E), FS(r, E))

def LFUELF(+ms: List<&2, CE1.Mm>, +z: Nat, +hms: {CE21.msok(ms) == True{} : Bool},
    +T: U64.U64, +hT: {Nat.is_lt(Pk.lenn(CE2.plain(ms, z)), 1n+U64.to_nat(T)) == True{} : Bool},
    +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64})
    -> {Nat.is_lt(L13.fs(L24B.csl(ms, L24B.bmx(ms)), 8n), RL29.lw(Tar.xinner(o), o)) == True{} : Bool}:
  +A = L24B.csl(ms, L24B.bmx(ms))
  +e = Equal.trans(Nat, L13.fs(A, 8n), L27.fs(A, 8n), L27.fs(L27.csl(ms, L27.bmx(ms)), 8n), FS(A, 8n),
    Equal.trans(Nat, L27.fs(A, 8n), L27.fs(L27.csl(ms, L24B.bmx(ms)), 8n), L27.fs(L27.csl(ms, L27.bmx(ms)), 8n),
      Equal.cong(List<&2, Nat>, Nat, y => L27.fs(y, 8n), A, L27.csl(ms, L24B.bmx(ms)), CSL(ms, L24B.bmx(ms))),
      Equal.cong(Nat, Nat, b => L27.fs(L27.csl(ms, b), 8n), L24B.bmx(ms), L27.bmx(ms), BMX(ms))))
  Nt.lt.rw(L13.fs(A, 8n), L27.fs(L27.csl(ms, L27.bmx(ms)), 8n), RL29.lw(Tar.xinner(o), o), e, L27.LF(ms, z, hms, T, hT, o, ho))

# the fuel bound, no premise
def LFUEL() -> L24B.LFT():
  ms => z => hms => T => hT => o => ho => LFUELF(ms, z, hms, T, hT, o, ho)

# tar t over a plain archive
def LS_PLAIN(+xt: U32) -> CL27.PLS(xt):
  L25.LS_PLAINF(xt, LFUEL())

# tar t over a gzip'd archive, given the gzip'd stdin walk
def LS_GZW(+xt: U32, gw: L26.XGW(xt)) ->
  @+ms: List<&2, CE1.Mm> -> @+b: List<&2, U32> -> @v: G.Gzip<b, CE2.plain(ms, 1024n)> ->
  @+hms: {CE21.msok(ms) == True{} : Bool} ->
  @+Tp: U64.U64 -> @+hTp: {Nat.is_lt(Pk.lenn(CE2.plain(ms, 1024n)), 1n+U64.to_nat(Tp)) == True{} : Bool} ->
  @+Tb: U64.U64 -> @+hTb: {Nat.is_lt(Pk.lenn(b), 1n+U64.to_nat(Tb)) == True{} : Bool} ->
  {Tar.run_list(b, True{}, "-", xt) == CE2.rdall(ms) : List<&2, Fs.Xe>}:
  L26.LS_GZP(xt, gw, LS_PLAIN(xt))
