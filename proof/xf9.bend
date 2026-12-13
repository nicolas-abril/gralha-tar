# bridge-xfile, layer 9: xf8's frame FX at the start of tar x of the
# archive file F (for bridge-cli's tar_cli, file mode).
#   FX1: tar c's world with its archive, cl11.W1(w, F, m0, B) (F missing
#      from cwd, cwd a directory): FXW(W1, [], F, nlen(nodes w), B) -- F
#      names the new node L = nlen(nodes w), which holds B, no descriptor.
#   CLR: clear(W, roots) keeps FXW when no root is F (sfresh, arch_ok's).
# So the extraction's first process state Ps{clear(W1, roots), []} has
# FX for (F, L, B); xf8 MANS carries it along the run.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../core.bend as Tar
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64
import ./fsm1.bend as F1
import ./cl9.bend as C9
import ./cl11.bend as C11
import ./cl12.bend as C12
import ./xf8.bend as XF8

# F appended to kids that miss it is found at the end (cl15's KFS)
def KFS(ks: List<&2, Fs.Kid>, +b: String, +L: Nat, +h: {M.kfind(ks, b) == None{} : Maybe<&2, Nat>}) -> {M.kfind(M.kapp(ks, Fs.Kid{b, L}), b) == Some{L} : Maybe<&2, Nat>}:
  match ks:
    case Nil{}:
      Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{L}, M.kfind(Nil{}, b)), String.eq(b, b), True{}, F1.seq(b))
    case Con{Fs.Kid{+m, +i}, +t}:
      +e1 = C12.KFN1(String.eq(m, b), i, t, b, h)
      +e2 = C12.KFN2(String.eq(m, b), i, t, b, h)
      Equal.trans(Maybe<&2, Nat>, Bool.pick(Maybe<&2, Nat>, String.eq(m, b), Some{i}, M.kfind(M.kapp(t, Fs.Kid{b, L}), b)), M.kfind(M.kapp(t, Fs.Kid{b, L}), b), Some{L},
        Equal.cong(Bool, Maybe<&2, Nat>, z => Bool.pick(Maybe<&2, Nat>, z, Some{i}, M.kfind(M.kapp(t, Fs.Kid{b, L}), b)), String.eq(m, b), False{}, e1),
        KFS(t, b, L, e2))

def FX1.w(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +F: String, +m0: Fs.Meta, +B: List<&2, U32>, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), F)) == True{} : Bool})
    -> XF8.FXW(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, F, m0, B), [], F, M.nlen(ns), B):
  +N1 = C9.ns1(ns, wc, F, nw, m0, B)
  +L = M.nlen(ns)
  +ks = M.kids_of(M.nget(ns, wc))
  +hk = Equal.trans(Maybe<&2, Nat>, M.kfind(M.kids_of(M.nget(N1, wc)), F), M.kfind(M.kapp(ks, Fs.Kid{F, L}), F), Some{L},
    Equal.cong(List<&2, Fs.Kid>, Maybe<&2, Nat>, z => M.kfind(z, F), M.kids_of(M.nget(N1, wc)), M.kapp(ks, Fs.Kid{F, L}), C11.KID1(ns, wc, F, nw, m0, B, hd)),
    KFS(ks, F, L, C12.ISN(M.kfind(ks, F), hf)))
  +hb = Equal.cong(Fs.Node, Maybe<&2, List<&2, U32>>, z => Tar.node_bytes(z), M.nget(N1, L), Fs.NReg{m0, B}, C12.NGL(ns, wc, F, nw, m0, B, hd))
  (hk, (hb, {==}))

# FX1: the archive file made by tar c (W1) is F's node L = nlen(nodes w), holding B
def FX1(w: Fs.World, +F: String, +m0: Fs.Meta, +B: List<&2, U32>, +hd: {M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool},
    +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w))), F)) == True{} : Bool})
    -> XF8.FXW(C11.W1(w, F, m0, B), [], F, M.nlen(Fs.nodes(w)), B):
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      FX1.w(ns, wr, wc, us, gs, eu, eg, um, nw, F, m0, B, hd, hf)

def EQS(+c: Nat) -> {Nat.is_eq(c, c) == True{} : Bool}:
  Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Nat.cmp(c, c), EQ{}, Nt.ncmp(c))

# removing a root (not F) from cwd keeps FXW
def CLR1(w: Fs.World, +fds: List<&2, M.Fd>, +r: String, +F: String, +iF: Nat, +B: List<&2, U32>, +hr: {String.eq(r, F) == False{} : Bool}, fx: XF8.FXW(w, fds, F, iF, B))
    -> XF8.FXW(M.rmkid(w, Fs.cwd(w), r), fds, F, iF, B):
  match w:
    case Fs.World{+ns, +wr, +wc, +us, +gs, +eu, +eg, +um, +nw}:
      match fx:
        case (+hk, fx1):
          match fx1:
            case (+hb, +hw):
              +hu = Equal.trans(Bool, XF8.ulh(Nat.is_eq(wc, wc), String.eq(r, F)), XF8.ulh(True{}, String.eq(r, F)), True{},
                Equal.cong(Bool, Bool, z => XF8.ulh(z, String.eq(r, F)), Nat.is_eq(wc, wc), True{}, EQS(wc)),
                Equal.cong(Bool, Bool, z => Bool.not(z), String.eq(r, F), False{}, hr))
              XF8.KBX(M.rmkid(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, wc, r), fds, F, iF, B, XF8.RMK(ns, wc, wc, r, nw, F, iF, B, hk, hb, hu), hw)

# CLR: clear(W, roots) keeps FXW when no root is F
def CLR(roots: List<&2, String>, +w: Fs.World, +fds: List<&2, M.Fd>, +F: String, +iF: Nat, +B: List<&2, U32>, +hs: {M.sfresh(roots, F) == True{} : Bool}, fx: XF8.FXW(w, fds, F, iF, B))
    -> XF8.FXW(M.clear_go(roots, w), fds, F, iF, B):
  match roots:
    case Nil{}:
      fx
    case Con{+r, +t}:
      +hr = F1.nott(String.eq(r, F), F1.andl(Bool.not(String.eq(r, F)), M.sfresh(t, F), hs))
      CLR(t, M.rmkid(w, Fs.cwd(w), r), fds, F, iF, B, F1.andr(Bool.not(String.eq(r, F)), M.sfresh(t, F), hs), CLR1(w, fds, r, F, iF, B, hr, fx))
