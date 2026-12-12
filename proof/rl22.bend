# bridge-real, layer 22: a tame entry's facts, unpacked for a member lemma.
# tame_e(Xe{Ent{p, k}, un, gn}, W) (fsm39) gives: p cleans to cs, the
# parents sinit(cs) resolve from the cwd to a directory td = NDir{dm, dks}
# (fsm3 CP chain via CPB_CP/TRES_CPB), the last name is absent from dks,
# and the kind's own condition tm_k (links: the target) holds (TU).
# CLEAN_OK: a cleaned name's components are cs_ok (so tar x's checks pass:
# rl17 LNIL_F / HASDD_F, via CS_LNIL / CS_HASDD here).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm11.bend as F11
import ./fsm16.bend as F16
import ./fsm39.bend as F39
import ./rl16.bend as RL16
import ./rl17.bend as RL17
import ../../bend2-libs/proof-kit/array.bend as Arr

def CG_OK(ok: Bool, +L: List<&2, String>, +cs: List<&2, String>, +h: {M.clean_go(ok, L) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, Equal.cong(Maybe<&2, List<&2, String>>, Bool, m => Maybe.is_some(&2, List<&2, String>, m), None{}, Some{cs}, h))

def CLEAN_OK(+p: String, +cs: List<&2, String>, +h: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {M.cs_ok(cs) == True{} : Bool}:
  +L = M.no_dots(M.comps(p))
  Equal.trans(Bool, M.cs_ok(cs), M.cs_ok(L), True{},
    Equal.cong(List<&2, String>, Bool, z => M.cs_ok(z), cs, L, Equal.sym(List<&2, String>, L, cs, RL16.CLEAN_GO(M.cs_ok(L), L, cs, h))),
    CG_OK(M.cs_ok(L), L, cs, h))

def CS_LNIL(+p: String, +cs: List<&2, String>, +h: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {Tar.lnil(cs) == False{} : Bool}:
  RL17.LNIL_F(cs, CLEAN_OK(p, cs, h))

def CS_HASDD(+p: String, +cs: List<&2, String>, +h: {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}) -> {Tar.has_dd(cs) == False{} : Bool}:
  RL17.HASDD_F(cs, RL17.AND_R(Bool.not(List.is_empty(&2, String, cs)), M.all_safe(cs), CLEAN_OK(p, cs, h)))

def ISNONE(m: Maybe<&2, Nat>, +h: {Maybe.is_none(&2, Nat, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      {==}
    case Some{x}:
      Arr.C1.Bool.clash.ft({Some{x} == None{} : Maybe<&2, Nat>}, h)

# the parent directory's facts
def TDP(+cs: List<&2, String>, +W: Fs.World, +td: Nat) -> Type:
  Sigma<&1, &1, Fs.Meta, dm => Sigma<&1, &1, List<&2, Fs.Kid>, dks =>
    Sigma<&1, &1, {M.nget(Fs.nodes(W), td) == Fs.NDir{dm, dks} : Fs.Node}, e => {M.kfind(dks, M.slast(cs)) == None{} : Maybe<&2, Nat>}>>>

def TDS(+cs: List<&2, String>, +W: Fs.World) -> Type:
  Sigma<&1, &1, Nat, td => Sigma<&1, &1, {F16.tres(M.sinit(cs), Fs.nodes(W), Fs.cwd(W)) == Some{td} : Maybe<&2, Nat>}, e => TDP(cs, W, td)>>

def TU.d(+cs: List<&2, String>, +W: Fs.World, +td: Nat,
    +hn: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(Fs.nodes(W), td)), M.slast(cs))) == True{} : Bool},
    r: F11.ISD(M.nget(Fs.nodes(W), td))) -> TDP(cs, W, td):
  match r:
    case (+dm, r1):
      match r1:
        case (+dks, +e):
          +c = M.slast(cs)
          +hk = ISNONE(M.kfind(M.kids_of(M.nget(Fs.nodes(W), td)), c), hn)
          (dm, (dks, (e, Equal.trans(Maybe<&2, Nat>, M.kfind(dks, c), M.kfind(M.kids_of(M.nget(Fs.nodes(W), td)), c), None{},
            Equal.cong(Fs.Node, Maybe<&2, Nat>, z => M.kfind(M.kids_of(z), c), Fs.NDir{dm, dks}, M.nget(Fs.nodes(W), td), Equal.sym(Fs.Node, M.nget(Fs.nodes(W), td), Fs.NDir{dm, dks}, e)),
            hk))))

def TU.t(mt: Maybe<&2, Nat>, +cs: List<&2, String>, +W: Fs.World,
    +em: {F16.tres(M.sinit(cs), Fs.nodes(W), Fs.cwd(W)) == mt : Maybe<&2, Nat>}, +h: {F39.tm_at(mt, M.slast(cs), Fs.nodes(W)) == True{} : Bool}) -> TDS(cs, W):
  match mt:
    case None{}:
      Arr.C1.Bool.clash.ft(TDS(cs, W), h)
    case Some{+td}:
      +NS = Fs.nodes(W)
      +A = M.is_dir(M.nget(NS, td))
      +B = Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(NS, td)), M.slast(cs)))
      (td, (em, TU.d(cs, W, td, RL17.AND_R(A, B, h), F11.DIRV(M.nget(NS, td), RL17.AND_L(A, B, h)))))

# a tame entry, unpacked
def TUS(+p: String, +k: Fs.EKind, +W: Fs.World) -> Type:
  Sigma<&1, &1, List<&2, String>, cs => Sigma<&1, &1, {M.clean(p) == Some{cs} : Maybe<&2, List<&2, String>>}, e =>
    Sigma<&1, &1, {F39.tm_k(k, cs, W) == True{} : Bool}, e2 => TDS(cs, W)>>>

def TU.c(m: Maybe<&2, List<&2, String>>, +p: String, +k: Fs.EKind, +W: Fs.World,
    +em: {M.clean(p) == m : Maybe<&2, List<&2, String>>}, +h: {F39.tm_cl(m, k, W) == True{} : Bool}) -> TUS(p, k, W):
  match m:
    case None{}:
      Arr.C1.Bool.clash.ft(TUS(p, k, W), h)
    case Some{+cs}:
      +A = F39.tm_at(F16.tres(M.sinit(cs), Fs.nodes(W), Fs.cwd(W)), M.slast(cs), Fs.nodes(W))
      +B = F39.tm_k(k, cs, W)
      (cs, (em, (RL17.AND_R(A, B, h), TU.t(F16.tres(M.sinit(cs), Fs.nodes(W), Fs.cwd(W)), cs, W, {==}, RL17.AND_L(A, B, h)))))

def TU(+p: String, +k: Fs.EKind, +un: String, +gn: String, +W: Fs.World, +h: {F39.tame_e(Fs.Xe{Fs.Ent{p, k}, un, gn}, W) == True{} : Bool}) -> TUS(p, k, W):
  TU.c(M.clean(p), p, k, W, {==}, h)
