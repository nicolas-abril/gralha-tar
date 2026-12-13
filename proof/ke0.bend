# tar_entries, create half, KEmit part 0 (bridge-emit): the member's base
# facts, a leaf (ce9's KX can import it). For the model's entry at path p
# of kind k (node meta m): ksx(k, m) is the kind the model lists (ekind's:
# a symlink's mode is m_sym's 511; ce9's kset gives a symlink m itself);
# KB(w, p, k, m) is what ke4/ke6 need of it beyond KX: meta_ok(m), p not
# ending in '/' and non-empty, p and the owner names str_ok, a symlink's
# target / a hard link's first path str_ok, a regular file's data bytes
# with |d| below 2^64 (to_nat(from_nat |d|) == |d|), and cok(p): p's
# components (fsm's split, '.' dropped) are safe (no "..", no NUL) and
# not none (ke11 CQ turns it into ce21 mokm's comps facts).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/packed.bend as Pk

def ksx(k: Fs.EKind, +m: Fs.Meta) -> Fs.EKind:
  match k:
    case Fs.EReg{m2, +d}:
      Fs.EReg{m, d}
    case Fs.EDir{m2}:
      Fs.EDir{m}
    case Fs.ESym{m2, +tg}:
      Fs.ESym{M.m_sym(m), tg}
    case Fs.EFifo{m2}:
      Fs.EFifo{m}
    case Fs.EDev{m2, +bk, +xx, +yy}:
      Fs.EDev{m, bk, xx, yy}
    case Fs.ELink{+q}:
      Fs.ELink{q}

def cok(+p: String) -> Bool:
  M.cs_ok(M.no_dots(M.comps(p)))

def KBK(k: Fs.EKind) -> Type:
  match k:
    case Fs.EReg{m2, +d}:
      Sigma<&1, &1, {BL.bytes_ok(d) == True{} : Bool}, _ => {Pk.lenn(d) == U64.to_nat(U64.from_nat(List.length(&2, U32, d))) : Nat}>
    case Fs.ESym{m2, +tg}:
      {M.str_ok(tg) == True{} : Bool}
    case Fs.ELink{+q}:
      {M.str_ok(q) == True{} : Bool}
    case _:
      Unit

def KB(+w: Fs.World, +p: String, k: Fs.EKind, +m: Fs.Meta) -> Type:
  Sigma<&1, &1, {M.meta_ok(m) == True{} : Bool}, _ =>
  Sigma<&1, &1, {M.drop_sl(Ustar.srev(p, "")) == Ustar.srev(p, "") : String}, _ =>
  Sigma<&1, &1, {String.is_empty(p) == False{} : Bool}, _ =>
  Sigma<&1, &1, {M.str_ok(p) == True{} : Bool}, _ =>
  Sigma<&1, &1, {cok(p) == True{} : Bool}, _ =>
  Sigma<&1, &1, {M.str_ok(M.acct_name(Fs.users(w), M.m_uid(m))) == True{} : Bool}, _ =>
  Sigma<&1, &1, {M.str_ok(M.acct_name(Fs.groups(w), M.m_gid(m))) == True{} : Bool}, _ =>
  KBK(k)>>>>>>>
