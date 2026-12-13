# bridge-real, layer 2: the create scan's small agreements with the model.
# ROOT_PATH_EQ: tar c's root path (core) is the model's (fsm).
# OPENF/FSTAT: a regular file opened (flags 81: read, no-follow) gets the
# next descriptor, and fstat on it (the descriptor read back from its word,
# below 2^32) answers the node's stat.
# HL_LOOK/HL_USE: tar c's hard-link table (device 1, inode and count as
# words) is the model's (Nat inode and count) mapped (hmap), while inodes
# are below 2^64 and counts in 1 .. 2^32 - 1 (hl_ok): the lookup finds the
# same name, a use counts down and forgets alike.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/proof/word.bend as Wd
import ./fsm3.bend as F3
import ./fsm1.bend as F1
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Root paths
# ----------

def DL.c(c: Bool, +x: U32, +t: String, +e: {U32.is_eq(x, 47) == c : Bool}, ih: {Tar.drop_lead(t, Ustar.head_is(t, 47)) == M.drop_sl(t) : String})
    -> {Tar.drop_lead(SCon{Chr{x}, t}, c) == Bool.pick(String, c, M.drop_sl(t), SCon{Chr{x}, t}) : String}:
  match c:
    case True{}:
      ih
    case False{}:
      {==}

# dropping leading '/'s: core's drop_lead is the model's drop_sl
def DL(s: String) -> {Tar.drop_lead(s, Ustar.head_is(s, 47)) == M.drop_sl(s) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      DL.c(U32.is_eq(x, 47), x, t, {==}, DL(t))

def SREV(s: String, acc: String) -> {Ustar.srev(s, acc) == M.srev(s, acc) : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, t}:
      SREV(t, SCon{h, acc})

def EQE(r: String) -> {String.eq(r, "") == String.is_empty(r) : Bool}:
  match r:
    case SNil{}:
      {==}
    case SCon{h, t}:
      {==}

def RP_TAIL(+r: String) -> {Bool.pick(String, String.eq(r, ""), ".", Ustar.srev(r, "")) == Bool.pick(String, String.is_empty(r), ".", M.srev(r, "")) : String}:
  %Equal.sym(Bool, String.eq(r, ""), String.is_empty(r), EQE(r)) : {Bool.pick(String, _, ".", Ustar.srev(r, "")) == Bool.pick(String, String.is_empty(r), ".", M.srev(r, "")) : String}
  %Equal.sym(String, Ustar.srev(r, ""), M.srev(r, ""), SREV(r, "")) : {Bool.pick(String, String.is_empty(r), ".", _) == Bool.pick(String, String.is_empty(r), ".", M.srev(r, "")) : String}
  {==}

def RP_MID(+q: String) -> {Tar.drop_lead(Ustar.srev(q, ""), Ustar.head_is(Ustar.srev(q, ""), 47)) == M.drop_sl(M.srev(q, "")) : String}:
  %Equal.sym(String, Ustar.srev(q, ""), M.srev(q, ""), SREV(q, "")) : {Tar.drop_lead(_, Ustar.head_is(_, 47)) == M.drop_sl(M.srev(q, "")) : String}
  DL(M.srev(q, ""))

# tar c's root path is the model's
def ROOT_PATH_EQ(+b: String) -> {Tar.root_path(b) == M.root_path(b) : String}:
  +q = Tar.drop_lead(b, Ustar.head_is(b, 47))
  +r = Tar.drop_lead(Ustar.srev(q, ""), Ustar.head_is(Ustar.srev(q, ""), 47))
  %Equal.sym(String, Bool.pick(String, String.eq(r, ""), ".", Ustar.srev(r, "")), Bool.pick(String, String.is_empty(r), ".", M.srev(r, "")), RP_TAIL(r)) : {_ == M.root_path(b) : String}
  %Equal.sym(String, Tar.drop_lead(Ustar.srev(q, ""), Ustar.head_is(Ustar.srev(q, ""), 47)), M.drop_sl(M.srev(q, "")), RP_MID(q)) : {Bool.pick(String, String.is_empty(_), ".", M.srev(_, "")) == M.root_path(b) : String}
  %Equal.sym(String, Tar.drop_lead(b, Ustar.head_is(b, 47)), M.drop_sl(b), DL(b)) : {Bool.pick(String, String.is_empty(M.drop_sl(M.srev(_, ""))), ".", M.srev(M.drop_sl(M.srev(_, "")), "")) == M.root_path(b) : String}
  {==}

# Opening and fstat'ing a regular file
# ------------------------------------

# open(d, c, read|nofollow) of a regular file: the next descriptor
def OPENF(+w: Fs.World, +fds: List<&2, M.Fd>, +d: M.Dir, +c: String, +j: Nat, +c2: String, +i: Nat, +m: Fs.Meta, +data: List<&2, U32>,
    +hv: {M.at(M.Ps{w, fds}, d, c, False{}) == M.VHit{j, c2, i} : M.Rv},
    +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node})
    -> {M.openat(M.Ps{w, fds}, d, c, Tar.m_fl(81), 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}:
  %Equal.sym(M.Rv, M.at(M.Ps{w, fds}, d, c, False{}), M.VHit{j, c2, i}, hv) : {M.op_rv(M.Ps{w, fds}, Tar.m_fl(81), _, 0) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(M.ps_w(M.Ps{w, fds})), i), Fs.NReg{m, data}, hn) : {M.op_hit(M.Ps{w, fds}, Tar.m_fl(81), _, i) == M.Pr{M.Ps{w, M.fadd(fds, M.FdOpen{i, False{}, 0n})}, M.ROk{M.flen(fds)}} : M.Pr}
  {==}

# fstat on the descriptor tar c got back (a word): the node's stat
def FSTAT(+w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +wr: Bool, +off: Nat, +name: String, +f: Bool, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat},
    +h: {Nat.is_lt(M.flen(fds), U) == True{} : Bool})
    -> {Tar.m_stat(True{}, M.Ps{w, M.fadd(fds, M.FdOpen{i, wr, off})}, U32.from_nat(M.flen(fds)), name, f) == M.st_node(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i)) : M.Sr}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(M.flen(fds))), M.flen(fds), Wd.TNFN(M.flen(fds), U, eU, h)) : {Tar.fd_stat(M.fget(M.fadd(fds, M.FdOpen{i, wr, off}), _), Fs.nodes(w)) == M.st_node(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i)) : M.Sr}
  %Equal.sym(M.Fd, M.fget(M.fadd(fds, M.FdOpen{i, wr, off}), M.flen(fds)), M.FdOpen{i, wr, off}, F3.FGA_EQ(fds, M.FdOpen{i, wr, off})) : {Tar.fd_stat(_, Fs.nodes(w)) == M.st_node(M.nget(Fs.nodes(w), i), i, M.nlink(Fs.nodes(w), i)) : M.Sr}
  {==}

# Hard links
# ----------

def hmap(hl: List<&2, M.Hl>) -> List<&2, Tar.Hl>:
  match hl:
    case Nil{}:
      []
    case Con{M.Hl{j, p, l}, t}:
      Tar.Hl{U64.U64{0, 1}, U64.from_nat(j), p, U32.from_nat(l)} <> hmap(t)

# inodes below B (2^64), counts in 1 .. U - 1 (U = 2^32)
def hl_ok(hl: List<&2, M.Hl>, +B: Nat, +U: Nat) -> Bool:
  match hl:
    case Nil{}:
      True{}
    case Con{M.Hl{+j, p, +l}, t}:
      Bool.and(Bool.and(Nat.is_lt(j, B), Bool.and(Nat.is_lt(0n, l), Nat.is_lt(l, U))), hl_ok(t, B, U))

def fnd(m: Maybe<&2, String>) -> Tar.Fnd:
  match m:
    case None{}:
      Tar.Fnd{False{}, ""}
    case Some{p}:
      Tar.Fnd{True{}, p}

def LTB(+j: Nat, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +h: {Nat.is_lt(j, B) == True{} : Bool}) -> {Nat.is_lt(j, U64.up(64n, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, U64.up(64n, 1n), B, eB) : {Nat.is_lt(j, _) == True{} : Bool}
  h

# inodes below 2^64 compare as their words do
def HEQ(+j: Nat, +i: Nat, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +hj: {Nat.is_lt(j, B) == True{} : Bool}, +hi: {Nat.is_lt(i, B) == True{} : Bool})
    -> {U64.eq(U64.from_nat(j), U64.from_nat(i)) == Nat.is_eq(j, i) : Bool}:
  %Equal.sym(Bool, U64.eq(U64.from_nat(j), U64.from_nat(i)), Nat.is_eq(U64.to_nat(U64.from_nat(j)), U64.to_nat(U64.from_nat(i))), UP.EQ(U64.from_nat(j), U64.from_nat(i))) : {_ == Nat.is_eq(j, i) : Bool}
  %Equal.sym(Nat, U64.to_nat(U64.from_nat(j)), j, UP.FROMNAT(j, LTB(j, B, eB, hj))) : {Nat.is_eq(_, U64.to_nat(U64.from_nat(i))) == Nat.is_eq(j, i) : Bool}
  %Equal.sym(Nat, U64.to_nat(U64.from_nat(i)), i, UP.FROMNAT(i, LTB(i, B, eB, hi))) : {Nat.is_eq(j, _) == Nat.is_eq(j, i) : Bool}
  {==}

# the table's head is i's
def HHEAD(+j: Nat, +p: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat, +B: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +hj: {Nat.is_lt(j, B) == True{} : Bool}, +hi: {Nat.is_lt(i, B) == True{} : Bool})
    -> {Tar.hl_head_is(hmap(Con{M.Hl{j, p, l}, t}), U64.U64{0, 1}, U64.from_nat(i)) == Nat.is_eq(j, i) : Bool}:
  %HEQ(j, i, B, eB, hj, hi) : {Tar.hl_head_is(hmap(Con{M.Hl{j, p, l}, t}), U64.U64{0, 1}, U64.from_nat(i)) == _ : Bool}
  {==}

def LOOK.c(c: Bool, +j: Nat, +p: String, +l: Nat, +t: List<&2, M.Hl>, +i: Nat,
    ih: {Tar.hl_look(hmap(t), U64.U64{0, 1}, U64.from_nat(i), Tar.hl_head_is(hmap(t), U64.U64{0, 1}, U64.from_nat(i))) == fnd(M.hfind(t, i)) : Tar.Fnd})
    -> {Tar.hl_look(hmap(Con{M.Hl{j, p, l}, t}), U64.U64{0, 1}, U64.from_nat(i), c) == fnd(Bool.pick(Maybe<&2, String>, c, Some{p}, M.hfind(t, i))) : Tar.Fnd}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

# tar c's lookup finds what the model's hfind finds
def HL_LOOK(hl: List<&2, M.Hl>, +i: Nat, +B: Nat, +U: Nat, +eB: {U64.up(64n, 1n) == B : Nat}, +hok: {hl_ok(hl, B, U) == True{} : Bool}, +hi: {Nat.is_lt(i, B) == True{} : Bool})
    -> {Tar.hl_look(hmap(hl), U64.U64{0, 1}, U64.from_nat(i), Tar.hl_head_is(hmap(hl), U64.U64{0, 1}, U64.from_nat(i))) == fnd(M.hfind(hl, i)) : Tar.Fnd}:
  match hl:
    case Nil{}:
      {==}
    case Con{M.Hl{+j, +p, +l}, +t}:
      +A = Bool.and(Nat.is_lt(j, B), Bool.and(Nat.is_lt(0n, l), Nat.is_lt(l, U)))
      +ha = F1.andl(A, hl_ok(t, B, U), hok)
      +ht = F1.andr(A, hl_ok(t, B, U), hok)
      +hj = F1.andl(Nat.is_lt(j, B), Bool.and(Nat.is_lt(0n, l), Nat.is_lt(l, U)), ha)
      %Equal.sym(Bool, Tar.hl_head_is(hmap(Con{M.Hl{j, p, l}, t}), U64.U64{0, 1}, U64.from_nat(i)), Nat.is_eq(j, i), HHEAD(j, p, l, t, i, B, eB, hj, hi)) : {Tar.hl_look(hmap(Con{M.Hl{j, p, l}, t}), U64.U64{0, 1}, U64.from_nat(i), _) == fnd(M.hfind(Con{M.Hl{j, p, l}, t}, i)) : Tar.Fnd}
      LOOK.c(Nat.is_eq(j, i), j, p, l, t, i, HL_LOOK(t, i, B, U, eB, ht, hi))

def TN2(+m: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(2n+m, U) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(2n+m)) == 2n+m : Nat}:
  Wd.TNFN(2n+m, U, eU, h)

# a count of 2 or more is not at most 1 ...
def LE2(+m: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(2n+m, U) == True{} : Bool}) -> {U32.is_le(U32.from_nat(2n+m), 1) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_le(U32.from_nat(2n+m), 1), Bool.not(Nat.is_lt(U32.to_nat(1), U32.to_nat(U32.from_nat(2n+m)))), Arr.BP.U.le(U32.from_nat(2n+m), 1)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+m)), 2n+m, TN2(m, U, eU, h)) : {Bool.not(Nat.is_lt(U32.to_nat(1), _)) == False{} : Bool}
  {==}

# ... and counts down as the Nat does
def DEC2(+m: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(2n+m, U) == True{} : Bool}) -> {U32.sub(U32.from_nat(2n+m), 1) == U32.from_nat(1n+m) : U32}:
  +a = U32.from_nat(2n+m)
  +t1 = TN2(m, U, eU, h)
  +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(1)), Nat.is_lt(2n+m, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U32.to_nat(a), 2n+m, t1), {==})
  +s = Equal.trans(Nat, U32.to_nat(U32.sub(a, 1)), Nat.sub(U32.to_nat(a), U32.to_nat(1)), 1n+m, Arr.BP.U.sub(a, 1, hlt), Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(a), 2n+m, t1))
  Equal.sym(U32, U32.from_nat(1n+m), U32.sub(a, 1), Nt.hfl(U32.sub(a, 1), 1n+m, s))
