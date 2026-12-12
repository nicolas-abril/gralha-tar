# tar_dies, part 3: a member's data reads are answered in full. While the
# stream is at a member's data (cr8's DRF: its descriptor open on a
# regular file whose data is size bytes long, at <= size), a fill's read
# of take = clamp(size - at, room) bytes from at gets take bytes back
# (DREAD's second half), and the stream after it is the padding or the
# data from at + take (DI again). A member's head (DRZ) becomes its data
# from 0 or the next member (DCA).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./cr8.bend as C8
import ./cr5.bend as C5
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ../small.bend as Sm
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/packed.bend as Pk

# Nat facts
# ---------

def NLE(a: Nat, b: Nat, h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, Equal.sym(Bool, Nat.is_lt(0n, 1n+p), False{}, h))
    case 1n+p, 1n+q:
      NLE(p, q, h)

def NLT(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a, b:
    case 0n, b:
      Pk.lt0(b)
    case 1n+p, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n+p) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, Pk.lt0(p)), h))
    case 1n+p, 1n+q:
      NLT(p, q, h)

def LEADD(a: Nat, +k: Nat, +x: Nat, h: {Nat.is_lt(k, 1n+x) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, k), 1n+Nat.add(a, x)) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      LEADD(p, k, x, h)

def ADDSUB(m: Nat, n: Nat, +h: {Nat.is_lt(m, 1n+n) == True{} : Bool}) -> {Nat.add(m, Nat.sub(n, m)) == n : Nat}:
  match m, n:
    case 0n, 0n:
      {==}
    case 0n, 1n+k:
      {==}
    case 1n+q, 0n:
      Arr.C1.Bool.clash.ft({Nat.add(1n+q, Nat.sub(0n, 1n+q)) == 0n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Pk.lt0(q)), h))
    case 1n+q, 1n+k:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, Nat.sub(k, q)), k, ADDSUB(q, k, h))

def MINL(a: Nat, +b: Nat) -> {Nat.is_lt(Nat.min(a, b), 1n+a) == True{} : Bool}:
  match a, b:
    case 0n, b:
      {==}
    case 1n+ap, 0n:
      {==}
    case 1n+ap, 1n+bp:
      MINL(ap, bp)

def TK(X: List<&2, U32>, k: Nat, h: {Nat.is_lt(k, 1n+Pk.lenn(X)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, X, k)) == k : Nat}:
  match X, k:
    case Nil{}, 0n:
      {==}
    case Nil{}, 1n+q:
      Arr.C1.Bool.clash.ft({0n == 1n+q : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Pk.lt0(q)), h))
    case Con{x, tl}, 0n:
      {==}
    case Con{x, tl}, 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(List.take(&2, U32, tl, q)), q, TK(tl, q, h))

def TDK(X: List<&2, U32>, o: Nat, k: Nat, h: {Nat.is_lt(k, 1n+Nat.sub(Pk.lenn(X), o)) == True{} : Bool}) -> {Pk.lenn(List.take(&2, U32, List.drop(&2, U32, X, o), k)) == k : Nat}:
  match X, o:
    case Nil{}, o:
      TK([], k, h)
    case Con{x, tl}, 0n:
      TK(Con{x, tl}, k, h)
    case Con{x, tl}, 1n+p:
      TDK(tl, p, k, h)

# llen counts from a without wrapping
def LLV(xs: List<&2, U32>, +a: U32, +U: Nat, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(a), Pk.lenn(xs)), U) == True{} : Bool}) -> {U32.to_nat(Tar.llen(xs, a)) == Nat.add(U32.to_nat(a), Pk.lenn(xs)) : Nat}:
  match xs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), Arr.C4.Nat.add_zero(U32.to_nat(a)))
    case Con{h, +t}:
      +n = U32.to_nat(a)
      +m = Pk.lenn(t)
      +es = Arr.C4.Nat.add_succ(n, m)
      +hb2 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(n, m), U), Nat.is_lt(Nat.add(n, 1n+m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)), hb)
      +h0 = Nt.lt.sub2(n, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es, Nt.le.addr(n, m))
      +hU = Equal.trans(Bool, Nat.is_lt(1n+n, Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+n, U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+n, z), Arr.C4.Nat.up(32n, 1n), U, eU), Nt.lt.st(n, Nat.add(n, 1n+m), U, h0, hb))
      +e1 = Nt.succ.gen(a, n, {==}, hU)
      +hb3 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((a + 1 : U32)), m), U), Nat.is_lt(1n+Nat.add(n, m), U), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, m), U), U32.to_nat((a + 1 : U32)), 1n+n, e1), hb2)
      Equal.trans(Nat, U32.to_nat(Tar.llen(t, (a + 1 : U32))), Nat.add(U32.to_nat((a + 1 : U32)), m), Nat.add(n, 1n+m), LLV(t, (a + 1 : U32), U, eU, hb3),
        Equal.trans(Nat, Nat.add(U32.to_nat((a + 1 : U32)), m), 1n+Nat.add(n, m), Nat.add(n, 1n+m), Equal.cong(Nat, Nat, z => Nat.add(z, m), U32.to_nat((a + 1 : U32)), 1n+n, e1), Equal.sym(Nat, Nat.add(n, 1n+m), 1n+Nat.add(n, m), es)))

def CLAMP(x: U64.U64, +room: U32) -> {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}:
  match x:
    case U64.U64{+h, +l}:
      UP.CLz(h, l, room, U32.is_zero(h), {==})

# The reads
# ---------

# k bytes from off of a list with at least off + k: llen counts k
def LLK(+X: List<&2, U32>, +off: Nat, +k: U32, +h: {Nat.is_lt(U32.to_nat(k), 1n+Nat.sub(Pk.lenn(X), off)) == True{} : Bool})
    -> {Tar.llen(List.take(&2, U32, List.drop(&2, U32, X, off), U32.to_nat(k)), 0) == k : U32}:
  +K = U32.to_nat(k)
  +eL = TDK(X, off, K, h)
  +L = List.take(&2, U32, List.drop(&2, U32, X, off), K)
  +hb = Nt.lt.rw(Nat.add(U32.to_nat(0), Pk.lenn(L)), K, Arr.C4.Nat.up(32n, 1n), eL, Nt.u.val(k))
  Nt.uinj(Tar.llen(L, 0), k, Equal.trans(Nat, U32.to_nat(Tar.llen(L, 0)), Nat.add(U32.to_nat(0), Pk.lenn(L)), K, LLV(L, 0, Arr.C4.Nat.up(32n, 1n), {==}, hb), eL))

# the model's pread on a descriptor open on a regular file: its data
def PRD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: Nat, +i: Nat, +m: Fs.Meta, +data: List<&2, U32>, +off: Nat, +n: Nat,
    +hf: {M.fget(fds, fd) == M.FdOpen{i, False{}, 0n} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node})
    -> {M.pread(M.Ps{w, fds}, fd, off, n) == List.take(&2, U32, List.drop(&2, U32, data, off), n) : List<&2, U32>}:
  %Equal.sym(M.Fd, M.fget(fds, fd), M.FdOpen{i, False{}, 0n}, hf) : {M.pr_fd(_, M.Ps{w, fds}, off, n) == List.take(&2, U32, List.drop(&2, U32, data, off), n) : List<&2, U32>}
  %Equal.sym(Fs.Node, M.nget(Fs.nodes(w), i), Fs.NReg{m, data}, hn) : {List.take(&2, U32, List.drop(&2, U32, M.data_of(_), off), n) == List.take(&2, U32, List.drop(&2, U32, data, off), n) : List<&2, U32>}
  {==}

# the stream after a read: the padding, or the data from at + take
def DNX(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, +x: U32, d: C8.DRF(w, fds, fd, size, at))
    -> C8.DI(w, fds, Bool.pick(Tar.Cs, c, Tar.CsPad{x}, Tar.CsData{fd, size, at, path})):
  match c:
    case True{}:
      Unit{}
    case False{}:
      d

# a fill's read of a member's data
def DREAD(+w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +at: U64.U64, +path: String, +room: U32, d: C8.DRF(w, fds, fd, size, at))
    -> Sigma<&1, &1, C8.DI(w, fds, Bool.pick(Tar.Cs, U64.eq(U64.add_u32(at, U64.clamp(U64.sub(size, at), room)), size), Tar.CsPad{Ustar.padding(size)}, Tar.CsData{fd, size, U64.add_u32(at, U64.clamp(U64.sub(size, at), room)), path})), _ =>
       {Tar.llen(M.pread(M.Ps{w, fds}, U32.to_nat(fd), U64.to_nat(at), U32.to_nat(U64.clamp(U64.sub(size, at), room))), 0) == U64.clamp(U64.sub(size, at), room) : U32}>:
  match d:
    case (+i, d1):
      match d1:
        case (+m, d2):
          match d2:
            case (+data, d3):
              match d3:
                case (+hf, d4):
                  match d4:
                    case (+hn, d5):
                      match d5:
                        case (+hs, +hle):
                          +S = U64.to_nat(size)
                          +A = U64.to_nat(at)
                          +tk = U64.clamp(U64.sub(size, at), room)
                          +K = U32.to_nat(tk)
                          +eS = UP.SUB(size, at, hle)
                          +eK = Equal.trans(Nat, K, Nat.min(U64.to_nat(U64.sub(size, at)), U32.to_nat(room)), Nat.min(Nat.sub(S, A), U32.to_nat(room)), CLAMP(U64.sub(size, at), room),
                            Equal.cong(Nat, Nat, z => Nat.min(z, U32.to_nat(room)), U64.to_nat(U64.sub(size, at)), Nat.sub(S, A), eS))
                          +hK = Nt.le.rw(K, Nat.min(Nat.sub(S, A), U32.to_nat(room)), Nat.sub(S, A), eK, MINL(Nat.sub(S, A), U32.to_nat(room)))
                          +hKd = Nt.le.rwb(K, Nat.sub(S, A), Nat.sub(Pk.lenn(data), A), Equal.cong(Nat, Nat, z => Nat.sub(z, A), S, Pk.lenn(data), hs), hK)
                          +er = PRD(w, fds, U32.to_nat(fd), i, m, data, A, K, hf, hn)
                          +ell = Equal.trans(U32, Tar.llen(M.pread(M.Ps{w, fds}, U32.to_nat(fd), A, K), 0), Tar.llen(List.take(&2, U32, List.drop(&2, U32, data, A), K), 0), tk,
                            Equal.cong(List<&2, U32>, U32, z => Tar.llen(z, 0), M.pread(M.Ps{w, fds}, U32.to_nat(fd), A, K), List.take(&2, U32, List.drop(&2, U32, data, A), K), er), LLK(data, A, tk, hKd))
                          +hAS = NLE(A, S, hle)
                          +hAK = Equal.trans(Bool, Nat.is_lt(Nat.add(A, K), 1n+S), Nat.is_lt(Nat.add(A, K), 1n+Nat.add(A, Nat.sub(S, A))), True{},
                            Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A, K), 1n+z), S, Nat.add(A, Nat.sub(S, A)), Equal.sym(Nat, Nat.add(A, Nat.sub(S, A)), S, ADDSUB(A, S, hAS))), LEADD(A, K, Nat.sub(S, A), hK))
                          +h64 = Nt.le.lt(Nat.add(A, K), S, U64.up(64n, 1n), hAK, UP.VAL(size))
                          +eN = UP.ADDU32FIT(at, tk, h64)
                          +hle2 = Equal.trans(Bool, Nat.is_lt(S, U64.to_nat(U64.add_u32(at, tk))), Nat.is_lt(S, Nat.add(A, K)), False{},
                            Equal.cong(Nat, Bool, z => Nat.is_lt(S, z), U64.to_nat(U64.add_u32(at, tk)), Nat.add(A, K), eN), NLT(Nat.add(A, K), S, hAK))
                          (DNX(U64.eq(U64.add_u32(at, tk), size), w, fds, fd, size, U64.add_u32(at, tk), path, Ustar.padding(size), (i, (m, (data, (hf, (hn, (hs, hle2))))))), ell)

# a member's head: its data from 0, or (none) the next member
def DPZ(c: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +fd: U32, +size: U64.U64, +path: String, +hc: {U64.is_zero(size) == c : Bool}, d: C8.DRZ(w, fds, fd, size))
    -> C8.DI(w, fds, Bool.pick(Tar.Cs, c, Tar.CsNext{}, Tar.CsData{fd, size, U64.zero(), path})):
  match c:
    case True{}:
      Unit{}
    case False{}:
      match d:
        case Inl{e}:
          Arr.C1.Bool.clash.ft(C8.DRF(w, fds, fd, size, U64.zero()), Equal.trans(Bool, False{}, U64.is_zero(size), True{}, Equal.sym(Bool, U64.is_zero(size), False{}, hc), e))
        case Inr{f}:
          f

def DCA(fits: Bool, +w: Fs.World, +fds: List<&2, M.Fd>, +h: String, +len: U32, +fd: U32, +size: U64.U64, +path: String, d: C8.DRZ(w, fds, fd, size))
    -> C8.DI(w, fds, Tar.cs_after(fits, h, len, fd, size, path)):
  match fits:
    case False{}:
      d
    case True{}:
      DPZ(U64.is_zero(size), w, fds, fd, size, path, {==}, d)

# A regular file's descriptor, new
# --------------------------------

def LL(xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(t), List.length(&2, U32, t), LL(t))

def is_reg(n: Fs.Node) -> Bool:
  match n:
    case Fs.NReg{m, d}:
      True{}
    case _:
      False{}

# a regular file of a world with sz_ok is shorter than B
def SZN(ns: List<&2, Fs.Node>, i: Nat, +B: Nat, +m: Fs.Meta, +d: List<&2, U32>, +h: {Sm.sz_ok(ns, B) == True{} : Bool}, +hn: {M.nget(ns, i) == Fs.NReg{m, d} : Fs.Node})
    -> {Nat.is_lt(List.length(&2, U32, d), B) == True{} : Bool}:
  match ns, i:
    case Nil{}, i:
      Arr.C1.Bool.clash.ft({Nat.is_lt(List.length(&2, U32, d), B) == True{} : Bool}, Equal.cong(Fs.Node, Bool, z => is_reg(z), Fs.NFree{}, Fs.NReg{m, d}, hn))
    case Con{+x, +t}, 0n:
      Equal.trans(Bool, Nat.is_lt(List.length(&2, U32, d), B), Sm.sz_node(x, B), True{}, Equal.cong(Fs.Node, Bool, z => Sm.sz_node(z, B), Fs.NReg{m, d}, x, Equal.sym(Fs.Node, x, Fs.NReg{m, d}, hn)),
        F1.andl(Sm.sz_node(x, B), Sm.sz_ok(t, B), h))
    case Con{+x, +t}, 1n+p:
      SZN(t, p, B, m, d, F1.andr(Sm.sz_node(x, B), Sm.sz_ok(t, B), h), hn)

# any size is at least 0 (s kept a variable: to_nat of a closed U64 is huge)
def LT0Z(+s: U64.U64) -> {Nat.is_lt(U64.to_nat(s), U64.to_nat(U64.zero())) == False{} : Bool}:
  Pk.lt0(U64.to_nat(s))

# a regular file just opened (descriptor flen fds1)
def ENT(+fds1: List<&2, M.Fd>, +fd: U32, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hU: {Nat.is_lt(1n+M.flen(fds1), U) == True{} : Bool}, +hfd: {fd == U32.from_nat(M.flen(fds1)) : U32}) -> {U32.to_nat(fd) == M.flen(fds1) : Nat}:
  Equal.trans(Nat, U32.to_nat(fd), U32.to_nat(U32.from_nat(M.flen(fds1))), M.flen(fds1), Equal.cong(U32, Nat, z => U32.to_nat(z), fd, U32.from_nat(M.flen(fds1)), hfd), C5.TN(M.flen(fds1), U, eU, hU))

def HFX(+fds1: List<&2, M.Fd>, +i: Nat, +fd: U32, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +hU: {Nat.is_lt(1n+M.flen(fds1), U) == True{} : Bool}, +hfd: {fd == U32.from_nat(M.flen(fds1)) : U32})
    -> {M.fget(M.fadd(fds1, M.FdOpen{i, False{}, 0n}), U32.to_nat(fd)) == M.FdOpen{i, False{}, 0n} : M.Fd}:
  %Equal.sym(Nat, U32.to_nat(fd), M.flen(fds1), ENT(fds1, fd, U, eU, hU, hfd)) : {M.fget(M.fadd(fds1, M.FdOpen{i, False{}, 0n}), _) == M.FdOpen{i, False{}, 0n} : M.Fd}
  F3.FGA_EQ(fds1, M.FdOpen{i, False{}, 0n})

# its data's DRF, any size s of the data's length
def DRKg(+w: Fs.World, +fds: List<&2, M.Fd>, +i: Nat, +m: Fs.Meta, +data: List<&2, U32>, +fd: U32, +s: U64.U64,
    +hf: {M.fget(fds, U32.to_nat(fd)) == M.FdOpen{i, False{}, 0n} : M.Fd}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, +hs: {U64.to_nat(s) == Pk.lenn(data) : Nat})
    -> C8.DRF(w, fds, fd, s, U64.zero()):
  (i, (m, (data, (hf, (hn, (hs, Pk.lt0(U64.to_nat(s))))))))

# the size's length: the data's (below 2^64: sz_ok)
def SZL(+w: Fs.World, +i: Nat, +m: Fs.Meta, +data: List<&2, U32>, +B64: Nat, +eB: {U64.up(64n, 1n) == B64 : Nat}, +hn: {M.nget(Fs.nodes(w), i) == Fs.NReg{m, data} : Fs.Node}, +hsz: {Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool})
    -> {U64.to_nat(U64.from_nat(List.length(&2, U32, data))) == Pk.lenn(data) : Nat}:
  +L = List.length(&2, U32, data)
  +hl = Equal.trans(Bool, Nat.is_lt(L, U64.up(64n, 1n)), Nat.is_lt(L, B64), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(L, z), U64.up(64n, 1n), B64, eB), SZN(Fs.nodes(w), i, B64, m, data, hsz, hn))
  Equal.trans(Nat, U64.to_nat(U64.from_nat(L)), L, Pk.lenn(data), UP.FROMNAT(L, hl), Equal.sym(Nat, Pk.lenn(data), L, LL(data)))

# no data: a size of 0 either way
def DZ0(c: Bool) -> {U64.is_zero(Bool.pick(U64.U64, c, U64.from_nat(0n), U64.zero())) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}
