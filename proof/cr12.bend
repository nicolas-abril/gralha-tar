# tar_check, part 6: tar c's opens fit the machine's word. The model's
# walk only adds entries (VE_LE, VW_LE, VKS_LE, VR_LE, VRS_LE: the
# accumulator's entries are no more than the walk's), a node not free
# adds one (VE_LT), and the whole walk has length(entries) < U entries
# (small). With cr7's count (descriptors <= entries so far) a pending
# member's open gets a descriptor n with n + 1 < U (OPEN_FITS), which the
# adapter answers as the model does (FITS: fd_fits(n)).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./cr4.bend as C4
import ./cr5.bend as C5
import ./fsm11.bend as F11
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/array.bend as Arr

# a walk accumulator's entry count
def ln(v: M.Va) -> Nat:
  List.length(&2, Fs.Xe, M.va_xs(v))

def VS_LT(f: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>)
    -> {Nat.is_lt(List.length(&2, Fs.Xe, xs), ln(M.v_seen(f, cd, w, k, m, i, p, nl, xs, hl))) == True{} : Bool}:
  match f:
    case None{}:
      Nt.lt.self(List.length(&2, Fs.Xe, xs))
    case Some{q}:
      Nt.lt.self(List.length(&2, Fs.Xe, xs))

# a node not free: one entry more
def VE_LT(n: Fs.Node, +cd: Bool, +i: Nat, +p: String, +w: Fs.World, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +hf: {M.is_free(n) == False{} : Bool})
    -> {Nat.is_lt(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, n, i, p, w, M.Va{xs, hl}))) == True{} : Bool}:
  match n:
    case Fs.NReg{+m, +data}:
      VS_LT(M.hfind(hl, i), cd, w, M.ekind(Fs.NReg{m, data}), M.meta_of(Fs.NReg{m, data}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NDir{+m, +ks}:
      Nt.lt.self(List.length(&2, Fs.Xe, xs))
    case Fs.NSym{+m, +tg}:
      VS_LT(M.hfind(hl, i), cd, w, M.ekind(Fs.NSym{m, tg}), M.meta_of(Fs.NSym{m, tg}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NFifo{+m}:
      VS_LT(M.hfind(hl, i), cd, w, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NDev{+m, +b, +ma, +mi}:
      VS_LT(M.hfind(hl, i), cd, w, M.ekind(Fs.NDev{m, b, ma, mi}), M.meta_of(Fs.NDev{m, b, ma, mi}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NFree{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, Fs.NFree{}, i, p, w, M.Va{xs, hl}))) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hf))

def VE_LE(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va) -> {Nat.is_lt(ln(acc), 1n+ln(M.vemit(cd, n, i, p, w, acc))) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      Nt.le.refl(ln(acc))
    case Fs.NReg{+m, +data}:
      match acc:
        case M.Va{+xs, +hl}:
          Nt.lt.le1(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, Fs.NReg{m, data}, i, p, w, M.Va{xs, hl})), VE_LT(Fs.NReg{m, data}, cd, i, p, w, xs, hl, {==}))
    case Fs.NDir{+m, +ks}:
      match acc:
        case M.Va{+xs, +hl}:
          Nt.lt.le1(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, Fs.NDir{m, ks}, i, p, w, M.Va{xs, hl})), VE_LT(Fs.NDir{m, ks}, cd, i, p, w, xs, hl, {==}))
    case Fs.NSym{+m, +tg}:
      match acc:
        case M.Va{+xs, +hl}:
          Nt.lt.le1(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, Fs.NSym{m, tg}, i, p, w, M.Va{xs, hl})), VE_LT(Fs.NSym{m, tg}, cd, i, p, w, xs, hl, {==}))
    case Fs.NFifo{+m}:
      match acc:
        case M.Va{+xs, +hl}:
          Nt.lt.le1(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, Fs.NFifo{m}, i, p, w, M.Va{xs, hl})), VE_LT(Fs.NFifo{m}, cd, i, p, w, xs, hl, {==}))
    case Fs.NDev{+m, +b, +ma, +mi}:
      match acc:
        case M.Va{+xs, +hl}:
          Nt.lt.le1(List.length(&2, Fs.Xe, xs), ln(M.vemit(cd, Fs.NDev{m, b, ma, mi}, i, p, w, M.Va{xs, hl})), VE_LT(Fs.NDev{m, b, ma, mi}, cd, i, p, w, xs, hl, {==}))

# the walk below a directory only adds
def VW_LE(f: Nat, kids: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {Nat.is_lt(ln(acc), 1n+ln(M.vw(f, kids, cd, w, pre, acc))) == True{} : Bool}:
  match f:
    case 0n:
      match kids:
        case Nil{}:
          Nt.le.refl(ln(acc))
        case Con{k, r}:
          Nt.le.refl(ln(acc))
    case 1n+(+g):
      match kids:
        case Nil{}:
          Nt.le.refl(ln(acc))
        case Con{kd, +rest}:
          match kd:
            case Fs.Kid{+name, +i}:
              +p = String.append(pre, name)
              +n = M.nget(Fs.nodes(w), i)
              +A = M.vemit(cd, n, i, p, w, acc)
              +V = M.vw(g, M.subkids(n), cd, w, String.append(p, "/"), A)
              Nt.le.trans(ln(acc), ln(A), ln(M.vw(1n+g, rest, cd, w, pre, V)), VE_LE(cd, n, i, p, w, acc),
                Nt.le.trans(ln(A), ln(V), ln(M.vw(1n+g, rest, cd, w, pre, V)), VW_LE(g, M.subkids(n), cd, w, String.append(p, "/"), A), VW_LE(1n+g, rest, cd, w, pre, V)))

def VKS_LE(mfs: List<&2, C4.Mf>, +w: Fs.World, +acc: M.Va) -> {Nat.is_lt(ln(acc), 1n+ln(C4.vks(mfs, w, acc))) == True{} : Bool}:
  match mfs:
    case Nil{}:
      Nt.le.refl(ln(acc))
    case Con{mf, +t}:
      match mf:
        case C4.Mf{+pre, +ks, +f}:
          +V = M.vw(f, ks, True{}, w, pre, acc)
          Nt.le.trans(ln(acc), ln(V), ln(C4.vks(t, w, V)), VW_LE(f, ks, True{}, w, pre, acc), VKS_LE(t, w, V))

def VR_LE(rv: M.Rv, +cd: Bool, +w: Fs.World, +p: String, +acc: M.Va) -> {Nat.is_lt(ln(acc), 1n+ln(M.vroot(rv, cd, w, p, acc))) == True{} : Bool}:
  match rv:
    case M.VHit{d, nm, +i}:
      +n = M.nget(Fs.nodes(w), i)
      +A = M.vemit(cd, n, i, p, w, acc)
      Nt.le.trans(ln(acc), ln(A), ln(M.vw(M.nlen(Fs.nodes(w)), M.subkids(n), cd, w, String.append(p, "/"), A)), VE_LE(cd, n, i, p, w, acc),
        VW_LE(M.nlen(Fs.nodes(w)), M.subkids(n), cd, w, String.append(p, "/"), A))
    case M.VMiss{d, nm}:
      Nt.le.refl(ln(acc))
    case M.VErr{e}:
      Nt.le.refl(ln(acc))

def VRS_LE(roots: List<&2, String>, +cd: Bool, +w: Fs.World, +acc: M.Va) -> {Nat.is_lt(ln(acc), 1n+ln(M.vroots(roots, cd, w, acc))) == True{} : Bool}:
  match roots:
    case Nil{}:
      Nt.le.refl(ln(acc))
    case Con{+b, +t}:
      +A = M.vroot(M.res(w, Fs.cwd(w), b, False{}), cd, w, M.root_path(b), acc)
      Nt.le.trans(ln(acc), ln(A), ln(M.vroots(t, cd, w, A)), VR_LE(M.res(w, Fs.cwd(w), b, False{}), cd, w, M.root_path(b), acc), VRS_LE(t, cd, w, A))

# A list's length, reversed
# ------------------------

def lp(xs: List<&2, Fs.Xe>, +n: Nat) -> Nat:
  match xs:
    case Nil{}:
      n
    case Con{h, t}:
      lp(t, 1n+n)

def LPS(xs: List<&2, Fs.Xe>, +n: Nat) -> {lp(xs, 1n+n) == 1n+lp(xs, n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      LPS(t, 1n+n)

def LRG(xs: List<&2, Fs.Xe>, +acc: List<&2, Fs.Xe>) -> {List.length(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, xs, acc)) == lp(xs, List.length(&2, Fs.Xe, acc)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      LRG(t, h <> acc)

def LLP(xs: List<&2, Fs.Xe>) -> {List.length(&2, Fs.Xe, xs) == lp(xs, 0n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, +t}:
      Equal.trans(Nat, 1n+List.length(&2, Fs.Xe, t), 1n+lp(t, 0n), lp(t, 1n), Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Fs.Xe, t), lp(t, 0n), LLP(t)), Equal.sym(Nat, lp(t, 1n), 1n+lp(t, 0n), LPS(t, 0n)))

def LREV(+xs: List<&2, Fs.Xe>) -> {List.length(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs)) == List.length(&2, Fs.Xe, xs) : Nat}:
  Equal.trans(Nat, List.length(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs)), lp(xs, 0n), List.length(&2, Fs.Xe, xs), LRG(xs, []), Equal.sym(Nat, List.length(&2, Fs.Xe, xs), lp(xs, 0n), LLP(xs)))

# Opens fit
# ---------

# a member pending (its entry in va), the scan's descriptors no more than
# the entries before it: its open's descriptor n has n + 1 < U
def OPEN_FITS(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va, +xs: List<&2, Fs.Xe>, +fds: List<&2, M.Fd>,
    +ev: {M.vroots(roots, True{}, w, C4.vks(mfs, w, va)) == M.vroots(roots0, True{}, w, M.Va{[], []}) : M.Va},
    +hsm: {Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool},
    +hx: {Nat.is_lt(List.length(&2, Fs.Xe, xs), ln(va)) == True{} : Bool},
    +hd: {Nat.is_lt(M.flen(fds), 1n+List.length(&2, Fs.Xe, xs)) == True{} : Bool})
    -> {Nat.is_lt(1n+M.flen(fds), U) == True{} : Bool}:
  +F = M.vroots(roots0, True{}, w, M.Va{[], []})
  +K = C4.vks(mfs, w, va)
  +h1 = Nt.le.trans(ln(va), ln(K), ln(M.vroots(roots, True{}, w, K)), VKS_LE(mfs, w, va), VRS_LE(roots, True{}, w, K))
  +h2 = Nt.le.rwb(ln(va), ln(M.vroots(roots, True{}, w, K)), ln(F), Equal.cong(M.Va, Nat, z => ln(z), M.vroots(roots, True{}, w, K), F, ev), h1)
  +h3 = Nt.lt.rw(ln(F), List.length(&2, Fs.Xe, M.entries(w, roots0)), U, Equal.sym(Nat, List.length(&2, Fs.Xe, M.entries(w, roots0)), ln(F), LREV(M.va_xs(F))), hsm)
  +h4 = Nt.le.lt(ln(va), ln(F), U, h2, h3)
  +h5 = Nt.le.lt(M.flen(fds), List.length(&2, Fs.Xe, xs), ln(va), hd, hx)
  Nt.lt.st(M.flen(fds), ln(va), U, h5, h4)

# the adapter lets such a descriptor through
def FITS(+n: Nat, +U: Nat, +eU: {U64.up(32n, 1n) == U : Nat}, +h: {Nat.is_lt(1n+n, U) == True{} : Bool}) -> {Tar.fd_fits(n) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(n), 4294967295), False{}, C5.NE_CWD(n, U, eU, h)) : {Bool.and(Bool.not(_), Nat.is_eq(U32.to_nat(U32.from_nat(n)), n)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, C5.TN(n, U, eU, h)) : {Bool.and(Bool.not(False{}), Nat.is_eq(_, n)) == True{} : Bool}
  F11.NEQ_R(n)
