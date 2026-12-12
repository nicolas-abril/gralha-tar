# tar_dies, part 1: a member that fails its check means create_ok is
# False. The model's walk only puts entries in front of its accumulator,
# so if the whole walk's entries all pass (rfit), so do the accumulator's
# at any point (RE, RW, RKS, RR, RRS: imp(rf(after), rf(before))). At
# pm_check the walk is at Va{x <> xs, hl} (CW's equation): x failing
# (xok(x, rtot xs) False) makes the whole walk fail, and create_ok's
# ents_fit is rfit of the whole walk (cr7 EF): DEAD_X.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ./cr4.bend as C4
import ./cr7.bend as C7
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/array.bend as Arr

def rf(v: M.Va) -> Bool:
  C7.rfit(M.va_xs(v))

# implication, by cases on a (Bool.or does not reduce on its first argument)
def imp(a: Bool, +b: Bool) -> Bool:
  match a:
    case False{}:
      True{}
    case True{}:
      b

# imp chains
def IMPT(a: Bool, b: Bool, c: Bool, h1: {imp(a, b) == True{} : Bool}, h2: {imp(b, c) == True{} : Bool}) -> {imp(a, c) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      match b:
        case False{}:
          Arr.C1.Bool.clash.ft({imp(True{}, c) == True{} : Bool}, h1)
        case True{}:
          h2

def REFL(a: Bool) -> {imp(a, a) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

# rfit of one entry more implies rfit of the rest
def AIMP(r: Bool, c: Bool) -> {imp(Bool.and(r, c), r) == True{} : Bool}:
  match r:
    case False{}:
      {==}
    case True{}:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}

def RS(f: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>)
    -> {imp(rf(M.v_seen(f, cd, w, k, m, i, p, nl, xs, hl)), C7.rfit(xs)) == True{} : Bool}:
  match f:
    case None{}:
      AIMP(C7.rfit(xs), C7.xok(M.xe(w, p, k, m), C7.rtot(xs)))
    case Some{q}:
      AIMP(C7.rfit(xs), C7.xok(M.xe(w, p, Fs.ELink{q}, m), C7.rtot(xs)))

def RE(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, +w: Fs.World, acc: M.Va) -> {imp(rf(M.vemit(cd, n, i, p, w, acc)), rf(acc)) == True{} : Bool}:
  match n:
    case Fs.NFree{}:
      REFL(rf(acc))
    case Fs.NDir{+m, +ks}:
      match acc:
        case M.Va{+xs, +hl}:
          AIMP(C7.rfit(xs), C7.xok(M.xe(w, p, Fs.EDir{m}, m), C7.rtot(xs)))
    case Fs.NReg{+m, +data}:
      match acc:
        case M.Va{+xs, +hl}:
          RS(M.hfind(hl, i), cd, w, M.ekind(Fs.NReg{m, data}), M.meta_of(Fs.NReg{m, data}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NSym{+m, +tg}:
      match acc:
        case M.Va{+xs, +hl}:
          RS(M.hfind(hl, i), cd, w, M.ekind(Fs.NSym{m, tg}), M.meta_of(Fs.NSym{m, tg}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NFifo{+m}:
      match acc:
        case M.Va{+xs, +hl}:
          RS(M.hfind(hl, i), cd, w, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NDev{+m, +b, +ma, +mi}:
      match acc:
        case M.Va{+xs, +hl}:
          RS(M.hfind(hl, i), cd, w, M.ekind(Fs.NDev{m, b, ma, mi}), M.meta_of(Fs.NDev{m, b, ma, mi}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)

# the walk below a directory
def RW(f: Nat, kids: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, +acc: M.Va) -> {imp(rf(M.vw(f, kids, cd, w, pre, acc)), rf(acc)) == True{} : Bool}:
  match f:
    case 0n:
      match kids:
        case Nil{}:
          REFL(rf(acc))
        case Con{k, r}:
          REFL(rf(acc))
    case 1n+(+g):
      match kids:
        case Nil{}:
          REFL(rf(acc))
        case Con{kd, +rest}:
          match kd:
            case Fs.Kid{+name, +i}:
              +p = String.append(pre, name)
              +n = M.nget(Fs.nodes(w), i)
              +A = M.vemit(cd, n, i, p, w, acc)
              +V = M.vw(g, M.subkids(n), cd, w, String.append(p, "/"), A)
              IMPT(rf(M.vw(1n+g, rest, cd, w, pre, V)), rf(V), rf(acc), RW(1n+g, rest, cd, w, pre, V),
                IMPT(rf(V), rf(A), rf(acc), RW(g, M.subkids(n), cd, w, String.append(p, "/"), A), RE(cd, n, i, p, w, acc)))

def RKS(mfs: List<&2, C4.Mf>, +w: Fs.World, +acc: M.Va) -> {imp(rf(C4.vks(mfs, w, acc)), rf(acc)) == True{} : Bool}:
  match mfs:
    case Nil{}:
      REFL(rf(acc))
    case Con{mf, +t}:
      match mf:
        case C4.Mf{+pre, +ks, +f}:
          +V = M.vw(f, ks, True{}, w, pre, acc)
          IMPT(rf(C4.vks(t, w, V)), rf(V), rf(acc), RKS(t, w, V), RW(f, ks, True{}, w, pre, acc))

def RR(rv: M.Rv, +cd: Bool, +w: Fs.World, +p: String, +acc: M.Va) -> {imp(rf(M.vroot(rv, cd, w, p, acc)), rf(acc)) == True{} : Bool}:
  match rv:
    case M.VHit{d, nm, +i}:
      +n = M.nget(Fs.nodes(w), i)
      +A = M.vemit(cd, n, i, p, w, acc)
      IMPT(rf(M.vw(M.nlen(Fs.nodes(w)), M.subkids(n), cd, w, String.append(p, "/"), A)), rf(A), rf(acc),
        RW(M.nlen(Fs.nodes(w)), M.subkids(n), cd, w, String.append(p, "/"), A), RE(cd, n, i, p, w, acc))
    case M.VMiss{d, nm}:
      REFL(rf(acc))
    case M.VErr{e}:
      REFL(rf(acc))

def RRS(roots: List<&2, String>, +cd: Bool, +w: Fs.World, +acc: M.Va) -> {imp(rf(M.vroots(roots, cd, w, acc)), rf(acc)) == True{} : Bool}:
  match roots:
    case Nil{}:
      REFL(rf(acc))
    case Con{+b, +t}:
      +A = M.vroot(M.res(w, Fs.cwd(w), b, False{}), cd, w, M.root_path(b), acc)
      IMPT(rf(M.vroots(t, cd, w, A)), rf(A), rf(acc), RRS(t, cd, w, A), RR(M.res(w, Fs.cwd(w), b, False{}), cd, w, M.root_path(b), acc))

# The end
# -------

def IMPF(a: Bool, +b: Bool, +hb: {b == False{} : Bool}, h: {imp(a, b) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), hb)))

def ANDF(a: Bool, +b: Bool, +hb: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      hb

def ANDL(a: Bool, +b: Bool, +ha: {a == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {Bool.and(_, b) == False{} : Bool}
  {==}

# ents_fit of the walk reversed is rfit of the walk
def EFR(xs: List<&2, Fs.Xe>) -> {Wo.ents_fit(List.reverse.go(&2, Fs.Xe, xs, []), U64.zero()) == Bool.and(C7.rfit(xs), True{}) : Bool}:
  C7.EF(xs, [])

# a member x at the walk's point x <> xs failing its check: create_ok False
def DEAD_X(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +x: Fs.Xe, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +ev: {M.vroots(roots, True{}, w, C4.vks(mfs, w, M.Va{x <> xs, hl})) == M.vroots(roots0, True{}, w, M.Va{[], []}) : M.Va},
    +hx: {C7.xok(x, C7.rtot(xs)) == False{} : Bool})
    -> {Wo.create_ok(w, roots0) == False{} : Bool}:
  +F = M.vroots(roots0, True{}, w, M.Va{[], []})
  +A = C4.vks(mfs, w, M.Va{x <> xs, hl})
  +h1 = IMPT(rf(M.vroots(roots, True{}, w, A)), rf(A), rf(M.Va{x <> xs, hl}), RRS(roots, True{}, w, A), RKS(mfs, w, M.Va{x <> xs, hl}))
  +h0 = ANDF(C7.rfit(xs), C7.xok(x, C7.rtot(xs)), hx)
  +h2 = IMPF(rf(M.vroots(roots, True{}, w, A)), rf(M.Va{x <> xs, hl}), h0, h1)
  +h3 = Equal.trans(Bool, rf(F), rf(M.vroots(roots, True{}, w, A)), False{}, Equal.cong(M.Va, Bool, v => rf(v), F, M.vroots(roots, True{}, w, A), Equal.sym(M.Va, M.vroots(roots, True{}, w, A), F, ev)), h2)
  +h4 = Equal.trans(Bool, Wo.ents_fit(List.reverse.go(&2, Fs.Xe, M.va_xs(F), []), U64.zero()), Bool.and(C7.rfit(M.va_xs(F)), True{}), False{}, EFR(M.va_xs(F)), ANDL(C7.rfit(M.va_xs(F)), True{}, h3))
  ANDF(Wo.roots_hit(w, roots0), Wo.ents_fit(M.entries(w, roots0), U64.zero()), h4)
