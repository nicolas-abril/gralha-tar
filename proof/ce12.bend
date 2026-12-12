# tar_entries: the model walk only prepends (for ce9's TIE). EXT(v, xs):
# v's entries are some pre ++ xs. vemit (PEM), efold (PEF), vw (PVW, by
# fsl1's VW_EV), the frames' walk vks (PVKS), vroots (PVR, by VROOTS_EV).
# SUFJ: J's walk conjunct (cr7 CW's first: the walk from (roots, mfs) at
# Va{xs, hl} is the whole walk) makes xs a suffix of the whole list F.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsl1.bend as L1
import ./cr4.bend as C4

def EXT(+v: M.Va, +xs: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, List<&2, Fs.Xe>, pre => {M.va_xs(v) == List.append(&2, Fs.Xe, pre, xs) : List<&2, Fs.Xe>}>

def APA(a: List<&2, Fs.Xe>, +b: List<&2, Fs.Xe>, +c: List<&2, Fs.Xe>) -> {List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, a, b), c) == List.append(&2, Fs.Xe, a, List.append(&2, Fs.Xe, b, c)) : List<&2, Fs.Xe>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, Fs.Xe>, List<&2, Fs.Xe>, z => Con{h, z}, List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, t, b), c), List.append(&2, Fs.Xe, t, List.append(&2, Fs.Xe, b, c)), APA(t, b, c))

def ETR(+v1: M.Va, +v2: M.Va, +xs: List<&2, Fs.Xe>, e1: EXT(v1, xs), e2: EXT(v2, M.va_xs(v1))) -> EXT(v2, xs):
  match e1:
    case (+p1, +h1):
      match e2:
        case (+p2, +h2):
          -L = List<&2, Fs.Xe>
          (List.append(&2, Fs.Xe, p2, p1), Equal.trans(L, M.va_xs(v2), List.append(&2, Fs.Xe, p2, M.va_xs(v1)), List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, p2, p1), xs), h2,
            Equal.trans(L, List.append(&2, Fs.Xe, p2, M.va_xs(v1)), List.append(&2, Fs.Xe, p2, List.append(&2, Fs.Xe, p1, xs)), List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, p2, p1), xs),
              Equal.cong(L, L, z => List.append(&2, Fs.Xe, p2, z), M.va_xs(v1), List.append(&2, Fs.Xe, p1, xs), h1),
              Equal.sym(L, List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, p2, p1), xs), List.append(&2, Fs.Xe, p2, List.append(&2, Fs.Xe, p1, xs)), APA(p2, p1, xs)))))

def PSEEN(f: Maybe<&2, String>, +cd: Bool, +w: Fs.World, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>)
    -> EXT(M.v_seen(f, cd, w, k, m, i, p, nl, xs, hl), xs):
  match f:
    case None{}:
      ([M.xe(w, p, k, m)], {==})
    case Some{+q}:
      ([M.xe(w, p, Fs.ELink{q}, m)], {==})

def PEM(+n: Fs.Node, +cd: Bool, +i: Nat, +p: String, +w: Fs.World, +v: M.Va) -> EXT(M.vemit(cd, n, i, p, w, v), M.va_xs(v)):
  match n:
    case Fs.NDir{+m, +ks}:
      match v:
        case M.Va{+xs, +hl}:
          ([M.xe(w, p, Fs.EDir{m}, m)], {==})
    case Fs.NFree{}:
      match v:
        case M.Va{+xs, +hl}:
          ([], {==})
    case Fs.NReg{+m, +data}:
      match v:
        case M.Va{+xs, +hl}:
          PSEEN(M.hfind(hl, i), cd, w, M.ekind(Fs.NReg{m, data}), M.meta_of(Fs.NReg{m, data}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NSym{+m, +tg}:
      match v:
        case M.Va{+xs, +hl}:
          PSEEN(M.hfind(hl, i), cd, w, M.ekind(Fs.NSym{m, tg}), M.meta_of(Fs.NSym{m, tg}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NFifo{+m}:
      match v:
        case M.Va{+xs, +hl}:
          PSEEN(M.hfind(hl, i), cd, w, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)
    case Fs.NDev{+m, +bk, +x, +y}:
      match v:
        case M.Va{+xs, +hl}:
          PSEEN(M.hfind(hl, i), cd, w, M.ekind(Fs.NDev{m, bk, x, y}), M.meta_of(Fs.NDev{m, bk, x, y}), i, p, M.nlink(Fs.nodes(w), i), xs, hl)

def PEF(es: List<&2, L1.Ev>, +cd: Bool, +w: Fs.World, +v: M.Va) -> EXT(L1.efold(cd, w, es, v), M.va_xs(v)):
  match es:
    case Nil{}:
      ([], {==})
    case Con{L1.Ev{+i, +p}, +t}:
      +v1 = M.vemit(cd, M.nget(Fs.nodes(w), i), i, p, w, v)
      ETR(v1, L1.efold(cd, w, t, v1), M.va_xs(v), PEM(M.nget(Fs.nodes(w), i), cd, i, p, w, v), PEF(t, cd, w, v1))

def PVW(+fuel: Nat, +kids: List<&2, Fs.Kid>, +cd: Bool, +w: Fs.World, +pre: String, +v: M.Va) -> EXT(M.vw(fuel, kids, cd, w, pre, v), M.va_xs(v)):
  %Equal.sym(M.Va, M.vw(fuel, kids, cd, w, pre, v), L1.efold(cd, w, L1.evs(fuel, kids, w, pre), v), L1.VW_EV(fuel, kids, cd, w, pre, v)) : EXT(_, M.va_xs(v))
  PEF(L1.evs(fuel, kids, w, pre), cd, w, v)

def PVKS(mfs: List<&2, C4.Mf>, +w: Fs.World, +v: M.Va) -> EXT(C4.vks(mfs, w, v), M.va_xs(v)):
  match mfs:
    case Nil{}:
      ([], {==})
    case Con{C4.Mf{+pre, +ks, +f}, +t}:
      +v1 = M.vw(f, ks, True{}, w, pre, v)
      ETR(v1, C4.vks(t, w, v1), M.va_xs(v), PVW(f, ks, True{}, w, pre, v), PVKS(t, w, v1))

def PVR(+roots: List<&2, String>, +cd: Bool, +w: Fs.World, +v: M.Va) -> EXT(M.vroots(roots, cd, w, v), M.va_xs(v)):
  %Equal.sym(M.Va, M.vroots(roots, cd, w, v), L1.efold(cd, w, L1.evr(roots, w), v), L1.VROOTS_EV(roots, cd, w, v)) : EXT(_, M.va_xs(v))
  PEF(L1.evr(roots, w), cd, w, v)

# J's walk conjunct: xs is a suffix of the whole walk's list
def SUFJ(+w: Fs.World, +roots0: List<&2, String>, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>,
    +e: {M.vroots(roots, True{}, w, C4.vks(mfs, w, M.Va{xs, hl})) == M.vroots(roots0, True{}, w, M.Va{[], []}) : M.Va})
    -> EXT(M.vroots(roots0, True{}, w, M.Va{[], []}), xs):
  +v1 = C4.vks(mfs, w, M.Va{xs, hl})
  %e : EXT(_, xs)
  ETR(v1, M.vroots(roots, True{}, w, v1), xs, PVKS(mfs, w, M.Va{xs, hl}), PVR(roots, True{}, w, v1))
