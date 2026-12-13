# Extraction over the walk: the entries are the walk's accumulator
# reversed, so one more entry pushed is one more x_ent (XA_SNOC); x_all
# over an append is x_all twice (XA_APP).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M

def XAPP_A(a: List<&2, Fs.Xe>, +b: List<&2, Fs.Xe>, +c: List<&2, Fs.Xe>) -> {List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, a, b), c) == List.append(&2, Fs.Xe, a, List.append(&2, Fs.Xe, b, c)) : List<&2, Fs.Xe>}:
  match a:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, Fs.Xe>, List<&2, Fs.Xe>, z => h <> z, List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, t, b), c), List.append(&2, Fs.Xe, t, List.append(&2, Fs.Xe, b, c)), XAPP_A(t, b, c))

# reverse onto acc: the reverse, then acc
def RGA(xs: List<&2, Fs.Xe>, +acc: List<&2, Fs.Xe>) -> {List.reverse.go(&2, Fs.Xe, xs, acc) == List.append(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, xs, []), acc) : List<&2, Fs.Xe>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      -L = List<&2, Fs.Xe>
      +R = List.reverse.go(&2, Fs.Xe, t, [])
      Equal.trans(L, List.reverse.go(&2, Fs.Xe, t, h <> acc), List.append(&2, Fs.Xe, R, h <> acc), List.append(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, t, [h]), acc),
        RGA(t, h <> acc),
        Equal.sym(L, List.append(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, t, [h]), acc), List.append(&2, Fs.Xe, R, h <> acc),
          Equal.trans(L, List.append(&2, Fs.Xe, List.reverse.go(&2, Fs.Xe, t, [h]), acc), List.append(&2, Fs.Xe, List.append(&2, Fs.Xe, R, [h]), acc), List.append(&2, Fs.Xe, R, h <> acc),
            Equal.cong(L, L, z => List.append(&2, Fs.Xe, z, acc), List.reverse.go(&2, Fs.Xe, t, [h]), List.append(&2, Fs.Xe, R, [h]), RGA(t, [h])),
            XAPP_A(R, [h], acc))))

def XA_APP(xs: List<&2, Fs.Xe>, +ys: List<&2, Fs.Xe>, +st: M.Xs) -> {M.x_all(List.append(&2, Fs.Xe, xs, ys), st) == M.x_all(ys, M.x_all(xs, st)) : M.Xs}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      XA_APP(t, ys, M.x_ent(h, st))

# XA_SNOC: the walk pushed x: the extraction does one more entry
def XA_SNOC(+x: Fs.Xe, +xs: List<&2, Fs.Xe>, +st: M.Xs) -> {M.x_all(List.reverse(&2, Fs.Xe, x <> xs), st) == M.x_ent(x, M.x_all(List.reverse(&2, Fs.Xe, xs), st)) : M.Xs}:
  Equal.trans(M.Xs, M.x_all(List.reverse.go(&2, Fs.Xe, xs, [x]), st), M.x_all(List.append(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs), [x]), st), M.x_ent(x, M.x_all(List.reverse(&2, Fs.Xe, xs), st)),
    Equal.cong(List<&2, Fs.Xe>, M.Xs, z => M.x_all(z, st), List.reverse.go(&2, Fs.Xe, xs, [x]), List.append(&2, Fs.Xe, List.reverse(&2, Fs.Xe, xs), [x]), RGA(xs, [x])),
    XA_APP(List.reverse(&2, Fs.Xe, xs), [x], st))
