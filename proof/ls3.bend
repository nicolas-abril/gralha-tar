# tar t (run_list), part 3: the fs layer under OqY, the parents. A
# member's plan (mc_plan) first closes the stack's directories it does not
# share (pops) and opens the parents it still needs (todo); OqY answers a
# close ANum{0} and an open AKv{0, n} (descriptor n, the counter moves
# on), so on ce8's driver fyr (2 units per request: send, answer):
#   POPS:  2 p units close p directories (x_go matches todo first: split): x := popn(p, x), Mw unchanged.
#   OPENS: 2 |todo| units open them: x := pusha(todo, x, n), OqY{n} ->
#          OqY{oyn(todo, n)}; nothing else in the Mw moves (no log).
#   PAR_Y: both, from any plan to x_go(Mc{m, [], last, cs, 0, ..}): the
#          member's own request (x_final) comes next.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./ce8.bend as CE8
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/hdr.bend as Hd

def mwy(+n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqY{n}, ps, inp, out, th, tr, ms, log}

# x with p directories popped
def popn(p: Nat, +x: Tar.Xs) -> Tar.Xs:
  match p:
    case 0n:
      x
    case 1n+q:
      popn(q, Tar.xs_pop(x))

# x with todo pushed, descriptors n, n + 1, ..
def pusha(todo: List<&2, String>, +x: Tar.Xs, +n: U32) -> Tar.Xs:
  match todo:
    case Nil{}:
      x
    case Con{c, t}:
      pusha(t, Tar.xs_push(x, c, n), (n + 1 : U32))

# OqY's counter after todo's opens
def oyn(todo: List<&2, String>, +n: U32) -> U32:
  match todo:
    case Nil{}:
      n
    case Con{c, t}:
      oyn(t, (n + 1 : U32))

def POPS(p: Nat, +F: Nat, +m: Hd.Mh, +todo: List<&2, String>, +last: String, +cs: List<&2, String>, +off: U32, +fin: Bool, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> {CE8.fyr(Nat.add(Nat.double(p), F), CE8.FyX{Tar.x_go(Tar.Mc{m, todo, last, cs, p, off, fin, raw, dev, ino}, x), mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.fyr(F, CE8.FyX{Tar.x_go(Tar.Mc{m, todo, last, cs, 0n, off, fin, raw, dev, ino}, popn(p, x)), mwy(n, ps, inp, out, th, tr, ms, log)}) : CE8.Fy}:
  match p:
    case 0n:
      {==}
    case 1n+q:
      match todo:
        case Nil{}:
          POPS(q, F, m, Nil{}, last, cs, off, fin, raw, dev, ino, Tar.xs_pop(x), n, ps, inp, out, th, tr, ms, log)
        case Con{+c, +t}:
          POPS(q, F, m, Con{c, t}, last, cs, off, fin, raw, dev, ino, Tar.xs_pop(x), n, ps, inp, out, th, tr, ms, log)

def OPENS(todo: List<&2, String>, +F: Nat, +m: Hd.Mh, +last: String, +cs: List<&2, String>, +off: U32, +fin: Bool, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> {CE8.fyr(Nat.add(Nat.double(List.length(&2, String, todo)), F), CE8.FyX{Tar.x_go(Tar.Mc{m, todo, last, cs, 0n, off, fin, raw, dev, ino}, x), mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.fyr(F, CE8.FyX{Tar.x_go(Tar.Mc{m, [], last, cs, 0n, off, fin, raw, dev, ino}, pusha(todo, x, n)), mwy(oyn(todo, n), ps, inp, out, th, tr, ms, log)}) : CE8.Fy}:
  match todo:
    case Nil{}:
      {==}
    case Con{+c, t}:
      OPENS(t, F, m, last, cs, off, fin, raw, dev, ino, Tar.xs_push(x, c, n), (n + 1 : U32), ps, inp, out, th, tr, ms, log)

# a member's parents: closed, then opened
def PAR_Y(+p: Nat, +todo: List<&2, String>, +F: Nat, +m: Hd.Mh, +last: String, +cs: List<&2, String>, +off: U32, +fin: Bool, +raw: String, +dev: U64.U64, +ino: U64.U64, +x: Tar.Xs, +n: U32, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> {CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(List.length(&2, String, todo)), F)), CE8.FyX{Tar.x_go(Tar.Mc{m, todo, last, cs, p, off, fin, raw, dev, ino}, x), mwy(n, ps, inp, out, th, tr, ms, log)}) == CE8.fyr(F, CE8.FyX{Tar.x_go(Tar.Mc{m, [], last, cs, 0n, off, fin, raw, dev, ino}, pusha(todo, popn(p, x), n)), mwy(oyn(todo, n), ps, inp, out, th, tr, ms, log)}) : CE8.Fy}:
  +L = List.length(&2, String, todo)
  Equal.trans(CE8.Fy, CE8.fyr(Nat.add(Nat.double(p), Nat.add(Nat.double(L), F)), CE8.FyX{Tar.x_go(Tar.Mc{m, todo, last, cs, p, off, fin, raw, dev, ino}, x), mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(Nat.add(Nat.double(L), F), CE8.FyX{Tar.x_go(Tar.Mc{m, todo, last, cs, 0n, off, fin, raw, dev, ino}, popn(p, x)), mwy(n, ps, inp, out, th, tr, ms, log)}), CE8.fyr(F, CE8.FyX{Tar.x_go(Tar.Mc{m, [], last, cs, 0n, off, fin, raw, dev, ino}, pusha(todo, popn(p, x), n)), mwy(oyn(todo, n), ps, inp, out, th, tr, ms, log)}), POPS(p, Nat.add(Nat.double(L), F), m, todo, last, cs, off, fin, raw, dev, ino, x, n, ps, inp, out, th, tr, ms, log), OPENS(todo, F, m, last, cs, off, fin, raw, dev, ino, popn(p, x), n, ps, inp, out, th, tr, ms, log))
