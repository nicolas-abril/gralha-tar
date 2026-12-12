# bridge-cli L8 (c), part 3: the worlds of the two runs and tar c's
# batch writes. The file run's Mw (MWF): the world W with the archive
# file Fu (cwd's new kid, cl11 W1) holding the bytes written so far, no
# standard output; the stdout run's (MWS): W itself, those bytes on the
# standard output (out, reversed). AR(rf, rs): the two answers are the same
# answer, the runs go on, the Mws related at the new output. QA: a batch
# appended to the archive file and the same batch to the standard output
# (cl15 WAPP for the file, RG2/RGA for the reversed output).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../hdr.bend as Hs
import ../../bend2-libs/u64/u64.bend as U64
import ./cl11.bend as C11
import ./cl15.bend as C15
import ./cr3.bend as C3R

def MWF(+W: Fs.World, +Fu: String, +m0: Fs.Meta, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqM{}, M.Ps{C11.W1(W, Fu, m0, List.reverse(&2, U32, out)), fds}, inp, [], th, tr, ms, log}

def MWS(+W: Fs.World, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Tar.Mw:
  Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, out, th, tr, ms, log}

# the same answer, both running, the Mws related at a new output
def AR(rf: Tar.Mr, rs: Tar.Mr, +W: Fs.World, +Fu: String, +m0: Fs.Meta, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>) -> Type:
  Sigma<&1, &1, Tar.Ans, a => Sigma<&1, &1, List<&2, U32>, o2 =>
    Sigma<&1, &1, {rf == Tar.Mr{a, MWF(W, Fu, m0, fds, inp, o2, th, tr, ms, log), False{}} : Tar.Mr}, _ => {rs == Tar.Mr{a, MWS(W, fds, inp, o2, th, tr, ms, log), False{}} : Tar.Mr}>>>

# the reversed output after a batch
def REV(o: List<&2, U32>, +out: List<&2, U32>) -> {List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, o)) == List.reverse(&2, U32, List.append(&2, U32, o, out)) : List<&2, U32>}:
  -LU = List<&2, U32>
  Equal.sym(LU, List.reverse.go(&2, U32, List.append(&2, U32, o, out), []), List.append(&2, U32, List.reverse.go(&2, U32, out, []), List.reverse.go(&2, U32, o, [])),
    Equal.trans(LU, List.reverse.go(&2, U32, List.append(&2, U32, o, out), []), List.reverse.go(&2, U32, out, List.reverse.go(&2, U32, o, [])), List.append(&2, U32, List.reverse.go(&2, U32, out, []), List.reverse.go(&2, U32, o, [])),
      C3R.RG2(o, out, []), C3R.RGA(out, [], List.reverse.go(&2, U32, o, []))))

# the archive file after a batch
def EW(+ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +Fu: String, +m0: Fs.Meta, +out: List<&2, U32>, +o: List<&2, U32>, +hc: {M.cname_ok(Fu) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), Fu)) == True{} : Bool},
    +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> {C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Fu, m0, List.reverse(&2, U32, List.append(&2, U32, o, out))) == Tar.wput(C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Fu, m0, List.reverse(&2, U32, out)), Fu, List.reverse(&2, U32, o), True{}) : Fs.World}:
  -LU = List<&2, U32>
  -W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
  Equal.sym(Fs.World, Tar.wput(C11.W1(W, Fu, m0, List.reverse(&2, U32, out)), Fu, List.reverse(&2, U32, o), True{}), C11.W1(W, Fu, m0, List.reverse(&2, U32, List.append(&2, U32, o, out))),
    Equal.trans(Fs.World, Tar.wput(C11.W1(W, Fu, m0, List.reverse(&2, U32, out)), Fu, List.reverse(&2, U32, o), True{}), C11.W1(W, Fu, m0, List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, o))), C11.W1(W, Fu, m0, List.reverse(&2, U32, List.append(&2, U32, o, out))),
      C15.WAPP(ns, wr, wc, us, gs, eu, eg, um, nw, Fu, m0, List.reverse(&2, U32, out), List.reverse(&2, U32, o), hc, hf, hd),
      Equal.cong(LU, Fs.World, d => C11.W1(W, Fu, m0, d), List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, o)), List.reverse(&2, U32, List.append(&2, U32, o, out)), REV(o, out))))

# a batch's bytes: to the archive file, and to the standard output
def MWRA(R: Tar.Rb, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +Fu: String, +m0: Fs.Meta, +x: String, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hc: {M.cname_ok(Fu) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), Fu)) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> AR(Tar.m_wr(False{}, True{}, Fu, R, Tar.OqM{}, M.Ps{C11.W1(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Fu, m0, List.reverse(&2, U32, out)), fds}, inp, [], th, tr, ms, log),
          Tar.m_wr(True{}, True{}, x, R, Tar.OqM{}, M.Ps{Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds}, inp, out, th, tr, ms, log),
          Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Fu, m0, fds, inp, th, tr, ms, log):
  match R:
    case Tar.Rb{a, +o}:
      -W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
      %EW(ns, wr, wc, us, gs, eu, eg, um, nw, Fu, m0, out, o, hc, hf, hd) : AR(Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, M.Ps{_, fds}, inp, [], th, tr, ms, log}, False{}}, Tar.Mr{Tar.AArr{a}, Tar.Mw{Tar.OqM{}, M.Ps{W, fds}, inp, List.append(&2, U32, o, out), th, tr, ms, log}, False{}}, W, Fu, m0, fds, inp, th, tr, ms, log)
      (Tar.AArr{a}, (List.append(&2, U32, o, out), ({==}, {==})))

# QA: a batch appended to the archive file n (not the standard output) and
# the same batch appended to the standard output
def QA(+n: String, A: Array<U32>, +s: U32, +k: U32, +ns: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64,
    +m0: Fs.Meta, +fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>,
    +hs: {String.eq(n, "/dev/stdout") == False{} : Bool}, +hc: {M.cname_ok(Hs.utf8(n)) == True{} : Bool}, +hf: {Maybe.is_none(&2, Nat, M.kfind(M.kids_of(M.nget(ns, wc)), Hs.utf8(n))) == True{} : Bool}, +hd: {M.is_dir(M.nget(ns, wc)) == True{} : Bool})
    -> AR(Tar.m_answer(Tar.QAppend{n, A, s, k}, MWF(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Hs.utf8(n), m0, fds, inp, out, th, tr, ms, log)),
          Tar.m_answer(Tar.QAppend{"/dev/stdout", A, s, k}, MWS(Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, fds, inp, out, th, tr, ms, log)),
          Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, Hs.utf8(n), m0, fds, inp, th, tr, ms, log):
  -W = {Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw} : Fs.World}
  %Equal.sym(Bool, String.eq(n, "/dev/stdout"), False{}, hs) : AR(Tar.m_wr(_, True{}, Hs.utf8(n), Tar.rb_go(U32.to_nat(k), Tar.Rb{A, []}, s), Tar.OqM{}, M.Ps{C11.W1(W, Hs.utf8(n), m0, List.reverse(&2, U32, out)), fds}, inp, [], th, tr, ms, log), Tar.m_answer(Tar.QAppend{"/dev/stdout", A, s, k}, MWS(W, fds, inp, out, th, tr, ms, log)), W, Hs.utf8(n), m0, fds, inp, th, tr, ms, log)
  MWRA(Tar.rb_go(U32.to_nat(k), Tar.Rb{A, []}, s), ns, wr, wc, us, gs, eu, eg, um, nw, Hs.utf8(n), m0, Hs.utf8("/dev/stdout"), fds, inp, out, th, tr, ms, log, hc, hf, hd)
