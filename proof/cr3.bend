# tar_dead_prefix, part 3: the runs. Over any depth, the model's run only
# adds to its output (MONO); the chk run and the stream run stay related
# (RUN: as fu.bend's WR, depth 1 + p is depth p twice, the values handed
# on); they start related (START: cr1's L.cr_body, answered by the model);
# related runs' outputs, in order, are a prefix of each other (FIN: a dead
# chk run's output is reversed into the stream's, which only grew; else
# they are the same). DEADP is Laws.tar_dead_prefix; it holds whether the
# run died or not (the hypothesis is not used).
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./cr1.bend as C1
import ./cr2.bend as C2

# Lists
# -----

def APA(s1: List<&2, U32>, -s2: List<&2, U32>, -zs: List<&2, U32>) -> {List.append(&2, U32, s1, List.append(&2, U32, s2, zs)) == List.append(&2, U32, List.append(&2, U32, s1, s2), zs) : List<&2, U32>}:
  match s1:
    case Nil{}:
      {==}
    case Con{+h, t}:
      Equal.cong(List<&2, U32>, List<&2, U32>, x => Con{h, x}, List.append(&2, U32, t, List.append(&2, U32, s2, zs)), List.append(&2, U32, List.append(&2, U32, t, s2), zs), APA(t, s2, zs))

# a suffix of a suffix
def STR(-xs: List<&2, U32>, -ys: List<&2, U32>, -zs: List<&2, U32>, h1: C2.Sfx(xs, ys), h2: C2.Sfx(ys, zs)) -> C2.Sfx(xs, zs):
  match h1:
    case (+s1, e1):
      match h2:
        case (+s2, e2):
          (List.append(&2, U32, s1, s2), Equal.trans(List<&2, U32>, xs, List.append(&2, U32, s1, ys), List.append(&2, U32, List.append(&2, U32, s1, s2), zs), e1,
            Equal.trans(List<&2, U32>, List.append(&2, U32, s1, ys), List.append(&2, U32, s1, List.append(&2, U32, s2, zs)), List.append(&2, U32, List.append(&2, U32, s1, s2), zs),
              Equal.cong(List<&2, U32>, List<&2, U32>, x => List.append(&2, U32, s1, x), ys, List.append(&2, U32, s2, zs), e2), APA(s1, s2, zs))))

def PR(xs: List<&2, U32>) -> {M.is_prefix(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      %Equal.sym(Bool, U32.is_eq(h, h), True{}, Nt.ueqr(h)) : {Bool.and(_, M.is_prefix(t, t)) == True{} : Bool}
      PR(t)

def PFX(xs: List<&2, U32>, -ys: List<&2, U32>) -> {M.is_prefix(xs, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      %Equal.sym(Bool, U32.is_eq(h, h), True{}, Nt.ueqr(h)) : {Bool.and(_, M.is_prefix(t, List.append(&2, U32, t, ys))) == True{} : Bool}
      PFX(t, ys)

def RG2(s: List<&2, U32>, -out: List<&2, U32>, -acc: List<&2, U32>) -> {List.reverse.go(&2, U32, List.append(&2, U32, s, out), acc) == List.reverse.go(&2, U32, out, List.reverse.go(&2, U32, s, acc)) : List<&2, U32>}:
  match s:
    case Nil{}:
      {==}
    case Con{h, t}:
      RG2(t, out, Con{h, acc})

def RGA(xs: List<&2, U32>, -a: List<&2, U32>, -y: List<&2, U32>) -> {List.reverse.go(&2, U32, xs, List.append(&2, U32, a, y)) == List.append(&2, U32, List.reverse.go(&2, U32, xs, a), y) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      RGA(t, Con{h, a}, y)

def MOUT(t: Tar.Mt) -> {Tar.mt_out(t) == List.reverse(&2, U32, C2.mout(t)) : List<&2, U32>}:
  match t:
    case Tar.Mt{st, r}:
      match r:
        case Tar.Mr{a, mw, s}:
          match mw:
            case Tar.Mw{os, ps, inp, out, th, tr, ms, log}:
              {==}

# a run whose output ends with out: out, in order, is a prefix of its
def PRE(+out: List<&2, U32>, y: Tar.Mt, sf: C2.Sfx(C2.mout(y), out)) -> {M.is_prefix(List.reverse(&2, U32, out), Tar.mt_out(y)) == True{} : Bool}:
  match sf:
    case (+s, e2):
      +e = Equal.trans(List<&2, U32>, Tar.mt_out(y), List.reverse(&2, U32, C2.mout(y)), List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, s)), MOUT(y),
        Equal.trans(List<&2, U32>, List.reverse(&2, U32, C2.mout(y)), List.reverse(&2, U32, List.append(&2, U32, s, out)), List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, s)),
          Equal.cong(List<&2, U32>, List<&2, U32>, x => List.reverse(&2, U32, x), C2.mout(y), List.append(&2, U32, s, out), e2),
          Equal.trans(List<&2, U32>, List.reverse(&2, U32, List.append(&2, U32, s, out)), List.reverse.go(&2, U32, out, List.reverse(&2, U32, s)), List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, s)),
            RG2(s, out, []), RGA(out, [], List.reverse(&2, U32, s)))))
      %Equal.sym(List<&2, U32>, Tar.mt_out(y), List.append(&2, U32, List.reverse(&2, U32, out), List.reverse(&2, U32, s)), e) : {M.is_prefix(List.reverse(&2, U32, out), _) == True{} : Bool}
      PFX(List.reverse(&2, U32, out), List.reverse(&2, U32, s))

# The output only grows
# ---------------------

def MKT(-t: Tar.Mt, -o1: List<&2, U32>, -o2: List<&2, U32>, c: C2.MK(t, o1), h: C2.Sfx(o1, o2)) -> C2.MK(t, o2):
  match c:
    case (y, q):
      match q:
        case (e, s):
          (y, (e, STR(C2.mout(y), o1, o2, s, h)))

def MONO.b(+p: Nat, -T: Tar.Mt, c: C2.MK(Tar.m_run(p, T), C2.mout(T)), k: @y: Tar.Mt -> C2.MK(Tar.m_run(p, y), C2.mout(y))) -> C2.MK(Tar.m_run(p, Tar.m_run(p, T)), C2.mout(T)):
  match c:
    case (y1, q):
      match q:
        case (e1, sf1):
          %Equal.sym(Tar.Mt, Tar.m_run(p, T), y1, e1) : C2.MK(Tar.m_run(p, _), C2.mout(T))
          MKT(Tar.m_run(p, y1), C2.mout(y1), C2.mout(T), k(y1), sf1)

def MONO(+d: Nat, t: Tar.Mt) -> C2.MK(Tar.m_run(d, t), C2.mout(t)):
  match d, t:
    case 0n, Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      (Tar.Mt{st, Tar.Mr{a, mw, True{}}}, ({==}, ([], {==})))
    case 0n, Tar.Mt{st, Tar.Mr{a, mw, False{}}}:
      C2.OUTG(Tar.step(st, a), mw)
    case 1n+p, Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      (Tar.Mt{st, Tar.Mr{a, mw, True{}}}, ({==}, ([], {==})))
    case 1n+(+p), Tar.Mt{st, Tar.Mr{a, mw, False{}}}:
      MONO.b(p, Tar.Mt{st, Tar.Mr{a, mw, False{}}}, MONO(p, Tar.Mt{st, Tar.Mr{a, mw, False{}}}), y => MONO(p, y))

def MKR(+d: Nat, -t: Tar.Mt, -o: List<&2, U32>, c: C2.MK(t, o)) -> C2.MK(Tar.m_run(d, t), o):
  match c:
    case (y, q):
      match q:
        case (e, s):
          %Equal.sym(Tar.Mt, t, y, e) : C2.MK(Tar.m_run(d, _), o)
          MKT(Tar.m_run(d, y), C2.mout(y), o, MONO(d, y), s)

# The two runs
# ------------

def RUN.b(+p: Nat, -T: Tar.Mt, -Tn: Tar.Mt, c: C2.RP(Tar.m_run(p, T), Tar.m_run(p, Tn)), k: @yc: Tar.Mt -> @-yn: Tar.Mt -> C2.Rel(yc, yn) -> C2.RP(Tar.m_run(p, yc), Tar.m_run(p, yn))) -> C2.RP(Tar.m_run(p, Tar.m_run(p, T)), Tar.m_run(p, Tar.m_run(p, Tn))):
  match c:
    case (y, q):
      match q:
        case (e, r):
          %Equal.sym(Tar.Mt, Tar.m_run(p, T), y, e) : C2.RP(Tar.m_run(p, _), Tar.m_run(p, Tar.m_run(p, Tn)))
          k(y, Tar.m_run(p, Tn), r)

# a stopped chk run stays as it is; the stream run's output only grows
def RUN.s(+d: Nat, st: Tar.St, a: Tar.Ans, mw: Tar.Mw, -tn: Tar.Mt, h: C2.Rel(Tar.Mt{st, Tar.Mr{a, mw, True{}}}, tn)) -> C2.RP(Tar.m_run(d, Tar.Mt{st, Tar.Mr{a, mw, True{}}}), Tar.m_run(d, tn)):
  match d:
    case 0n:
      match h:
        case Inl{c}:
          (Tar.Mt{st, Tar.Mr{a, mw, True{}}}, ({==}, Inl{MKR(0n, tn, C2.wout(mw), c)}))
        case Inr{e}:
          %Equal.sym(Tar.Mt, tn, Tar.Mt{C1.cs(st), Tar.Mr{a, mw, True{}}}, e) : C2.RP(Tar.Mt{st, Tar.Mr{a, mw, True{}}}, Tar.m_run(0n, _))
          (Tar.Mt{st, Tar.Mr{a, mw, True{}}}, ({==}, Inr{{==}}))
    case 1n+p:
      match h:
        case Inl{c}:
          (Tar.Mt{st, Tar.Mr{a, mw, True{}}}, ({==}, Inl{MKR(1n+p, tn, C2.wout(mw), c)}))
        case Inr{e}:
          %Equal.sym(Tar.Mt, tn, Tar.Mt{C1.cs(st), Tar.Mr{a, mw, True{}}}, e) : C2.RP(Tar.Mt{st, Tar.Mr{a, mw, True{}}}, Tar.m_run(1n+p, _))
          (Tar.Mt{st, Tar.Mr{a, mw, True{}}}, ({==}, Inr{{==}}))

def RUN(+d: Nat, tc: Tar.Mt, -tn: Tar.Mt, h: C2.Rel(tc, tn)) -> C2.RP(Tar.m_run(d, tc), Tar.m_run(d, tn)):
  match d, tc:
    case 0n, Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      RUN.s(0n, st, a, mw, tn, h)
    case 0n, Tar.Mt{st, Tar.Mr{a, mw, False{}}}:
      match h:
        case (e, q):
          match q:
            case (hc, hm):
              %Equal.sym(Tar.Mt, tn, Tar.Mt{C1.cs(st), Tar.Mr{a, mw, False{}}}, e) : C2.RP(Tar.m_run(0n, Tar.Mt{st, Tar.Mr{a, mw, False{}}}), Tar.m_run(0n, _))
              C2.TURN(mw, hm, Tar.step(st, a), Tar.step(C1.cs(st), a), C2.STEP(st, a, hc))
    case 1n+p, Tar.Mt{st, Tar.Mr{a, mw, True{}}}:
      RUN.s(1n+p, st, a, mw, tn, h)
    case 1n+(+p), Tar.Mt{st, Tar.Mr{a, mw, False{}}}:
      match h:
        case (e, q):
          match q:
            case (hc, hm):
              %Equal.sym(Tar.Mt, tn, Tar.Mt{C1.cs(st), Tar.Mr{a, mw, False{}}}, e) : C2.RP(Tar.m_run(1n+p, Tar.Mt{st, Tar.Mr{a, mw, False{}}}), Tar.m_run(1n+p, _))
              RUN.b(p, Tar.Mt{st, Tar.Mr{a, mw, False{}}}, Tar.Mt{C1.cs(st), Tar.Mr{a, mw, False{}}}, RUN(p, Tar.Mt{st, Tar.Mr{a, mw, False{}}}, Tar.Mt{C1.cs(st), Tar.Mr{a, mw, False{}}}, ({==}, (hc, hm))), yc => yn => hy => RUN(p, yc, yn, hy))

def RUN.p(+d: Nat, -tc: Tar.Mt, -tn: Tar.Mt, c: C2.RP(tc, tn)) -> C2.RP(Tar.m_run(d, tc), Tar.m_run(d, tn)):
  match c:
    case (y, q):
      match q:
        case (e, r):
          %Equal.sym(Tar.Mt, tc, y, e) : C2.RP(Tar.m_run(d, _), Tar.m_run(d, tn))
          RUN(d, y, tn, r)

# The ends
# --------

def FIN1(tc: Tar.Mt, -tn: Tar.Mt, h: C2.Rel(tc, tn)) -> {M.is_prefix(Tar.mt_out(tc), Tar.mt_out(tn)) == True{} : Bool}:
  match tc:
    case Tar.Mt{st, Tar.Mr{a, Tar.Mw{os, ps, inp, +out, th, tr, ms, log}, True{}}}:
      match h:
        case Inl{c}:
          match c:
            case (y, q):
              match q:
                case (e, sf):
                  %Equal.sym(Tar.Mt, tn, y, e) : {M.is_prefix(List.reverse(&2, U32, out), Tar.mt_out(_)) == True{} : Bool}
                  PRE(out, y, sf)
        case Inr{e}:
          %Equal.sym(Tar.Mt, tn, Tar.Mt{C1.cs(st), Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, True{}}}, e) : {M.is_prefix(List.reverse(&2, U32, out), Tar.mt_out(_)) == True{} : Bool}
          PR(List.reverse(&2, U32, out))
    case Tar.Mt{st, Tar.Mr{a, Tar.Mw{os, ps, inp, +out, th, tr, ms, log}, False{}}}:
      match h:
        case (e, q):
          %Equal.sym(Tar.Mt, tn, Tar.Mt{C1.cs(st), Tar.Mr{a, Tar.Mw{os, ps, inp, out, th, tr, ms, log}, False{}}}, e) : {M.is_prefix(List.reverse(&2, U32, out), Tar.mt_out(_)) == True{} : Bool}
          PR(List.reverse(&2, U32, out))

def FIN(-tc: Tar.Mt, -tn: Tar.Mt, c: C2.RP(tc, tn)) -> {M.is_prefix(Tar.mt_out(tc), Tar.mt_out(tn)) == True{} : Bool}:
  match c:
    case (y, q):
      match q:
        case (e, r):
          %Equal.sym(Tar.Mt, tc, y, e) : {M.is_prefix(Tar.mt_out(_), Tar.mt_out(tn)) == True{} : Bool}
          FIN1(y, tn, r)

# tar c and its stream start related
def START(+w: Fs.World, roots: List<&2, String>, +gz: Bool, +level: U32, +threads: U32) -> C2.RP(Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, True{})), Tar.mw_new(Tar.OqM{}, w, [], threads)), Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, False{})), Tar.mw_new(Tar.OqM{}, w, [], threads))):
  C2.TURN(Tar.mw_new(Tar.OqM{}, w, [], threads), {==}, Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, True{})), Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, False{})), C1.L.cr_body(gz, Tar.sc_new(roots, U64.zero(), U64.zero()), Tar.m_cfg(gz, level, threads, True{})))

# Laws.tar_dead_prefix: tar c's output is a prefix of its stream with the
# checks off (dead or not)
def DEADP(+w: Fs.World, roots: List<&2, String>, gz: Bool, +level: U32, +threads: U32, -dead: {Tar.create_died(w, roots, gz, level, threads) == True{} : Bool}) -> {Wo.is_prefix(Tar.run_create(w, roots, gz, level, threads), Tar.create_stream(w, roots, gz, level, threads)) == True{} : Bool}:
  FIN(Tar.m_run(Tar.depth(), Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, True{})), Tar.mw_new(Tar.OqM{}, w, [], threads))), Tar.m_run(Tar.depth(), Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, False{})), Tar.mw_new(Tar.OqM{}, w, [], threads))),
    RUN.p(Tar.depth(), Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, True{})), Tar.mw_new(Tar.OqM{}, w, [], threads)), Tar.m_turn(Tar.cr_begin(True{}, roots, Tar.m_cfg(gz, level, threads, False{})), Tar.mw_new(Tar.OqM{}, w, [], threads)), START(w, roots, gz, level, threads)))
