# tar_dies phase 3 (bridge-create 15): the step obligation and the scan's
# next request. TM(C, n, t): the Mt t reached by a step is a die / an end
# (term), or its state has potential m < n (C30.phi) and the invariant
# C30.im. Stated on the Mt (m_turn of the step's Go), so a leaf reduces
# m_turn of a literal Go and the run level never matches a Go. SN: from a
# scan point not done, sc_next's request (a member's descriptor closed, a
# directory's frame popped, the next name or root lstat'ed, the leading
# '/' warning) lands below phi(SScan{KGo, ..}) = SNB: the scan part wsc
# drops by one (descriptor, frame, warning) at the same stage, or the
# stage drops from 9 to 7 (KStat) at the same wsc.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ./cr23.bend as C23
import ./cr27.bend as C27
import ./cr30.bend as C30

# The obligation
# --------------

def mst(t: Tar.Mt) -> Tar.St:
  match t:
    case Tar.Mt{st, r}:
      st

# a stop: the run is over there (running there, Q's J is Empty)
def term(st: Tar.St) -> Bool:
  match st:
    case Tar.SDie{}:
      True{}
    case Tar.SEnd{}:
      True{}
    case _:
      False{}

# the zero blocks' reserve: none once the stream is in them
def zr(z0: Bool) -> Nat:
  match z0:
    case True{}:
      0n
    case False{}:
      C30.ZB()

def TM(+C: Nat, +n: Nat, -t: Tar.Mt) -> Type:
  Either<&1, &1, {term(mst(t)) == True{} : Bool},
    Sigma<&1, &1, Nat, m => Sigma<&1, &1, {C30.phi(C, mst(t)) == m : Nat}, _ => Sigma<&1, &1, {Nat.is_lt(m, n) == True{} : Bool}, _ => {C30.im(mst(t)) == True{} : Bool}>>>>

def TMW(+C: Nat, +n: Nat, +n2: Nat, -t: Tar.Mt, +h: {Nat.is_lt(n, 1n+n2) == True{} : Bool}, x: TM(C, n, t)) -> TM(C, n2, t):
  match x:
    case Inl{e}:
      Inl{e}
    case Inr{p}:
      match p:
        case (+m, p2):
          match p2:
            case (em, p3):
              match p3:
                case (+hl, hi):
                  Inr{(m, (em, (Nt.lt.le(n, m, n2, hl, h), hi)))}

# Small facts
# -----------

def AND2(-a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {Bool.and(_, b) == True{} : Bool}
  hb

# or(g, z) with g False: z (ibx's plain conjunct)
def ORF(g: Bool, -z: Bool, h: {Bool.or(g, z) == True{} : Bool}, hg: {g == False{} : Bool}) -> {z == True{} : Bool}:
  match g:
    case True{}:
      Nt.clash.ft({z == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hg))
    case False{}:
      h

# a < b: a + x < b + x
def LTR(a: Nat, b: Nat, +x: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, x), Nat.add(b, x)) == True{} : Bool}:
  match a, b:
    case +a, 0n:
      Nt.clash.lt0({Nat.is_lt(Nat.add(a, x), Nat.add(0n, x)) == True{} : Bool}, a, h)
    case 0n, 1n+q:
      Nt.le.addl(q, x)
    case 1n+p, 1n+q:
      LTR(p, q, x, h)

# a <= b: a + x <= b + x
def LER(a: Nat, b: Nat, +x: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, x), 1n+Nat.add(b, x)) == True{} : Bool}:
  match a, b:
    case 0n, +b:
      Nt.le.addl(b, x)
    case 1n+p, 0n:
      Nt.clash.lt0({Nat.is_lt(Nat.add(1n+p, x), 1n+Nat.add(0n, x)) == True{} : Bool}, p, h)
    case 1n+p, 1n+q:
      LER(p, q, x, h)

# the scan's bound: phi of SScan{KGo, sc, _, ob, _} at position P (every
# sum keeps its one big constant last: see C30.HZ)
def SNB(+C: Nat, +sc: Tar.Sc, +P: Nat) -> Nat:
  Nat.add(C30.wsc(C, sc), Nat.add(P, Nat.add(9n, Nat.add(C30.KB(), C30.ZB()))))

# the same scan part (W2 == W), a stage below 9 (K, Z: the constants,
# kept as variables)
def SA(+W2: Nat, +W: Nat, +P: Nat, +K: Nat, +Z: Nat, +s: Nat, +eW: {W == W2 : Nat}, +h: {Nat.is_lt(s, 9n) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(W2, Nat.add(P, Nat.add(s, Nat.add(K, Z)))), Nat.add(W, Nat.add(P, Nat.add(9n, Nat.add(K, Z))))) == True{} : Bool}:
  %eW : {Nat.is_lt(Nat.add(_, Nat.add(P, Nat.add(s, Nat.add(K, Z)))), Nat.add(W, Nat.add(P, Nat.add(9n, Nat.add(K, Z))))) == True{} : Bool}
  Nt.lt.addl(W, Nat.add(P, Nat.add(s, Nat.add(K, Z))), Nat.add(P, Nat.add(9n, Nat.add(K, Z))),
    Nt.lt.addl(P, Nat.add(s, Nat.add(K, Z)), Nat.add(9n, Nat.add(K, Z)), LTR(s, 9n, Nat.add(K, Z), h)))

# a lower scan part, a stage at most t
def SB(+W2: Nat, +W: Nat, +P: Nat, +K: Nat, +Z: Nat, +s: Nat, +t: Nat, +h1: {Nat.is_lt(W2, W) == True{} : Bool}, +h2: {Nat.is_lt(s, 1n+t) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(W2, Nat.add(P, Nat.add(s, Nat.add(K, Z)))), Nat.add(W, Nat.add(P, Nat.add(t, Nat.add(K, Z))))) == True{} : Bool}:
  Nt.lt.add2(W2, W, Nat.add(P, Nat.add(s, Nat.add(K, Z))), Nat.add(P, Nat.add(t, Nat.add(K, Z))), h1,
    C23.LEADD(P, Nat.add(s, Nat.add(K, Z)), Nat.add(t, Nat.add(K, Z)), LER(s, t, Nat.add(K, Z), h2)))

# im of a scan point at KGo / KStat (ik True)
def IMS(-k: Tar.Sk, -sc: Tar.Sc, +fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx, +hb: {C30.ibx(bx) == True{} : Bool}, +hf: {Nat.is_lt(1n, fuel) == True{} : Bool},
    +hp: {C30.ipl(bx, U32.to_nat(C27.spos(ob))) == True{} : Bool}, +hk: {C30.ik(k) == True{} : Bool}) -> {C30.im(Tar.SScan{k, sc, fuel, ob, bx}) == True{} : Bool}:
  AND2(C30.ibx(bx), Bool.and(Nat.is_lt(1n, fuel), Bool.and(C30.ipl(bx, U32.to_nat(C27.spos(ob))), C30.ik(k))), hb,
    AND2(Nat.is_lt(1n, fuel), Bool.and(C30.ipl(bx, U32.to_nat(C27.spos(ob))), C30.ik(k)), hf, AND2(C30.ipl(bx, U32.to_nat(C27.spos(ob))), C30.ik(k), hp, hk)))

# the scan part's drops: a descriptor closed, a frame popped, the warning said
def WO(+C: Nat, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64, +hc: {U32.is_eq(open, Tar.no_fd()) == False{} : Bool})
    -> {Nat.is_lt(C30.wsc(C, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot})) == True{} : Bool}:
  +A = Nat.add(Nat.sub(C, U64.to_nat(tot)), Nat.double(Nat.sub(C, U64.to_nat(tot))))
  +R = Nat.add(C30.bnat(Bool.not(warned)), List.length(&2, Tar.Fr, frames))
  %Equal.sym(Bool, U32.is_eq(Tar.no_fd(), Tar.no_fd()), True{}, Nt.ueqr(Tar.no_fd())) : {Nat.is_lt(Nat.add(A, Nat.add(C30.bnat(Bool.not(_)), R)), Nat.add(A, Nat.add(C30.bnat(Bool.not(U32.is_eq(open, Tar.no_fd()))), R))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(open, Tar.no_fd()), False{}, hc) : {Nat.is_lt(Nat.add(A, Nat.add(C30.bnat(Bool.not(True{})), R)), Nat.add(A, Nat.add(C30.bnat(Bool.not(_)), R))) == True{} : Bool}
  Nt.lt.addl(A, R, 1n+R, Nt.lt.self(R))

def WF(+C: Nat, +roots: List<&2, String>, +fr: Tar.Fr, +rest: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64)
    -> {Nat.is_lt(C30.wsc(C, Tar.Sc{roots, rest, open, links, users, groups, warned, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, Con{fr, rest}, open, links, users, groups, warned, odev, oino, tot})) == True{} : Bool}:
  +A = Nat.add(Nat.sub(C, U64.to_nat(tot)), Nat.double(Nat.sub(C, U64.to_nat(tot))))
  +o = C30.bnat(Bool.not(U32.is_eq(open, Tar.no_fd())))
  +v = C30.bnat(Bool.not(warned))
  +f = List.length(&2, Tar.Fr, rest)
  Nt.lt.addl(A, Nat.add(o, Nat.add(v, f)), Nat.add(o, Nat.add(v, 1n+f)), Nt.lt.addl(o, Nat.add(v, f), Nat.add(v, 1n+f), Nt.lt.addl(v, f, 1n+f, Nt.lt.self(f))))

def WW(+C: Nat, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64)
    -> {Nat.is_lt(C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, False{}, odev, oino, tot})) == True{} : Bool}:
  +A = Nat.add(Nat.sub(C, U64.to_nat(tot)), Nat.double(Nat.sub(C, U64.to_nat(tot))))
  +o = C30.bnat(Bool.not(U32.is_eq(open, Tar.no_fd())))
  +f = List.length(&2, Tar.Fr, frames)
  Nt.lt.addl(A, Nat.add(o, f), Nat.add(o, 1n+f), Nt.lt.addl(o, f, 1n+f, Nt.lt.self(f)))

# The scan's next request
# -----------------------

# the next root: the leading '/' warning (once) or its lstat
def SR(warn: Bool, +b: String, +rt: List<&2, String>, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, -mw: Tar.Mw, +C: Nat, +hw: {Bool.and(Ustar.head_is(b, 47), Bool.not(warned)) == warn : Bool}, +hf: {Nat.is_lt(1n, fuel) == True{} : Bool}, +hp: {C30.ipl(bx, U32.to_nat(C27.spos(ob))) == True{} : Bool}, +hb: {C30.ibx(bx) == True{} : Bool})
    -> TM(C, SNB(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, U32.to_nat(C27.spos(ob))), Tar.m_turn(Tar.sc_root(warn, b, rt, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), mw)):
  match warn:
    case True{}:
      match warned:
        case True{}:
          Nt.clash.ft(TM(C, SNB(C, Tar.Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}, U32.to_nat(C27.spos(ob))), Tar.m_turn(Tar.sc_root(True{}, b, rt, Tar.Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}, fuel, ob, bx), mw)),
            Equal.trans(Bool, False{}, Bool.and(Ustar.head_is(b, 47), False{}), True{}, Equal.sym(Bool, Bool.and(Ustar.head_is(b, 47), False{}), False{}, Nt.andF(Ustar.head_is(b, 47))), hw))
        case False{}:
          match ob:
            case Words.Sink{arr, +cap, +pos}:
              Inr{(C30.phi(C, Tar.SScan{Tar.KGo{}, Tar.Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx}), ({==}, (SB(C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, False{}, odev, oino, tot}), U32.to_nat(pos), C30.KB(), C30.ZB(), C30.ks(Tar.KGo{}), 9n, WW(C, roots, frames, open, links, users, groups, odev, oino, tot), {==}), IMS(Tar.KGo{}, Tar.Sc{roots, frames, open, links, users, groups, True{}, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx, hb, hf, hp, {==}))))}
    case False{}:
      match ob:
        case Words.Sink{arr, +cap, +pos}:
          Inr{(C30.phi(C, Tar.SScan{Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.Sc{rt, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx}), ({==}, (SA(C30.wsc(C, Tar.Sc{rt, frames, open, links, users, groups, warned, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), U32.to_nat(pos), C30.KB(), C30.ZB(), C30.ks(Tar.KStat{4294967295, b, Tar.root_path(b)}), {==}, {==}), IMS(Tar.KStat{4294967295, b, Tar.root_path(b)}, Tar.Sc{rt, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx, hb, hf, hp, {==}))))}

# no descriptor open: the innermost frame's next name, its pop, or the next root
def SF(+frames: List<&2, Tar.Fr>, +roots: List<&2, String>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, -mw: Tar.Mw, +C: Nat, +hf: {Nat.is_lt(1n, fuel) == True{} : Bool}, +hp: {C30.ipl(bx, U32.to_nat(C27.spos(ob))) == True{} : Bool}, +hb: {C30.ibx(bx) == True{} : Bool})
    -> TM(C, SNB(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, U32.to_nat(C27.spos(ob))), Tar.m_turn(Tar.sc_frames(frames, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), mw)):
  match frames:
    case Con{+fr, +rest}:
      match fr:
        case Tar.Fr{+fd, +pre, +ns}:
          match ns:
            case Nil{}:
              match ob:
                case Words.Sink{arr, +cap, +pos}:
                  Inr{(C30.phi(C, Tar.SScan{Tar.KGo{}, Tar.Sc{roots, rest, open, links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx}), ({==}, (SB(C30.wsc(C, Tar.Sc{roots, rest, open, links, users, groups, warned, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, Con{Tar.Fr{fd, pre, []}, rest}, open, links, users, groups, warned, odev, oino, tot}), U32.to_nat(pos), C30.KB(), C30.ZB(), C30.ks(Tar.KGo{}), 9n, WF(C, roots, Tar.Fr{fd, pre, []}, rest, open, links, users, groups, warned, odev, oino, tot), {==}), IMS(Tar.KGo{}, Tar.Sc{roots, rest, open, links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx, hb, hf, hp, {==}))))}
            case Con{+nm, +nt}:
              match ob:
                case Words.Sink{arr, +cap, +pos}:
                  Inr{(C30.phi(C, Tar.SScan{Tar.KStat{fd, nm, pre ++ nm}, Tar.Sc{roots, Con{Tar.Fr{fd, pre, nt}, rest}, open, links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx}), ({==}, (SA(C30.wsc(C, Tar.Sc{roots, Con{Tar.Fr{fd, pre, nt}, rest}, open, links, users, groups, warned, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, Con{Tar.Fr{fd, pre, Con{nm, nt}}, rest}, open, links, users, groups, warned, odev, oino, tot}), U32.to_nat(pos), C30.KB(), C30.ZB(), C30.ks(Tar.KStat{fd, nm, pre ++ nm}), {==}, {==}), IMS(Tar.KStat{fd, nm, pre ++ nm}, Tar.Sc{roots, Con{Tar.Fr{fd, pre, nt}, rest}, open, links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx, hb, hf, hp, {==}))))}
    case Nil{}:
      match roots:
        case Nil{}:
          Inl{{==}}
        case Con{+r, +rt}:
          SR(Bool.and(Ustar.head_is(r, 47), Bool.not(warned)), r, rt, Con{r, rt}, [], open, links, users, groups, warned, odev, oino, tot, fuel, ob, bx, mw, C, {==}, hf, hp, hb)

# a member's descriptor closed first, else SF
def SN1(closed: Bool, +roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, -mw: Tar.Mw, +C: Nat, +hc: {U32.is_eq(open, Tar.no_fd()) == closed : Bool}, +hf: {Nat.is_lt(1n, fuel) == True{} : Bool}, +hp: {C30.ipl(bx, U32.to_nat(C27.spos(ob))) == True{} : Bool}, +hb: {C30.ibx(bx) == True{} : Bool})
    -> TM(C, SNB(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, U32.to_nat(C27.spos(ob))), Tar.m_turn(Tar.sc_next_go(closed, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), mw)):
  match closed:
    case False{}:
      match ob:
        case Words.Sink{arr, +cap, +pos}:
          Inr{(C30.phi(C, Tar.SScan{Tar.KGo{}, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx}), ({==}, (SB(C30.wsc(C, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}), C30.wsc(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}), U32.to_nat(pos), C30.KB(), C30.ZB(), C30.ks(Tar.KGo{}), 9n, WO(C, roots, frames, open, links, users, groups, warned, odev, oino, tot, hc), {==}), IMS(Tar.KGo{}, Tar.Sc{roots, frames, Tar.no_fd(), links, users, groups, warned, odev, oino, tot}, fuel, Words.Sink{arr, cap, pos}, bx, hb, hf, hp, {==}))))}
    case True{}:
      SF(frames, roots, open, links, users, groups, warned, odev, oino, tot, fuel, ob, bx, mw, C, hf, hp, hb)

# SN: sc_next from a scan point (not done: any; done is the end's zero blocks)
def SN(+roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64,
    +fuel: Nat, ob: Words.Sink, +bx: Tar.Bx, -mw: Tar.Mw, +C: Nat, +hf: {Nat.is_lt(1n, fuel) == True{} : Bool}, +hp: {C30.ipl(bx, U32.to_nat(C27.spos(ob))) == True{} : Bool}, +hb: {C30.ibx(bx) == True{} : Bool})
    -> TM(C, SNB(C, Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, U32.to_nat(C27.spos(ob))), Tar.m_turn(Tar.sc_next(Tar.Sc{roots, frames, open, links, users, groups, warned, odev, oino, tot}, fuel, ob, bx), mw)):
  SN1(U32.is_eq(open, Tar.no_fd()), roots, frames, open, links, users, groups, warned, odev, oino, tot, fuel, ob, bx, mw, C, {==}, hf, hp, hb)
