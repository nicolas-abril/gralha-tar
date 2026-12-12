#!/usr/bin/env python3
# python3 proof/gen_rp7a.py > proof/rp7a.bend
# bridge-paxrs, layer 7a: the byte and arithmetic facts of the streamed pax
# head's exit (rp7 SPX): the head's stream past the x block, the member
# block's read (eH2), its bytes as x_begin takes them, its name and size
# as walked, the alignment of the member block's offset.
LU = "List<&2, U32>"
FLD = [("path", "String"), ("kind", "U32"), ("mode", "U32"), ("uid", "U32"), ("gid", "U32"), ("size", "U64.U64"), ("mtime", "U64.U64"),
       ("ns", "U32"), ("uname", "String"), ("gname", "String"), ("link", "String"), ("maj", "U32"), ("min", "U32")]
FS = ", ".join(f"+{a}: {t}" for a, t in FLD)
FA = ", ".join(a for a, _ in FLD)
MH = f"Hd.Mh{{{FA}}}"
UP32 = "Arr.C4.Nat.up(32n, 1n)"
NOK = "+N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}"


def tr(T, a, b, c, e1, e2): return f"Equal.trans({T}, {a}, {b}, {c}, {e1}, {e2})"
def cong(A, B, lam, a, b, e): return f"Equal.cong({A}, {B}, {lam}, {a}, {b}, {e})"
def sym(T, a, b, e): return f"Equal.sym({T}, {a}, {b}, {e})"
def APP(a, b): return f"List.append(&2, U32, {a}, {b})"
def BAPP(a, b): return f"BL.app({a}, {b})"
def DROP(l, k): return f"List.drop(&2, U32, {l}, {k})"
def LEN(l): return f"List.length(&2, U32, {l})"
def TN(x): return f"U32.to_nat({x})"
def LA0(T="T", n="n"): return f"SK1.LA({T}, U32.to_nat({n}), 0n)"
def LL(T="T", n="n", B="B"): return APP(LA0(T, n), B)
def HJT(T, t, n, B, S): return f"{{{DROP(LL(T, n, B), TN(t))} == {S} : {LU}}}"
def HF(t, n, k="512n"): return f"{{Nat.is_lt(U32.to_nat({n}), Nat.add(U32.to_nat({t}), {k})) == False{{}} : Bool}}"
HN = "{Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}"


# SPEC names of the head's parts for the member m (b = spec_of m)
def parts(m):
    b = f"UT.spec_of({m})"
    R = f"U.bsd_recs({b})"
    XB = f"U.bsd_xblock({b}, {R})"
    MB = f"U.bsd_mblock({b})"
    PAD = f"List.replicate(U32, U.pad512({LEN(R)}), 0)"
    return b, R, XB, MB, PAD
LS17A = r"""def pr(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      k

# a + x - a == x
def SUBADD(a: Nat, +x: Nat) -> {Nat.sub(Nat.add(a, x), a) == x : Nat}:
  match a:
    case 0n:
      DM.sub0(x)
    case 1n+k:
      SUBADD(k, x)

# c + a == c + b gives a == b
def CANL(c: Nat, +a: Nat, +b: Nat, e: {Nat.add(c, a) == Nat.add(c, b) : Nat}) -> {a == b : Nat}:
  match c:
    case 0n:
      e
    case 1n+k:
      CANL(k, a, b, Equal.cong(Nat, Nat, z => pr(z), 1n+Nat.add(k, a), 1n+Nat.add(k, b), e))

# a + c == b + c gives a == b
def CANR(+a: Nat, +b: Nat, +c: Nat, e: {Nat.add(a, c) == Nat.add(b, c) : Nat}) -> {a == b : Nat}:
  CANL(c, a, b, Equal.trans(Nat, Nat.add(c, a), Nat.add(a, c), Nat.add(c, b), Arr.C4.Nat.add_comm(c, a),
    Equal.trans(Nat, Nat.add(a, c), Nat.add(b, c), Nat.add(c, b), e, Arr.C4.Nat.add_comm(b, c))))

"""
LS17B = r"""def ALNN(+q2: Nat, +qs: Nat, +q3: Nat, +qp: Nat, +X: Nat, +Dn: Nat, +Rn: Nat, +Pn: Nat, +I: Nat,
    +e1: {Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(Dn, Rn)) == I : Nat}, +e2: {Nat.add(Nat.add(RL41.dd(q3), X), Rn) == I : Nat},
    +ep: {Nat.add(Dn, Pn) == RL41.dd(qp) : Nat}) -> {Nat.add(X, Pn) == RL41.dd(Nat.sub(Nat.add(Nat.add(q2, qs), qp), q3)) : Nat}:
  +eE = CANR(Nat.add(RL41.dd(q3), X), Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), Rn, Equal.trans(Nat, Nat.add(Nat.add(RL41.dd(q3), X), Rn), I, Nat.add(Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), Rn), e2, Equal.trans(Nat, I, Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(Dn, Rn)), Nat.add(Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), Rn), Equal.sym(Nat, Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(Dn, Rn)), I, e1), Equal.sym(Nat, Nat.add(Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), Rn), Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(Dn, Rn)), Arr.C4.Nat.add_assoc(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn, Rn)))))
  +eK = Equal.trans(Nat, Nat.add(RL41.dd(q3), Nat.add(X, Pn)), Nat.add(Nat.add(RL41.dd(q3), X), Pn), RL41.dd(Nat.add(Nat.add(q2, qs), qp)), Equal.sym(Nat, Nat.add(Nat.add(RL41.dd(q3), X), Pn), Nat.add(RL41.dd(q3), Nat.add(X, Pn)), Arr.C4.Nat.add_assoc(RL41.dd(q3), X, Pn)), Equal.trans(Nat, Nat.add(Nat.add(RL41.dd(q3), X), Pn), Nat.add(Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), Pn), RL41.dd(Nat.add(Nat.add(q2, qs), qp)), Equal.cong(Nat, Nat, z => Nat.add(z, Pn), Nat.add(RL41.dd(q3), X), Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), eE), Equal.trans(Nat, Nat.add(Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn), Pn), Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(Dn, Pn)), RL41.dd(Nat.add(Nat.add(q2, qs), qp)), Arr.C4.Nat.add_assoc(Nat.add(RL41.dd(q2), RL41.dd(qs)), Dn, Pn), Equal.trans(Nat, Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), Nat.add(Dn, Pn)), Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), RL41.dd(qp)), RL41.dd(Nat.add(Nat.add(q2, qs), qp)), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), z), Nat.add(Dn, Pn), RL41.dd(qp), ep), Equal.trans(Nat, Nat.add(Nat.add(RL41.dd(q2), RL41.dd(qs)), RL41.dd(qp)), Nat.add(RL41.dd(Nat.add(q2, qs)), RL41.dd(qp)), RL41.dd(Nat.add(Nat.add(q2, qs), qp)), Equal.cong(Nat, Nat, z => Nat.add(z, RL41.dd(qp)), Nat.add(RL41.dd(q2), RL41.dd(qs)), RL41.dd(Nat.add(q2, qs)), Equal.sym(Nat, RL41.dd(Nat.add(q2, qs)), Nat.add(RL41.dd(q2), RL41.dd(qs)), Nt.DDA(q2, qs))), Equal.sym(Nat, RL41.dd(Nat.add(Nat.add(q2, qs), qp)), Nat.add(RL41.dd(Nat.add(q2, qs)), RL41.dd(qp)), Nt.DDA(Nat.add(q2, qs), qp)))))))
  Equal.trans(Nat, Nat.add(X, Pn), Nat.sub(Nat.add(RL41.dd(q3), Nat.add(X, Pn)), RL41.dd(q3)), RL41.dd(Nat.sub(Nat.add(Nat.add(q2, qs), qp), q3)), Equal.sym(Nat, Nat.sub(Nat.add(RL41.dd(q3), Nat.add(X, Pn)), RL41.dd(q3)), Nat.add(X, Pn), SUBADD(RL41.dd(q3), Nat.add(X, Pn))), Equal.trans(Nat, Nat.sub(Nat.add(RL41.dd(q3), Nat.add(X, Pn)), RL41.dd(q3)), Nat.sub(RL41.dd(Nat.add(Nat.add(q2, qs), qp)), RL41.dd(q3)), RL41.dd(Nat.sub(Nat.add(Nat.add(q2, qs), qp), q3)), Equal.cong(Nat, Nat, z => Nat.sub(z, RL41.dd(q3)), Nat.add(RL41.dd(q3), Nat.add(X, Pn)), RL41.dd(Nat.add(Nat.add(q2, qs), qp)), eK), DDSUB(Nat.add(Nat.add(q2, qs), qp), q3)))

"""
WJLB = r"""                      +eS = Equal.trans(Nat, List.length(&2, U32, S), List.length(&2, U32, List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n))), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), S, List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)), Equal.sym(List<&2, U32>, List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)), S, hJ)), Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n))), Nat.add(List.length(&2, U32, RL37.rw(T, t, n)), List.length(&2, U32, RL43.bin(inp, base, n))), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), RL38.LEN_APP(RL37.rw(T, t, n), RL43.bin(inp, base, n)), Equal.trans(Nat, Nat.add(List.length(&2, U32, RL37.rw(T, t, n)), List.length(&2, U32, RL43.bin(inp, base, n))), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), List.length(&2, U32, RL43.bin(inp, base, n))), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, RL43.bin(inp, base, n))), List.length(&2, U32, RL37.rw(T, t, n)), Nat.sub(U32.to_nat(n), U32.to_nat(t)), RL38.LAL(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t))), Equal.cong(Nat, Nat, z => Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), z), List.length(&2, U32, RL43.bin(inp, base, n)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))), RL45.DROPLEN(inp, Nat.add(U64.to_nat(base), U32.to_nat(n)))))))
                      Equal.trans(Nat, Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), List.length(&2, U32, S)), Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), List.length(&2, U32, inp), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), z), List.length(&2, U32, S), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), eS), Equal.trans(Nat, Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Nat.add(U64.to_nat(base), Nat.add(U32.to_nat(t), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))))), List.length(&2, U32, inp), Arr.C4.Nat.add_assoc(U64.to_nat(base), U32.to_nat(t), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Equal.trans(Nat, Nat.add(U64.to_nat(base), Nat.add(U32.to_nat(t), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))))), Nat.add(U64.to_nat(base), Nat.add(Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), List.length(&2, U32, inp), Equal.cong(Nat, Nat, z => Nat.add(U64.to_nat(base), z), Nat.add(U32.to_nat(t), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Nat.add(Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), Nat.add(U32.to_nat(t), Nat.add(Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Arr.C4.Nat.add_assoc(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))))), Equal.trans(Nat, Nat.add(U64.to_nat(base), Nat.add(Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Nat.add(U64.to_nat(base), Nat.add(U32.to_nat(n), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), List.length(&2, U32, inp), Equal.cong(Nat, Nat, z => Nat.add(U64.to_nat(base), Nat.add(z, Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Nat.add(U32.to_nat(t), Nat.sub(U32.to_nat(n), U32.to_nat(t))), U32.to_nat(n), DM.add_sub(U32.to_nat(t), U32.to_nat(n), htn)), Equal.trans(Nat, Nat.add(U64.to_nat(base), Nat.add(U32.to_nat(n), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(n)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), List.length(&2, U32, inp), Equal.sym(Nat, Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(n)), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n)))), Nat.add(U64.to_nat(base), Nat.add(U32.to_nat(n), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), Arr.C4.Nat.add_assoc(U64.to_nat(base), U32.to_nat(n), Nat.sub(List.length(&2, U32, inp), Nat.add(U64.to_nat(base), U32.to_nat(n))))), DM.add_sub(Nat.add(U64.to_nat(base), U32.to_nat(n)), List.length(&2, U32, inp), Nt.le.flip(Nat.add(U64.to_nat(base), U32.to_nat(n)), List.length(&2, U32, inp), hB)))))))

# the Nat core of the alignment: B3 + X == B2 + S0 + D (from the two
# offsets), D + P == dd(qp) give X + P == dd(q2 + qs + qp - q3)
"""
EBMB = r"""# the main block's path, with no path record
def EBM(+P: List<&2, U32>, +EN: List<&2, U32>, +mo: Nat, +ui: Nat, +gi: Nat, +Z: Nat, +neg: Bool, +sec: Nat, +kind: U32, +LKF: List<&2, U32>, +un: List<&2, U32>, +gn: List<&2, U32>, +dv: Bool, +mj: Nat, +mi: Nat, +hz: {H9.NZ(P) == True{} : Bool}, +pp: {U.path_pax(P) == False{} : Bool}) -> {BL.str_bytes(X1.bs(U.path_of(U.bsd_block(U.split(U.bpick(U.path_pax(P), EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()))))) == P : List<&2, U32>}:
  +MB = U.bsd_block(U.split(U.bpick(U.path_pax(P), EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()))
  +BM = BL.str_bytes(X1.bs(U.path_of(MB)))
  Equal.trans(List<&2, U32>, BM, U.path_of(MB), P, X1.SBB(U.path_of(MB)), Equal.trans(List<&2, U32>, U.path_of(MB), U.path_of(U.bsd_block(U.split(P), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()))), P, Equal.cong(Bool, List<&2, U32>, z => U.path_of(U.bsd_block(U.split(U.bpick(z, EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()))), U.path_pax(P), False{}, pp), H11.PMS(U.split(P), P, U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()), H1.FIDL(mo), H1.FIDL(ui), H1.FIDL(gi), H1.FSZL(Z), H1.FMTL(neg, sec), H11.BPL(dv, mj), H11.BPL(dv, mi), H9.SPI(P, hz, Nt.not.f(U.split_fits(U.split(P)), Equal.sym(Bool, Bool.not(U.split_fits(U.split(P))), False{}, Nt.ORR(U.nonascii(P), Bool.not(U.split_fits(U.split(P))), pp)))))))

# the main block's size, with no size record
def EZM(+P: List<&2, U32>, +EN: List<&2, U32>, +mo: Nat, +ui: Nat, +gi: Nat, +size: U64.U64, +neg: Bool, +sec: Nat, +kind: U32, +LKF: List<&2, U32>, +un: List<&2, U32>, +gn: List<&2, U32>, +dv: Bool, +mj: Nat, +mi: Nat, +hv2: {U.ofits(11n, U64.to_nat(size)) == True{} : Bool}) -> {X3.zs(U.bsd_block(U.split(U.bpick(U.path_pax(P), EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(U64.to_nat(size)), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()))) == size : U64.U64}:
  +Z = U64.to_nat(size)
  +MB = U.bsd_block(U.split(U.bpick(U.path_pax(P), EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()))
  Equal.trans(U64.U64, X3.zs(MB), U64.from_nat(Z), size, H11.ZMS(U.split(U.bpick(U.path_pax(P), EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()), H1.FIDL(mo), H1.FIDL(ui), H1.FIDL(gi), H1.FSZL(Z), H1.FMTL(neg, sec), H11.BPL(dv, mj), H11.BPL(dv, mi), Z, H11.FSZ11(Z, hv2), hv2), UP.FROMTO(size))

# a head with records, read in a window
"""
MSTRB = r"""  +eA = RL49.WA(T, t, n, B, BL.app(BL.str_bytes(Hd.m_block(h)), Q), BL.str_bytes(Hd.m_block(h)), Q, hJ, {==}, hfH)
  +eD = RL49.SUBK(U32.to_nat(t), U32.to_nat(n), Pk.lenn(BL.str_bytes(Hd.m_block(h))), hfH)
  +eLK = Equal.trans(List<&2, U32>, SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), U32.to_nat(t)), List.take(&2, U32, SK1.LA(T, Nat.add(Pk.lenn(BL.str_bytes(Hd.m_block(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))))), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), BL.str_bytes(Hd.m_block(h)), Equal.sym(List<&2, U32>, List.take(&2, U32, SK1.LA(T, Nat.add(Pk.lenn(BL.str_bytes(Hd.m_block(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))))), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), U32.to_nat(t)), RL50.LAT(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h))))), U32.to_nat(t))),
    Equal.trans(List<&2, U32>, List.take(&2, U32, SK1.LA(T, Nat.add(Pk.lenn(BL.str_bytes(Hd.m_block(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))))), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), List.take(&2, U32, SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), BL.str_bytes(Hd.m_block(h)), Equal.cong(Nat, List<&2, U32>, z => List.take(&2, U32, SK1.LA(T, z, U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), Nat.add(Pk.lenn(BL.str_bytes(Hd.m_block(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))))), Nat.sub(U32.to_nat(n), U32.to_nat(t)), Equal.sym(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(t)), Nat.add(Pk.lenn(BL.str_bytes(Hd.m_block(h))), Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))))), eD)),
      Equal.trans(List<&2, U32>, List.take(&2, U32, SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t)), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), List.take(&2, U32, BL.app(BL.str_bytes(Hd.m_block(h)), List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h))))))), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), BL.str_bytes(Hd.m_block(h)), Equal.cong(List<&2, U32>, List<&2, U32>, z => List.take(&2, U32, z, Pk.lenn(BL.str_bytes(Hd.m_block(h)))), SK1.LA(T, Nat.sub(U32.to_nat(n), U32.to_nat(t)), U32.to_nat(t)), BL.app(BL.str_bytes(Hd.m_block(h)), List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h))))))), eA), RL49.TA(BL.str_bytes(Hd.m_block(h)), List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h))))))))))
  +hX = Nt.le.lt(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), U32.to_nat(Tar.wcap()), Arr.C4.Nat.up(32n, 1n), Nt.le.trans(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), U32.to_nat(n), U32.to_nat(Tar.wcap()), Nt.nlt.le(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), U32.to_nat(n), hfH), hN), Nt.u.val(Tar.wcap()))
  +hb = Nt.lt.sub2(Nat.add(U32.to_nat(t), Pk.lenn(BL.str_bytes(Hd.m_block(h)))), U, Arr.C4.Nat.up(32n, 1n), Equal.sym(Nat, Arr.C4.Nat.up(32n, 1n), U, eU), hX)
  +eK = Equal.trans(Nat, U32.to_nat(Lw), 512n, Pk.lenn(BL.str_bytes(Hd.m_block(h))), hL, Equal.sym(Nat, Pk.lenn(BL.str_bytes(Hd.m_block(h))), 512n, lbS))
  +eS = Equal.trans(String, R15.bstr(T, U32.to_nat(Lw), t), R15.bstr(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), t), Hd.m_block(h), Equal.cong(Nat, String, z => R15.bstr(T, z, t), U32.to_nat(Lw), Pk.lenn(BL.str_bytes(Hd.m_block(h))), eK),
    Equal.trans(String, R15.bstr(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), t), RL50.bs2s(SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), U32.to_nat(t))), Hd.m_block(h), RL50.BSV(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), t, U32.to_nat(t), {==}, U, eU, hb),
      Equal.trans(String, RL50.bs2s(SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), U32.to_nat(t))), RL50.bs2s(BL.str_bytes(Hd.m_block(h))), Hd.m_block(h), Equal.cong(List<&2, U32>, String, l => RL50.bs2s(l), SK1.LA(T, Pk.lenn(BL.str_bytes(Hd.m_block(h))), U32.to_nat(t)), BL.str_bytes(Hd.m_block(h)), eLK), RL50.B2S(Hd.m_block(h)))))
  Equal.trans(Array<U32> & String, Ustar.bytes_str(Arr.AR.toArr(T), t, Lw), (Arr.AR.toArr(T), R15.bstr(T, U32.to_nat(Lw), t)), (Arr.AR.toArr(T), Hd.m_block(h)), RL50.BYS(T, t, Lw),
    Equal.cong(String, Array<U32> & String, z => (Arr.AR.toArr(T), z), R15.bstr(T, U32.to_nat(Lw), t), Hd.m_block(h), eS))
"""

out = []
P = out.append
P("""# GENERATED by proof/gen_rp7a.py (python3 proof/gen_rp7a.py > proof/rp7a.bend)
# bridge-paxrs, layer 7a: byte and arithmetic facts for rp7's SPX, the
# exit of tar x's streamed pax head read on the standard input.
#   EAK / T5N / DROPB: t + k does not wrap below the window's end; a stream
#     H ++ Y at t with |H| == 512 is Y at t + 512 (rl45 WJ's form).
#   MBm: str_bytes(m_block h) is SPEC's bsd_mblock (bs15 MBLK); RECSm: the
#     records are SPEC's (br6 RECS); HDEC: head h ++ Q is the x block, the
#     records, their padding, the member block, Q (bs_head HEADN).
#   ST1: FRONT's stream at t is, at t + 512, recs h ++ RSTR(h, Q) with
#     RSTR = PAD ++ m_block h ++ Q; PADEQ / PDROP: the padding's length is
#     padding(from_u32(XL h)) (cf2 PAD64), dropping it leaves m_block ++ Q.
#   MH2: the member block at t in the window (t + 512 <= n) reads back as
#     Hdr{a, name0, size0, kind, t, False} (bh11 MRS, as bh15 RHB's eH2);
#     NM / SZ: xname(h, name0) == path, xsz(h, size0) == size (bh15 EBM,
#     EZM copied); MSTR: bytes_str of its 512 bytes is m_block h (rl50 HSTR).
#   K120..K75: meta_kind(k) false gives each meta kind false; XG0: no
#     globals at d = 0; NBK: rp6's measure entry; SUB512.
#   pr .. ALNN, WJLP, EA: copies of ls17 (bridge-list) facts (ls17 imports
#     the heavy ls chain); ALN7: the member block's offset is 4-aligned.
#   CH / FU7 / PCL: fuel chains.
import Base
import ../core.bend as Tar
import ./sk1.bend as SK1
import ./rx0.bend as RX0
import ./rx6.bend as RX6
import ./rx15.bend as R15
import ./rx23.bend as R23
import ./rl37.bend as RL37
import ./rl38.bend as RL38
import ./rl41.bend as RL41
import ./rl42.bend as RL42
import ./rl43.bend as RL43
import ./rl45.bend as RL45
import ./rl48.bend as RL48
import ./rl49.bend as RL49
import ./rl50.bend as RL50
import ./rp3.bend as RP3
import ./rp6.bend as RP6
import ../../bend2-libs/ustar/SPEC.bend as U
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/u64/PROOF.bend as UP
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/packed.bend as Pk
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/proof-kit/divmod.bend as DM
import ../../bend2-libs/ustar/proof/cf2.bend as CF2
import ../../bend2-libs/ustar/proof/cf3.bend as CF3
import ../../bend2-libs/ustar/proof/sl.bend as SL
import ../../bend2-libs/ustar/proof/ux1.bend as X1
import ../../bend2-libs/ustar/proof/ux3.bend as X3
import ../../bend2-libs/ustar/proof/ux5.bend as X5
import ../../bend2-libs/ustar/proof/wb.bend as WB
import ../../bend2-libs/ustar/proof/head.bend as HE
import ../../bend2-libs/ustar/proof/bs5.bend as B5
import ../../bend2-libs/ustar/proof/bs15.bend as B15
import ../../bend2-libs/ustar/proof/bs_head.bend as BH
import ../../bend2-libs/ustar/proof/br4.bend as BR4
import ../../bend2-libs/ustar/proof/br5.bend as R5
import ../../bend2-libs/ustar/proof/br6.bend as R6
import ../../bend2-libs/ustar/proof/bh1.bend as H1
import ../../bend2-libs/ustar/proof/bh5.bend as H5
import ../../bend2-libs/ustar/proof/bh9.bend as H9
import ../../bend2-libs/ustar/proof/hok.bend as HK
import ../../bend2-libs/ustar/proof/bh10.bend as H10
import ../../bend2-libs/ustar/proof/bh11.bend as H11
import ../../bend2-libs/ustar/proof/bh12.bend as H12
""")

# ---------------------------------------------------------------- copies
P("# Copies (ls17, bridge-list; bh15 RPL, EBM, EZM)\n# ---------------------------------------------")
P(LS17A.rstrip() + "\n")
P("""def DDSUB(a: Nat, b: Nat) -> {Nat.sub(RL41.dd(a), RL41.dd(b)) == RL41.dd(Nat.sub(a, b)) : Nat}:
  match a b:
    case 0n y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      DDSUB(x, y)
""")
P(LS17B.rstrip() + "\n")
P(f"""# ls17 WJL from WJ's equalities only (the window and the stream left: base + t + |S| == |inp|)
def WJLP(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: {LU}, +S: {LU},
    +hJ: {{List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)) == S : {LU}}},
    +htn: {{Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{{}} : Bool}},
    +hB: {{Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{{}} : Bool}})
    -> {{Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), List.length(&2, U32, S)) == List.length(&2, U32, inp) : Nat}}:
""" + "\n".join("  " + l for l in WJLB.strip("\n").split("\n")) + "\n")
P(f"""# ls17 EA: t + pad (pad < 512, t <= n <= wcap) does not wrap
def EA(+t: U32, +n: U32, +pad: U32, +htn: {{Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{{}} : Bool}},
    +hN: {HN}, +hp: {{Nat.is_lt(U32.to_nat(pad), 512n) == True{{}} : Bool}})
    -> {{U32.to_nat((t + pad : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(pad)) : Nat}}:
  +B = Lk.Bd(18n)
  +hnB = Nt.le.lt(U32.to_nat(n), U32.to_nat(Tar.wcap()), B, hN, RL43.WB18())
  +htB = Nt.le.lt(U32.to_nat(t), U32.to_nat(n), B, Nt.nlt.le(U32.to_nat(t), U32.to_nat(n), htn), hnB)
  +h512 = Nt.lt.le1(512n, B, RL43.BDG(512, 18n, {{==}}, {{==}}))
  +hpB = Nt.lt.le(512n, U32.to_nat(pad), B, hp, h512)
  +h4 = Nt.lt.add2(U32.to_nat(t), B, U32.to_nat(pad), B, htB, Nt.lt.le1(U32.to_nat(pad), B, hpB))
  +h5 = Nt.lt.sub(Nat.add(B, B), Nat.double(B), {UP32}, Equal.sym(Nat, Nat.double(B), Nat.add(B, B), Nt.dbl.add(B)), Lk.Bd.lt(19n, {{==}}))
  Arr.BP.U.add(t, pad, Nt.lt.le(Nat.add(B, B), Nat.add(U32.to_nat(t), U32.to_nat(pad)), {UP32}, h4, Nt.lt.le1(Nat.add(B, B), {UP32}, h5)))
""")
P("""def RPL(k: Nat) -> {List.length(&2, U32, List.replicate(U32, k, 0)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.replicate(U32, p, 0)), p, RPL(p))
""")
P(EBMB.split("\n# a head with records")[0].rstrip() + "\n")

# ---------------------------------------------------------------- words, streams
t5 = "(t + 512 : U32)"
L = LL()
P(f"""# Words and streams
# -----------------

# t + k below the window's end does not wrap
def EAK(+t: U32, +n: U32, +k: U32, +hf: {HF('t', 'n', 'U32.to_nat(k)')}, +hN: {HN})
    -> {{U32.to_nat((t + k : U32)) == Nat.add(U32.to_nat(t), U32.to_nat(k)) : Nat}}:
  +hn = Nt.le.lt(U32.to_nat(n), U32.to_nat(Tar.wcap()), {UP32}, hN, Nt.u.val(Tar.wcap()))
  Arr.BP.U.add(t, k, Nt.le.lt(Nat.add(U32.to_nat(t), U32.to_nat(k)), U32.to_nat(n), {UP32}, Nt.nlt.le(Nat.add(U32.to_nat(t), U32.to_nat(k)), U32.to_nat(n), hf), hn))

# t + 512 <= n as rl45 WJ's htn
def T5N(+t: U32, +n: U32, +hf: {HF('t', 'n')}, +hN: {HN}) -> {{Nat.is_lt(U32.to_nat(n), U32.to_nat({t5})) == False{{}} : Bool}}:
  {tr('Bool', f'Nat.is_lt(U32.to_nat(n), U32.to_nat({t5}))', 'Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), 512n))', 'False{}',
      cong('Nat', 'Bool', 'z => Nat.is_lt(U32.to_nat(n), z)', f'U32.to_nat({t5})', 'Nat.add(U32.to_nat(t), 512n)', 'EAK(t, n, 512, hf, hN)'), 'hf')}

# (t + 512) - t is 512
def SUB512(+t: U32, +n: U32, +hf: {HF('t', 'n')}, +hN: {HN}) -> {{U32.to_nat(({t5} - t : U32)) == 512n : Nat}}:
  +ea = EAK(t, n, 512, hf, hN)
  +hge = {tr('Bool', f'Nat.is_lt(U32.to_nat({t5}), U32.to_nat(t))', 'Nat.is_lt(Nat.add(U32.to_nat(t), 512n), U32.to_nat(t))', 'False{}',
      cong('Nat', 'Bool', 'z => Nat.is_lt(z, U32.to_nat(t))', f'U32.to_nat({t5})', 'Nat.add(U32.to_nat(t), 512n)', 'ea'), 'RL49.NLA(U32.to_nat(t), 512n)')}
  {tr('Nat', f'U32.to_nat(({t5} - t : U32))', f'Nat.sub(U32.to_nat({t5}), U32.to_nat(t))', '512n', f'Arr.BP.U.sub({t5}, t, hge)',
      tr('Nat', f'Nat.sub(U32.to_nat({t5}), U32.to_nat(t))', 'Nat.sub(Nat.add(U32.to_nat(t), 512n), U32.to_nat(t))', '512n',
         cong('Nat', 'Nat', 'z => Nat.sub(z, U32.to_nat(t))', f'U32.to_nat({t5})', 'Nat.add(U32.to_nat(t), 512n)', 'ea'), 'SUBADD(U32.to_nat(t), 512n)'))}
""")
# DROPB chain
e1 = cong("Nat", LU, f"z => {DROP(L, 'z')}", f"U32.to_nat({t5})", "Nat.add(U32.to_nat(t), 512n)", "EAK(t, n, 512, hf, hN)")
e2 = sym(LU, DROP(DROP(L, "U32.to_nat(t)"), "512n"), DROP(L, "Nat.add(U32.to_nat(t), 512n)"), f"RL43.DD({L}, U32.to_nat(t), 512n)")
e3 = cong(LU, LU, f"z => {DROP('z', '512n')}", DROP(L, "U32.to_nat(t)"), BAPP("H", "Y"), "hJ")
e4 = cong(LU, LU, f"z => {DROP('z', '512n')}", BAPP("H", "Y"), APP("H", "Y"), "RL49.APL(H, Y)")
e5 = cong("Nat", LU, f"z => {DROP(APP('H', 'Y'), 'z')}", "512n", LEN("H"), sym("Nat", LEN("H"), "512n", "hl"))
e6 = "RL48.DRAPP(H, Y)"
RW5 = f"RL37.rw(T, {t5}, n)"
c6 = tr(LU, DROP(APP("H", "Y"), "512n"), DROP(APP("H", "Y"), LEN("H")), "Y", e5, e6)
c5 = tr(LU, DROP(BAPP("H", "Y"), "512n"), DROP(APP("H", "Y"), "512n"), "Y", e4, c6)
c4 = tr(LU, DROP(DROP(L, "U32.to_nat(t)"), "512n"), DROP(BAPP("H", "Y"), "512n"), "Y", e3, c5)
c3 = tr(LU, DROP(L, "Nat.add(U32.to_nat(t), 512n)"), DROP(DROP(L, "U32.to_nat(t)"), "512n"), "Y", e2, c4)
c2 = tr(LU, DROP(L, f"U32.to_nat({t5})"), DROP(L, "Nat.add(U32.to_nat(t), 512n)"), "Y", e1, c3)
c1 = tr(LU, APP(RW5, "B"), DROP(L, f"U32.to_nat({t5})"), "Y", sym(LU, DROP(L, f"U32.to_nat({t5})"), APP(RW5, "B"), f"RL48.DSPLIT(T, U32.to_nat({t5}), U32.to_nat(n), B, T5N(t, n, hf, hN))"), c2)
P(f"""# a stream H ++ Y at t (|H| == 512, t + 512 <= n) is Y at t + 512 (rl45 WJ's hJ)
def DROPB(+T: Arr.D.BT, +t: U32, +n: U32, +B: {LU}, +H: {LU}, +Y: {LU}, +hJ: {HJT('T', 't', 'n', 'B', BAPP('H', 'Y'))},
    +hl: {{{LEN('H')} == 512n : Nat}}, +hf: {HF('t', 'n')}, +hN: {HN}) -> {{{APP(RW5, 'B')} == Y : {LU}}}:
  {c1}
""")

# ---------------------------------------------------------------- the head's parts
b, R, XB, MB, PAD = parts("h")
SBM = "BL.str_bytes(Hd.m_block(h))"
SR = "BL.str_bytes(Hd.recs(h))"
SH = "BL.str_bytes(Hd.head(h))"
HE_ = f"{{List.is_empty(&2, U32, {R}) == False{{}} : Bool}}"
OKH = "+ok: {UT.h_okn(N, h) == True{} : Bool}"
bf, Rf, XBf, MBf_, PADf = parts(MH)
H_ = BAPP(XB, BAPP(R, BAPP(PAD, MB)))
eM = tr(LU, SH, f"U.bsd_head.if(List.is_empty(&2, U32, {R}), {b}, {R})", H_, "BH.HEADN(h, N, eN, ok)",
        tr(LU, f"U.bsd_head.if(List.is_empty(&2, U32, {R}), {b}, {R})", f"U.bsd_head.if(False{{}}, {b}, {R})", H_,
           cong("Bool", LU, f"z => U.bsd_head.if(z, {b}, {R})", f"List.is_empty(&2, U32, {R})", "False{}", "he"), f"CF3.LA3({XB}, {R}, {PAD}, {MB})"))
Q1 = BAPP(R, BAPP(PAD, BAPP(MB, "Q")))
HD = BAPP(XB, Q1)
P(f"""# The head's parts
# ----------------

# the member block's bytes are SPEC's
def MBl({FS}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}, ls: R5.Lens<path, uname, gname, link>) -> {{BL.str_bytes(Hd.m_block({MH})) == U.bsd_mblock(UT.spec_of({MH})) : {LU}}}:
  match ls:
    case R5.Lens{{+hp, +hu, +hg, +hl}}:
      +eS = Equal.sym(Nat, {UP32}, U, eU)
      +hP = Nt.lt.sub2(Nat.add(2048n, BH.LEN(BL.str_bytes(path))), U, {UP32}, eS, BH.P32(path, hp))
      +hP2 = Nt.lt.sub2(Nat.add(2048n, BH.LEN(BL.str_bytes(link))), U, {UP32}, eS, BH.P32(link, hl))
      B15.MBLK({FA}, U, eU, hP, Nt.lt.k(2048n, BH.LEN(BL.str_bytes(link)), U, hP2))

def MBf({FS}, {NOK}, +ok: {{UT.h_okn(N, {MH}) == True{{}} : Bool}}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}) -> {{BL.str_bytes(Hd.m_block({MH})) == U.bsd_mblock(UT.spec_of({MH})) : {LU}}}:
  MBl({FA}, U, eU, R6.OKL(N, eN, {FA}, ok))

def MBm(+h: Hd.Mh, {NOK}, {OKH}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}) -> {{{SBM} == {MB} : {LU}}}:
  match h:
    case Hd.Mh{{{', '.join('+' + a for a, _ in FLD)}}}:
      MBf({FA}, N, eN, ok, U, eU)

# the records' bytes are SPEC's
def RECSm(+h: Hd.Mh, {NOK}, {OKH}) -> {{{SR} == {R} : {LU}}}:
  match h:
    case Hd.Mh{{{', '.join('+' + a for a, _ in FLD)}}}:
      R6.RECS({MH}, N, eN, ok, RP3.PPL(path, uname, gname, link, {UP32}, {{==}}, R6.OKL(N, eN, {FA}, ok)))

# head h ++ Q: the x block, the records, their padding, the member block, Q
def HDEC(+h: Hd.Mh, {NOK}, {OKH}, +he: {HE_}, +Q: {LU}) -> {{{BAPP(SH, 'Q')} == {HD} : {LU}}}:
  +eM = {eM}
  {tr(LU, BAPP(SH, 'Q'), BAPP(H_, 'Q'), HD, cong(LU, LU, 'z => ' + BAPP('z', 'Q'), SH, H_, 'eM'), sym(LU, HD, BAPP(H_, 'Q'), f'X5.AS4({XB}, {R}, {PAD}, {MB}, Q)'))}

# the stream left after the records
def RSTR(+h: Hd.Mh, +Q: {LU}) -> {LU}:
  {BAPP(PAD, BAPP(SBM, 'Q'))}
""")
RS_ = "RSTR(h, Q)"
s1 = cong(LU, LU, f"z => {BAPP(R, BAPP(PAD, BAPP('z', 'Q')))}", MB, SBM, sym(LU, SBM, MB, "MBm(h, N, eN, ok, U, eU)"))
s2 = cong(LU, LU, f"z => {BAPP('z', RS_)}", R, SR, sym(LU, SR, R, "RECSm(h, N, eN, ok)"))
s3 = f"RL49.APL({SR}, {RS_})"
chain = tr(LU, Q1, BAPP(R, RS_), APP(SR, RS_), s1, tr(LU, BAPP(R, RS_), BAPP(SR, RS_), APP(SR, RS_), s2, s3))
P(f"""# FRONT's stream at t, at t + 512 (past the x block)
def ST1(+T: Arr.D.BT, +t: U32, +n: U32, +B: {LU}, +h: Hd.Mh, +Q: {LU}, {NOK}, {OKH}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}, +he: {HE_},
    +hJ: {HJT('T', 't', 'n', 'B', BAPP(SH, 'Q'))}, +hf: {HF('t', 'n')}, +hN: {HN})
    -> {{{APP(RW5, 'B')} == {APP(SR, RS_)} : {LU}}}:
  +hJ1 = {tr(LU, DROP(L, 'U32.to_nat(t)'), BAPP(SH, 'Q'), HD, 'hJ', 'HDEC(h, N, eN, ok, he, Q)')}
  {tr(LU, APP(RW5, 'B'), Q1, APP(SR, RS_), f'DROPB(T, t, n, B, {XB}, {Q1}, hJ1, H1.XBL({b}, {R}), hf, hN)', chain)}
""")
LPAD = f"U.pad512({LEN(R)})"
XL = "RP3.XL(h)"
l = f"U64.from_u32({XL})"
pad = f"Ustar.padding({l})"
P(f"""# the padding's length
def PADEQ(+h: Hd.Mh, {NOK}, {OKH}, +mk: {{RX0.mok(h) == True{{}} : Bool}}) -> {{U32.to_nat({pad}) == {LPAD} : Nat}}:
  {tr('Nat', f'U32.to_nat({pad})', f'U.pad512(U64.to_nat({l}))', LPAD, f'CF2.PAD64({l})',
      cong('Nat', 'Nat', 'z => U.pad512(z)', f'U64.to_nat({l})', LEN(R),
           tr('Nat', f'U64.to_nat({l})', f'Pk.lenn({R})', LEN(R), f'Lk.len.vd({R}, 18n, {{==}}, RP3.RLB(h, N, eN, ok, mk))', sym('Nat', LEN(R), f'Pk.lenn({R})', f'SL.LEN({R})'))))}

# the padding dropped
def PDROP(+h: Hd.Mh, +Z: {LU}, +pad: U32, +ep: {{U32.to_nat(pad) == {LPAD} : Nat}}) -> {{{DROP(BAPP(PAD, 'Z'), 'U32.to_nat(pad)')} == Z : {LU}}}:
  {tr(LU, DROP(BAPP(PAD, 'Z'), 'U32.to_nat(pad)'), DROP(APP(PAD, 'Z'), 'U32.to_nat(pad)'), 'Z',
      cong(LU, LU, 'z => ' + DROP('z', 'U32.to_nat(pad)'), BAPP(PAD, 'Z'), APP(PAD, 'Z'), f'RL49.APL({PAD}, Z)'),
      tr(LU, DROP(APP(PAD, 'Z'), 'U32.to_nat(pad)'), DROP(APP(PAD, 'Z'), LEN(PAD)), 'Z',
         cong('Nat', LU, 'z => ' + DROP(APP(PAD, 'Z'), 'z'), 'U32.to_nat(pad)', LEN(PAD), tr('Nat', 'U32.to_nat(pad)', LPAD, LEN(PAD), 'ep', sym('Nat', LEN(PAD), LPAD, f'RPL({LPAD})'))),
         f'RL48.DRAPP({PAD}, Z)'))}
""")

# ---------------------------------------------------------------- the member block read back
NM0 = f"X1.bs(U.path_of(U.bsd_mblock(UT.spec_of({MH}))))"
SZ0 = f"X3.zs(U.bsd_mblock(UT.spec_of({MH})))"
NAT_LETS = f"""  +m : Hd.Mh = {MH}
  +P = BL.str_bytes(path)
  +neg = UT.mt_neg(mtime)
  +sec = UT.mt_mag(neg, mtime)
  +Z = U64.to_nat(size)
  +mo = U32.to_nat(mode)
  +ui = U32.to_nat(uid)
  +gi = U32.to_nat(gid)
  +nn = U32.to_nat(ns)
  +un = BL.str_bytes(uname)
  +gn = BL.str_bytes(gname)
  +lk = BL.str_bytes(link)
  +mj = U32.to_nat(maj)
  +mi = U32.to_nat(min)
  +b : U.BHead = U.BHead{{P, kind, mo, ui, gi, Z, neg, sec, nn, un, gn, lk, mj, mi}}
  +EN = U.entry_name(P, List.length(&2, U32, P), False{{}})
  +LKF = U.bpick(Nat.is_lt(100n, List.length(&2, U32, lk)), U.LONGLINK(U32.is_eq(kind, 49)), lk)
  +dv = U.is_dev(kind)
"""
SBf = f"BL.str_bytes(Hd.m_block({MH}))"
HDR = lambda nm, sz: f"Ustar.Hdr{{Arr.AR.toArr(T), {nm}, {sz}, kind, t, False{{}}}}"
P(f"""# The member block read back
# --------------------------

# the member block at t in a window holding its 512 bytes (bh15 RHB's eH2)
def MH2f(+T: Arr.D.BT, +t: U32, +n: U32, +B: {LU}, +Q: {LU}, {FS},
    +hJ: {HJT('T', 't', 'n', 'B', BAPP(SBf, 'Q'))}, +hf: {HF('t', 'n')}, +hN: {HN}, +q: Nat, +eq: {{U32.to_nat(t) == RL41.dd(q) : Nat}},
    {NOK}, +ok: {{UT.h_okn(N, {MH}) == True{{}} : Bool}}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}, +he: {{List.is_empty(&2, U32, U.bsd_recs(UT.spec_of({MH}))) == False{{}} : Bool}})
    -> {{Ustar.header_at(Arr.AR.toArr(T), t, n) == {HDR(NM0, SZ0)} : Ustar.Hdr}}:
{NAT_LETS}  +R = U.bsd_recs(b)
  +XB = U.bsd_xblock(b, R)
  +MB = U.bsd_mblock(b)
  +PAD = List.replicate(U32, U.pad512(List.length(&2, U32, R)), 0)
  +H = BL.app(XB, BL.app(R, BL.app(PAD, MB)))
  +HB = BL.str_bytes(Hd.head(m))
  +eM = Equal.trans(List<&2, U32>, HB, U.bsd_head.if(List.is_empty(&2, U32, R), b, R), H, BH.HEADN(m, N, eN, ok), Equal.trans(List<&2, U32>, U.bsd_head.if(List.is_empty(&2, U32, R), b, R), U.bsd_head.if(False{{}}, b, R), H, Equal.cong(Bool, List<&2, U32>, z => U.bsd_head.if(z, b, R), List.is_empty(&2, U32, R), False{{}}, he), CF3.LA3(XB, R, PAD, MB)))
  +hby = Equal.trans(Bool, BL.bytes_ok(H), BL.bytes_ok(HB), True{{}}, Equal.cong(List<&2, U32>, Bool, z => BL.bytes_ok(z), H, HB, Equal.sym(List<&2, U32>, HB, H, eM)), Equal.trans(Bool, BL.bytes_ok(HB), BL.chars_ok(Hd.head(m)), True{{}}, Equal.sym(Bool, BL.chars_ok(Hd.head(m)), BL.bytes_ok(HB), H5.CB(Hd.head(m))), H5.HBYTES(m, N, eN, ok)))
  +hbH = Equal.trans(Bool, U.is_bytes(H), BL.bytes_ok(H), True{{}}, H10.IBB(H), hby)
  +hbT = X1.IB.r(XB, BL.app(R, BL.app(PAD, MB)), hbH)
  +hbMB = X1.IB.r(PAD, MB, X1.IB.r(R, BL.app(PAD, MB), hbT))
  +lbM = Equal.trans(Nat, Pk.lenn(MB), List.length(&2, U32, MB), 512n, Equal.sym(Nat, List.length(&2, U32, MB), Pk.lenn(MB), SL.LEN(MB)), H1.MBL(b))
  +SB = {SBf}
  +hJ2 = Equal.trans(List<&2, U32>, {DROP(L, 'U32.to_nat(t)')}, BL.app(SB, Q), BL.app(MB, Q), hJ, Equal.cong(List<&2, U32>, List<&2, U32>, z => BL.app(z, Q), SB, MB, MBf({FA}, N, eN, ok, U, eU)))
  +hfM = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(MB))), Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), 512n)), False{{}},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), z)), Pk.lenn(MB), 512n, lbM), hf)
  +W = List.take(&2, U32, Q, Nat.sub(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn(MB))))
  +pre = SK1.LA(T, U32.to_nat(t), 0n)
  +eW = RL49.WB(T, t, n, B, BL.app(MB, Q), MB, Q, hJ2, {{==}}, hfM)
  +L = U32.to_nat(n)
  +xs = WB.WL(T, L, 0n)
  +Un = BL.unpack(Arr.AR.toArr(T), n)
  +eU = WB.UNW(T, n)
  +hx = Equal.trans(List<&2, U32>, xs, Un, BL.app(pre, BL.app(MB, W)), Equal.sym(List<&2, U32>, Un, xs, eU), eW)
  +bigx = Equal.trans(Bool, BL.large(xs), BL.large(Un), True{{}}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), xs, Un, Equal.sym(List<&2, U32>, Un, xs, eU)), RL49.BIG(T, n, hN, BL.pow2(30n), {{==}}, {{==}}))
  +eL = WB.WL.len(T, L, 0n)
  +ht = Equal.cong(Nat, List<&2, U32>, z => WB.WL(T, z, 0n), Pk.lenn(xs), L, eL)
  +hoff = Equal.sym(Nat, Pk.lenn(pre), U32.to_nat(t), Equal.trans(Nat, Pk.lenn(pre), List.length(&2, U32, pre), U32.to_nat(t), RL49.LL(pre), RL42.LA_LEN(T, U32.to_nat(t), 0n)))
  +hQ = Equal.trans(Nat, Nat.double(Nat.double(q)), U32.to_nat(t), Pk.lenn(pre), Equal.sym(Nat, U32.to_nat(t), RL41.dd(q), eq), hoff)
  +hM2 = H12.BPAST(pre, MB, W, xs, hx, H1.MBL(b))
  +e1 = H11.MRS(Words.depth_for(((BL.len(xs) >> 2n) + 3 : U32)), Lk.OUT.e(xs, bigx), Lk.OUT.e2(xs, bigx), xs, T, ht, Lk.OUT.room(xs, bigx), pre, U.split(U.bpick(U.path_pax(P), EN, P)), U.f_id(mo), U.f_id(ui), U.f_id(gi), U.f_size(Z), U.f_mtime(neg, sec), kind, LKF, un, gn, U.bpick(dv, U.f_id(mj), U.ZDEV()), U.bpick(dv, U.f_id(mi), U.ZDEV()), H1.FIDL(mo), H1.FIDL(ui), H1.FIDL(gi), H1.FSZL(Z), H1.FMTL(neg, sec), H11.BPL(dv, mj), H11.BPL(dv, mi), W, hx, t, hoff, q, hQ, n, Equal.sym(Nat, Pk.lenn(xs), L, eL), hM2, hbMB)
  +eB : {{b == UT.spec_of({MH}) : U.BHead}} = {{==}}
  Equal.trans(Ustar.Hdr, Ustar.header_at(Arr.AR.toArr(T), t, n), {HDR('X1.bs(U.path_of(MB))', 'X3.zs(MB)')}, {HDR(NM0, SZ0)}, e1,
    Equal.cong(U.BHead, Ustar.Hdr, z => {HDR('X1.bs(U.path_of(U.bsd_mblock(z)))', 'X3.zs(U.bsd_mblock(z))')}, b, UT.spec_of({MH}), eB))

# the walked name: the path (h's when it needs a record, the block's otherwise: EBM)
def NMc(c: Bool, +path: String, +name0: String, hn: {{c == False{{}} : Bool}} -> {{name0 == path : String}}) -> {{Ustar.pick_s(c, path, name0) == path : String}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      hn({{==}})

def NMf({FS}, {NOK}, +ok: {{UT.h_okn(N, {MH}) == True{{}} : Bool}}) -> {{R23.xname({MH}, {NM0}) == path : String}}:
{NAT_LETS}  +hz = H9.NZS(path, HK.NC(N, path, HK.SP(N, {FA}, ok)))
  +pp0 = RP3.PPL(path, uname, gname, link, {UP32}, {{==}}, R6.OKL(N, eN, {FA}, ok))
  +NB = {NM0}
  NMc(Hd.path_pax(path), path, NB, e =>
    Equal.trans(String, NB, RL50.bs2s(BL.str_bytes(NB)), path, Equal.sym(String, RL50.bs2s(BL.str_bytes(NB)), NB, RL50.B2S(NB)),
      Equal.trans(String, RL50.bs2s(BL.str_bytes(NB)), RL50.bs2s(P), path,
        Equal.cong(List<&2, U32>, String, z => RL50.bs2s(z), BL.str_bytes(NB), P,
          EBM(P, EN, mo, ui, gi, Z, neg, sec, kind, LKF, un, gn, dv, mj, mi, hz, Equal.trans(Bool, U.path_pax(P), Hd.path_pax(path), False{{}}, Equal.sym(Bool, Hd.path_pax(path), U.path_pax(P), pp0), e))),
        RL50.B2S(path))))

def NM(+h: Hd.Mh, {NOK}, {OKH}) -> {{R23.xname(h, X1.bs(U.path_of({MB}))) == UT.mh_path(h) : String}}:
  match h:
    case Hd.Mh{{{', '.join('+' + a for a, _ in FLD)}}}:
      NMf({FA}, N, eN, ok)

# the walked size: the size (h's when it needs a record, the block's otherwise: EZM)
def SZc(c: Bool, +size: U64.U64, +size0: U64.U64, hn: {{c == False{{}} : Bool}} -> {{size0 == size : U64.U64}}) -> {{Bool.pick(U64.U64, c, size, size0) == size : U64.U64}}:
  match c:
    case True{{}}:
      {{==}}
    case False{{}}:
      hn({{==}})

def SZf({FS}) -> {{R23.xsz({MH}, {SZ0}) == size : U64.U64}}:
{NAT_LETS}  +OF = U.ofits(11n, U64.to_nat(size))
  SZc(Hd.size_big(size), size, {SZ0}, e =>
    EZM(P, EN, mo, ui, gi, size, neg, sec, kind, LKF, un, gn, dv, mj, mi,
      Nt.not.f(OF, Equal.sym(Bool, Bool.not(OF), False{{}}, Equal.trans(Bool, Bool.not(OF), Hd.size_big(size), False{{}}, Equal.sym(Bool, Hd.size_big(size), Bool.not(OF), BR4.SZB(size)), e)))))

def SZ(+h: Hd.Mh) -> {{R23.xsz(h, X3.zs({MB})) == UT.mh_size(h) : U64.U64}}:
  match h:
    case Hd.Mh{{{', '.join('+' + a for a, _ in FLD)}}}:
      SZf({FA})

# the member block's read: header_at of it
def MH2(+T: Arr.D.BT, +t: U32, +n: U32, +B: {LU}, +Q: {LU}, +h: Hd.Mh,
    +hJ: {HJT('T', 't', 'n', 'B', BAPP(SBM, 'Q'))}, +hf: {HF('t', 'n')}, +hN: {HN}, +q: Nat, +eq: {{U32.to_nat(t) == RL41.dd(q) : Nat}},
    {NOK}, {OKH}, +U: Nat, +eU: {{Arr.C4.Nat.up(32n, 1n) == U : Nat}}, +he: {HE_})
    -> {{Ustar.header_at(Arr.AR.toArr(T), t, n) == Ustar.Hdr{{Arr.AR.toArr(T), X1.bs(U.path_of({MB})), X3.zs({MB}), UT.mh_kind(h), t, False{{}}}} : Ustar.Hdr}}:
  match h:
    case Hd.Mh{{{', '.join('+' + a for a, _ in FLD)}}}:
      MH2f(T, t, n, B, Q, {FA}, hJ, hf, hN, q, eq, N, eN, ok, U, eU, he)

# the member block's 512 bytes as x_begin takes them (rl50 HSTR's twin)
def MSTR(+T: Arr.D.BT, +t: U32, +n: U32, +B: {LU}, +Q: {LU}, +h: Hd.Mh,
    +hJ: {HJT('T', 't', 'n', 'B', BAPP(SBM, 'Q'))}, +hf: {HF('t', 'n')}, +hN: {HN},
    +Lw: U32, +hL: {{U32.to_nat(Lw) == 512n : Nat}}, +U: Nat, +eU: {{{UP32} == U : Nat}})
    -> {{Ustar.bytes_str(Arr.AR.toArr(T), t, Lw) == (Arr.AR.toArr(T), Hd.m_block(h)) : Array<U32> & String}}:
  +lbS = Equal.trans(Nat, Pk.lenn({SBM}), List.length(&2, U32, {SBM}), 512n, Equal.sym(Nat, List.length(&2, U32, {SBM}), Pk.lenn({SBM}), SL.LEN({SBM})),
    Equal.trans(Nat, List.length(&2, U32, {SBM}), String.length(Hd.m_block(h)), 512n, B5.SNL(Hd.m_block(h)), RX6.MBL(h)))
  +hfH = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), Pk.lenn({SBM}))), Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), 512n)), False{{}},
    Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), z)), Pk.lenn({SBM}), 512n, lbS), hf)
""" + MSTRB.rstrip("\n") + "\n")

# ---------------------------------------------------------------- kinds, globals
OR = lambda a, b: f"Bool.or({a}, {b})"
k0 = "U32.is_eq(k, Ustar.more_kind())"
kk = {c: f"U32.is_eq(k, {c})" for c in (120, 103, 76, 75)}
o1 = OR(k0, kk[120]); o2 = OR(o1, kk[103]); o3 = OR(o2, kk[76])
KH = "+k: U32, +hm: {Tar.meta_kind(k) == False{} : Bool}"
P(f"""# Kinds, globals
# --------------
def K75({KH}) -> {{{kk[75]} == False{{}} : Bool}}:
  Nt.ORR({o3}, {kk[75]}, hm)

def K76({KH}) -> {{{kk[76]} == False{{}} : Bool}}:
  Nt.ORR({o2}, {kk[76]}, Nt.ORL({o3}, {kk[75]}, hm))

def K103({KH}) -> {{{kk[103]} == False{{}} : Bool}}:
  Nt.ORR({o1}, {kk[103]}, Nt.ORL({o2}, {kk[76]}, Nt.ORL({o3}, {kk[75]}, hm)))

def K120({KH}) -> {{{kk[120]} == False{{}} : Bool}}:
  Nt.ORR({k0}, {kk[120]}, Nt.ORL({o1}, {kk[103]}, Nt.ORL({o2}, {kk[76]}, Nt.ORL({o3}, {kk[75]}, hm))))

# the member block alone (d = 0) has no globals
def XG0(+gs: String, +x: Tar.Xs) -> {{Tar.xs_globals(gs, 0, x) == x : Tar.Xs}}:
  match x:
    case Tar.Xs{{+on, +stk, +defer, +root, +bad, +slash, +at, +kv, +cu, +cg, +uw, +gw, +gk}}:
      {{==}}
""")

# ---------------------------------------------------------------- fuel
def LT(a, b): return f"{{Nat.is_lt({a}, {b}) == True{{}} : Bool}}"
P(f"""# Fuel
# ----
# budgets: hc 6 + A < w0 (A = k5(k), rp6 RS's cost), r1 w0 < A + wa (RS),
# r2 wa < 2 + wb (READYq), r3 wb < 2 + w3 (MHN), r4 w3 < 2 + (1 + wf) (READYq)

# RS's hL
def PCL(+A: Nat, +w: Nat, +h: {LT('6n+A', 'w')}) -> {LT('2n+A', 'w')}:
  Nt.le.lt(2n+A, 6n+A, w, Nt.le.addl(4n, A), h)

# room for the first READYq (rl29 KZF at d = 0)
def POS1(+A: Nat, +w0: Nat, +wa: Nat, +hc: {LT('6n+A', 'w0')}, +r1: {LT('w0', 'Nat.add(A, wa)')}) -> {LT('6n', 'wa')}:
  +h0 = Nt.lt.rw(Nat.add(A, 6n), 6n+A, w0, Nt.add.comm(A, 6n), hc)
  Nt.lt.addl.inv(A, 6n, wa, Nt.lt.le2(Nat.add(A, 6n), w0, Nat.add(A, wa), h0, Nt.lt.le1(w0, Nat.add(A, wa), r1)))

def POS0(+w: Nat, +h: {LT('6n', 'w')}) -> {LT('1n', '1n+w')}:
  Nt.lt.le2(0n, 6n, w, {{==}}, Nt.lt.le1(6n, w, h))

# room for the second READYq
def POS2(+wa: Nat, +wb: Nat, +w3: Nat, +p1: {LT('6n', 'wa')}, +r2: {LT('wa', '2n+wb')}, +r3: {LT('wb', '2n+w3')}) -> {LT('1n', '1n+w3')}:
  +h = Nt.lt.le2(6n, wa, 4n+w3, p1, Nt.lt.le1(wa, 4n+w3, Nt.lt.le2(wa, 2n+wb, 4n+w3, r2, Nt.lt.le1(2n+wb, 4n+w3, r3))))
  Nt.lt.le2(0n, 2n, w3, {{==}}, Nt.lt.le1(2n, w3, h))

# a fuel drop of MHEAD (f < 1 + f2) in lw
def FL1(+f: Nat, +f2: Nat, +O: Nat, +h: {LT('f', '1n+f2')}) -> {LT('1n+Nat.add(f, O)', '2n+Nat.add(f2, O)')}:
  Nt.lt.add2(f, 1n+f2, O, O, h, Nt.le.refl(O))

# the whole: w0 < 1 + (6 + A) + wf
def FIN(+A: Nat, +w0: Nat, +wa: Nat, +wb: Nat, +w3: Nat, +wf: Nat, +r1: {LT('w0', 'Nat.add(A, wa)')}, +r2: {LT('wa', '2n+wb')}, +r3: {LT('wb', '2n+w3')}, +r4: {LT('w3', '3n+wf')})
    -> {LT('w0', '1n+Nat.add(6n+A, wf)')}:
  +ha = Nt.lt.le2(wa, 2n+wb, 7n+wf, r2, Nt.lt.le1(2n+wb, 7n+wf, Nt.lt.le2(wb, 2n+w3, 5n+wf, r3, Nt.lt.le1(2n+w3, 5n+wf, r4))))
  +h = Nt.lt.le2(w0, Nat.add(A, wa), Nat.add(A, 7n+wf), r1, Nt.lt.le1(Nat.add(A, wa), Nat.add(A, 7n+wf), Nt.lt.addl(A, wa, 7n+wf, ha)))
  +e1 = {tr('Nat', 'Nat.add(A, 7n+wf)', 'Nat.add(7n+wf, A)', '7n+Nat.add(A, wf)', 'Nt.add.comm(A, 7n+wf)', cong('Nat', 'Nat', 'z => 7n+z', 'Nat.add(wf, A)', 'Nat.add(A, wf)', 'Nt.add.comm(wf, A)'))}
  Nt.lt.sub2(w0, 1n+Nat.add(6n+A, wf), Nat.add(A, 7n+wf), {sym('Nat', 'Nat.add(A, 7n+wf)', '7n+Nat.add(A, wf)', 'e1')}, h)

# rp6 RS's hk at k = 2 + double(L)
def NBK(b: Bool, +X: Nat) -> {LT('Nat.add(RP6.nb(b), X)', '2n+X')}:
  match b:
    case True{{}}:
      Nt.lt.succ(X, 1n+X, Nt.lt.self(X))
    case False{{}}:
      Nt.lt.self(X)
""")

# ---------------------------------------------------------------- alignment
def ADD(a, b): return f"Nat.add({a}, {b})"
DD = lambda x: f"RL41.dd({x})"
q128 = "Nat.add(128n, q)"

def ln(x): return f"List.length(&2, U32, {x})"
def add(a, b): return f"Nat.add({a}, {b})"
XLl = "U64.from_u32(RP3.XL(h))"
Al = f"U64.to_nat({XLl})"
Bp = f"U32.to_nat(Ustar.padding({XLl}))"
REP = "List.replicate(U32, U.pad512(List.length(&2, U32, U.bsd_recs(UT.spec_of(h)))), 0)"
SR = "BL.str_bytes(Hd.recs(h))"
SM = "BL.str_bytes(Hd.m_block(h))"
bcd = "BL.app(b, BL.app(c, d))"
P(f"""# Stream lengths
# --------------

# ce22 FU: a U32 widened keeps its value
def FU32(+v: U32) -> {{U64.to_nat(U64.from_u32(v)) == U32.to_nat(v) : Nat}}:
  {{==}}

def LEN3(+a: {LU}, +b: {LU}, +c: {LU}, +d: {LU}, +A: Nat, +B: Nat, +C: Nat,
    +ea: {{{ln('a')} == A : Nat}}, +eb: {{{ln('b')} == B : Nat}}, +ec: {{{ln('c')} == C : Nat}})
    -> {{{ln(f'List.append(&2, U32, a, {bcd})')} == {add(add('A', 'B'), add('C', ln('d')))} : Nat}}:
  +eX = {tr('Nat', ln('BL.app(c, d)'), ln('List.append(&2, U32, c, d)'), add(ln('c'), ln('d')), cong(LU, 'Nat', f"z => {ln('z')}", 'BL.app(c, d)', 'List.append(&2, U32, c, d)', 'RL49.APL(c, d)'), 'RL38.LEN_APP(c, d)')}
  +eY = {tr('Nat', ln(bcd), ln('List.append(&2, U32, b, BL.app(c, d))'), add(ln('b'), ln('BL.app(c, d)')), cong(LU, 'Nat', f"z => {ln('z')}", bcd, 'List.append(&2, U32, b, BL.app(c, d))', 'RL49.APL(b, BL.app(c, d))'), 'RL38.LEN_APP(b, BL.app(c, d))')}
  +V0 = {add(ln('a'), ln(bcd))}
  +V1 = {add(ln('a'), add(ln('b'), ln('BL.app(c, d)')))}
  +V2 = {add(ln('a'), add(ln('b'), add(ln('c'), ln('d'))))}
  +V3 = {add('A', add(ln('b'), add(ln('c'), ln('d'))))}
  +V4 = {add('A', add('B', add(ln('c'), ln('d'))))}
  +V5 = {add('A', add('B', add('C', ln('d'))))}
  +e1 = {cong('Nat', 'Nat', f"z => {add(ln('a'), 'z')}", ln(bcd), add(ln('b'), ln('BL.app(c, d)')), 'eY')}
  +e2 = {cong('Nat', 'Nat', f"z => {add(ln('a'), add(ln('b'), 'z'))}", ln('BL.app(c, d)'), add(ln('c'), ln('d')), 'eX')}
  +e3 = {cong('Nat', 'Nat', f"z => {add('z', add(ln('b'), add(ln('c'), ln('d'))))}", ln('a'), 'A', 'ea')}
  +e4 = {cong('Nat', 'Nat', f"z => {add('A', add('z', add(ln('c'), ln('d'))))}", ln('b'), 'B', 'eb')}
  +e5 = {cong('Nat', 'Nat', f"z => {add('A', add('B', add('z', ln('d'))))}", ln('c'), 'C', 'ec')}
  +e6 = {sym('Nat', add(add('A', 'B'), add('C', ln('d'))), 'V5', f"Arr.C4.Nat.add_assoc(A, B, {add('C', ln('d'))})")}
  {tr('Nat', ln(f'List.append(&2, U32, a, {bcd})'), 'V0', add(add('A', 'B'), add('C', ln('d'))), f"RL38.LEN_APP(a, {bcd})",
      tr('Nat', 'V0', 'V1', add(add('A', 'B'), add('C', ln('d'))), 'e1',
        tr('Nat', 'V1', 'V2', add(add('A', 'B'), add('C', ln('d'))), 'e2',
          tr('Nat', 'V2', 'V3', add(add('A', 'B'), add('C', ln('d'))), 'e3',
            tr('Nat', 'V3', 'V4', add(add('A', 'B'), add('C', ln('d'))), 'e4',
              tr('Nat', 'V4', 'V5', add(add('A', 'B'), add('C', ln('d'))), 'e5', 'e6'))))))}

# the stream at the x block's end: recs ++ pad ++ member block ++ Q
def ELS(+h: Hd.Mh, +Q: {LU}, {NOK}, {OKH}, +mk: {{RX0.mok(h) == True{{}} : Bool}})
    -> {{{ln(f'List.append(&2, U32, {SR}, RSTR(h, Q))')} == {add(add(Al, Bp), add('512n', ln('Q')))} : Nat}}:
  +ea = {tr('Nat', ln(SR), 'String.length(Hd.recs(h))', Al, 'B5.SNL(Hd.recs(h))', sym('Nat', Al, 'String.length(Hd.recs(h))', tr('Nat', Al, 'U32.to_nat(RP3.XL(h))', 'String.length(Hd.recs(h))', 'FU32(RP3.XL(h))', 'RP3.XLN(h, N, eN, ok, mk)')))}
  +eb = {tr('Nat', ln(REP), 'U.pad512(List.length(&2, U32, U.bsd_recs(UT.spec_of(h))))', Bp, 'RPL(U.pad512(List.length(&2, U32, U.bsd_recs(UT.spec_of(h)))))', sym('Nat', Bp, 'U.pad512(List.length(&2, U32, U.bsd_recs(UT.spec_of(h))))', 'PADEQ(h, N, eN, ok, mk)'))}
  +ec = {tr('Nat', ln(SM), 'String.length(Hd.m_block(h))', '512n', 'B5.SNL(Hd.m_block(h))', 'RX6.MBL(h)')}
  LEN3({SR}, {REP}, {SM}, Q, {Al}, {Bp}, 512n, ea, eb, ec)

# the pad's alignment: (l + pad) + 0 == dd(q4(l + pad))
def EPAD(+l: U64.U64) -> {{{add(add('U64.to_nat(l)', 'U32.to_nat(Ustar.padding(l))'), '0n')} == RL41.dd(Pk.q4({add('U64.to_nat(l)', 'U32.to_nat(Ustar.padding(l))')})) : Nat}}:
  +D = {add('U64.to_nat(l)', 'U32.to_nat(Ustar.padding(l))')}
  {tr('Nat', add('D', '0n'), 'D', 'RL41.dd(Pk.q4(D))', 'RL49.ADDZ(D)', sym('Nat', 'RL41.dd(Pk.q4(D))', 'D', 'HE.PADW(l)'))}
""")

P(f"""# Alignment
# ---------

# the member block's offset X: from the stream at the x block's end (base, t + 512 with
# T1 == t + 512, LS == Dn + (512 + LQ), Dn a multiple of 4) and at the member block's end
# (base3, T3 == X + 512, LQ): X is a multiple of 4
def ALN7(+qb: Nat, +q: Nat, +qb3: Nat, +qp: Nat, +A: Nat, +T1: Nat, +Tt: Nat, +A3: Nat, +X: Nat, +T3: Nat, +LS: Nat, +Dn: Nat, +LQ: Nat, +I: Nat,
    +eA: {{A == {DD('qb')} : Nat}}, +eT1: {{T1 == Nat.add(Tt, 512n) : Nat}}, +eTt: {{Tt == {DD('q')} : Nat}}, +eA3: {{A3 == {DD('qb3')} : Nat}},
    +eT3: {{T3 == Nat.add(X, 512n) : Nat}}, +eLS: {{LS == Nat.add(Dn, Nat.add(512n, LQ)) : Nat}}, +ep: {{Nat.add(Dn, 0n) == {DD('qp')} : Nat}},
    +e1: {{Nat.add(Nat.add(A, T1), LS) == I : Nat}}, +e3: {{Nat.add(Nat.add(A3, T3), LQ) == I : Nat}})
    -> {{X == {DD(f"Nat.sub(Nat.add(Nat.add(qb, {q128}), qp), qb3)")} : Nat}}:
  +eT1b = {tr('Nat', 'T1', 'Nat.add(Tt, 512n)', DD(q128), 'eT1', tr('Nat', 'Nat.add(Tt, 512n)', ADD(DD('q'), '512n'), DD(q128), cong('Nat', 'Nat', 'z => Nat.add(z, 512n)', 'Tt', DD('q'), 'eTt'), f"Arr.C4.Nat.add_comm({DD('q')}, 512n)"))}
  +c1 = {cong('Nat', 'Nat', 'z => Nat.add(Nat.add(z, T1), LS)', 'A', DD('qb'), 'eA')}
  +c2 = {cong('Nat', 'Nat', f"z => Nat.add(Nat.add({DD('qb')}, z), LS)", 'T1', DD(q128), 'eT1b')}
  +c3 = {cong('Nat', 'Nat', f"z => Nat.add(Nat.add({DD('qb')}, {DD(q128)}), z)", 'LS', 'Nat.add(Dn, Nat.add(512n, LQ))', 'eLS')}
  +W1 = Nat.add(Nat.add({DD('qb')}, {DD(q128)}), Nat.add(Dn, Nat.add(512n, LQ)))
  +e1x = {tr('Nat', 'W1', 'Nat.add(Nat.add(A, T1), LS)', 'I', sym('Nat', 'Nat.add(Nat.add(A, T1), LS)', 'W1', tr('Nat', 'Nat.add(Nat.add(A, T1), LS)', f"Nat.add(Nat.add({DD('qb')}, T1), LS)", 'W1', 'c1', tr('Nat', f"Nat.add(Nat.add({DD('qb')}, T1), LS)", f"Nat.add(Nat.add({DD('qb')}, {DD(q128)}), LS)", 'W1', 'c2', 'c3'))), 'e1')}
  +d3 = {DD('qb3')}
  +f1 = {cong('Nat', 'Nat', 'z => Nat.add(Nat.add(z, T3), LQ)', 'A3', 'd3', 'eA3')}
  +f2 = {cong('Nat', 'Nat', 'z => Nat.add(Nat.add(d3, z), LQ)', 'T3', 'Nat.add(X, 512n)', 'eT3')}
  +f3 = {cong('Nat', 'Nat', 'z => Nat.add(z, LQ)', 'Nat.add(d3, Nat.add(X, 512n))', 'Nat.add(Nat.add(d3, X), 512n)', sym('Nat', 'Nat.add(Nat.add(d3, X), 512n)', 'Nat.add(d3, Nat.add(X, 512n))', 'Arr.C4.Nat.add_assoc(d3, X, 512n)'))}
  +f4 = Arr.C4.Nat.add_assoc(Nat.add(d3, X), 512n, LQ)
  +W2 = Nat.add(Nat.add(d3, X), Nat.add(512n, LQ))
  +e2x = {tr('Nat', 'W2', 'Nat.add(Nat.add(A3, T3), LQ)', 'I', sym('Nat', 'Nat.add(Nat.add(A3, T3), LQ)', 'W2',
      tr('Nat', 'Nat.add(Nat.add(A3, T3), LQ)', 'Nat.add(Nat.add(d3, T3), LQ)', 'W2', 'f1',
         tr('Nat', 'Nat.add(Nat.add(d3, T3), LQ)', 'Nat.add(Nat.add(d3, Nat.add(X, 512n)), LQ)', 'W2', 'f2',
            tr('Nat', 'Nat.add(Nat.add(d3, Nat.add(X, 512n)), LQ)', 'Nat.add(Nat.add(Nat.add(d3, X), 512n), LQ)', 'W2', 'f3', 'f4')))), 'e3')}
  {tr('Nat', 'X', 'Nat.add(X, 0n)', DD(f"Nat.sub(Nat.add(Nat.add(qb, {q128}), qp), qb3)"), sym('Nat', 'Nat.add(X, 0n)', 'X', 'RL49.ADDZ(X)'),
      f"ALNN(qb, {q128}, qb3, qp, X, Dn, Nat.add(512n, LQ), 0n, I, e1x, e2x, ep)")}
""")
print("\n".join(out))
