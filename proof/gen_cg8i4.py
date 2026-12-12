#!/usr/bin/env python3
# python3 proof/gen_cg8i4.py [cg8i5] > proof/cg8i4.bend (cg8i5.bend)   (bridge-gzo 28)
# cg8i4.bend.in (or cg8i5.bend.in) with its parameter-list macros expanded.
import os, sys

C0 = "CE19.C0(level, threads)"
D0 = f"U32.to_nat(Tar.cfg_depth({C0}))"
L0 = "CE19.L0(level, threads)"
L1 = "CG5C.L1(level, threads)"

def bl(L):
    return f"{{Nat.is_lt(Nat.add(16n, U32.to_nat({L})), Lk.Bd({D0})) == True{{}} : Bool}}"

# ZSTPT's hypotheses after B64 (cg8i0 order)
H = [
  ("eU", "{U64.up(32n, 1n) == U : Nat}"), ("eB", "{U64.up(64n, 1n) == B64 : Nat}"), ("e40", "{U64.up(40n, 1n) == B40 : Nat}"),
  ("hsm", "{Nat.is_lt(List.length(&2, Fs.Xe, M.entries(w, roots0)), U) == True{} : Bool}"),
  ("hnl", "{Sm.nl_ok(Fs.nodes(w), Fs.nodes(w), 0n, U) == True{} : Bool}"),
  ("hnlen", "{Nat.is_lt(M.nlen(Fs.nodes(w)), 1n+B64) == True{} : Bool}"),
  ("hsz", "{Sm.sz_ok(Fs.nodes(w), B64) == True{} : Bool}"),
  ("hno", "{M.nodes_ok(Fs.nodes(w), Fs.nodes(w), 0n, Fs.root(w)) == True{} : Bool}"),
  ("hcd", "{M.is_dir(M.nget(Fs.nodes(w), Fs.cwd(w))) == True{} : Bool}"),
  ("hkb", "{C7.kbr(roots0, w, B40) == True{} : Bool}"),
  ("Cn", "Nat"), ("eCn", "{U64.to_nat(Tar.arch_cap()) == Cn : Nat}"),
  ("hok", "{Wo.create_ok(w, roots0) == True{} : Bool}"),
  ("N", "Nat"), ("eN", "{1n+Lk.Bd(14n) == N : Nat}"),
  ("hr", "{M.roots_ok(roots0, M.kids_of(M.nget(Fs.nodes(w), Fs.cwd(w)))) == True{} : Bool}"),
  ("hids", "{M.ids_ok(w) == True{} : Bool}"),
  ("hd", f"{{Nat.is_lt({D0}, 32n) == True{{}} : Bool}}"),
  ("h2", f"{{Nat.is_lt(2n+{D0}, 32n) == True{{}} : Bool}}"),
  ("hcap", f"{{Tar.cfg_cap({C0}) == U32.shln(1, {D0}) : U32}}"),
  ("hBL0", bl(L0)), ("hBL1", bl(L1)),
  ("hl", f"{{Nat.is_lt(U32.to_nat(32768), 1n+U32.to_nat({L1})) == True{{}} : Bool}}"),
  ("hD", f"{{Nat.is_lt(12n, {D0}) == True{{}} : Bool}}"),
  ("h30", f"{{Nat.is_lt({D0}, 30n) == True{{}} : Bool}}"),
]
WH = H[:H.index(("hok", "{Wo.create_ok(w, roots0) == True{} : Bool}")) + 1]

DD = 'U32.to_nat(Tar.cfg_depth(C))'
MWO = 'Tar.Mw{Tar.OqM{}, ps, inp, out, th, tr, ms, log}'
MWV = 'Tar.Mw{Tar.OqM{}, ps, inp, vo, th, tr, ms, log}'
MW1 = 'Tar.Mw{Tar.OqM{}, ps, inp, out1, th, tr, ms, log}'
MT1 = 'Tar.Mt{st1, Tar.Mr{a1, %s, False{}}}' % MW1
FH = ('+hd: {Nat.is_lt(%s, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+%s, 32n) == True{} : Bool}, '
      '+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(%s)) == True{} : Bool}') % (DD, DD, DD)
OP = ('+out: List<&2, U32>, +vo: List<&2, U32>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, '
      '+T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat')
# FSTEPD (bridge-gzo 29): cg8e FSTEPB with a copy of the pre-state frame (FSI, AH)
import re as _re
_CORE = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "core.bend")).read()
def _ctors(name):
  i = _CORE.index("type %s is Type:\n" % name)
  out = []
  for ln in _CORE[i:].split("\n")[1:]:
    if not ln.startswith("  "):
      break
    m = _re.match(r"  (\w+)\{(.*)\}$", ln)
    fs = m.group(2).strip()
    out.append((m.group(1), len(_re.split(r",\s*(?![^<]*>)", fs)) if fs else 0))
  return out
def _v(c, n, pre):
  return "Tar.%s{%s}" % (c, ", ".join("%s%d" % (pre, i) for i in range(n)))
_FP = ("+D: Nat, +T0: Arr.D.BT, +w0: Nat, +L: U32, +U: Nat, +B: Tar.Bx, +eU: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, "
       "+hd: {Nat.is_lt(D, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+D, 32n) == True{} : Bool}, "
       "+hB: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{} : Bool}")
_FA = "D, T0, w0, L, U, B, eU, hd, h2, hB"
_RT = "Pair(Sigma<&1, &1, CG3F.FG(Tar.step(CG3.cs(%s), %s), D, T0, w0, L, B, U), _ => CG5D.lim(%s, L)>, FIT(%s, %s, D, T0, w0, L, B, U))"
def _rt(st, a):
  return _RT % (st, a, st, st, a)
_SS = "Tar.SScan{k, sc, fuel, ob, bx}"
_SR = "Tar.SCRead{fuel, more, src, cap, pos, n, path, sc, bx}"
_SD = "Tar.SCRd{fuel, more, src, ar, cap, pos, sc, bx}"
_AR = "Tar.ARead{ar, err, got}"
_SRP = "fuel: Nat, more: Bool, src: Tar.Cs, cap: U32, pos: U32, n: U32, path: String, sc: Tar.Sc, bx: Tar.Bx"
def _hsi(st):
  return "+hs: {CG5.vs0b(%s) == True{} : Bool}, +hi: {C30.im(%s) == True{} : Bool}" % (st, st)
def _bp(bx):
  return "bp: Pair(CG3F.BXR(CG3.nb(%s), B, L), CG3F.BXR(CG3.nb(%s), B, L))" % (bx, bx)
def _fp(sk):
  return "fp: Pair(CG3G2.FW(D, T0, w0, L, %s), CG3G2.FW(D, T0, w0, L, %s))" % (sk, sk)
def _fstepd():
  o = []
  w = o.append
  w("""def FWD(-D: Nat, -T0: Arr.D.BT, -w0: Nat, -L: U32, -ob: Words.Sink, fw: CG3G2.FW(D, T0, w0, L, ob))
    -> Pair(CG3G2.FW(D, T0, w0, L, ob), CG3G2.FW(D, T0, w0, L, ob)):
  match fw:
    case (+t, (+p, (+e1, (+pf, (+wl, (+hw, +hp)))))):
      ((t, (p, (e1, (pf, (wl, (hw, hp)))))), (t, (p, (e1, (pf, (wl, (hw, hp)))))))

def BXRD(-bx: Tar.Bx, -B: Tar.Bx, -L: U32, b: CG3F.BXR(bx, B, L)) -> Pair(CG3F.BXR(bx, B, L), CG3F.BXR(bx, B, L)):
  match b:
    case (+e1, (+e2, +e3)):
      ((e1, (e2, e3)), (e1, (e2, e3)))

# a scan state: FW(ob) and BXR copied
def FSC1(%(FP)s, k: Tar.Sk, sc: Tar.Sc, fuel: Nat, ob: Words.Sink, bx: Tar.Bx, a: Tar.Ans, %(HSS)s,
    ah: CG3F.AH(%(SS)s, a, D, T0, w0, L), +hh: {CG3F.SKH(k, L, U) == True{} : Bool}, %(FPS)s, %(BPS)s)
    -> %(RS)s:
  match fp:
    case (f1, f2):
      match bp:
        case (b1, b2):
          (CG8E.FSTEPB(%(FA)s, %(SS)s, a, hs, hi, (f1, (b1, hh)), ah), ((f2, (b2, hh)), Unit{}))

# a read's ARead answer: BXR and the answer's FW copied
def FSC2(%(FP)s, %(SRP)s, ar: Array<U32>, err: U32, got: U32, %(HSR)s, %(BPR)s, %(FPR)s)
    -> %(RR)s:
  match bp:
    case (b1, b2):
      match fp:
        case (f1, f2):
          (CG8E.FSTEPB(%(FA)s, %(SR)s, %(AR)s, hs, hi, b1, f1), (b2, f2))

# a read's other answers: BXR copied, AH is Unit (u, given at the constructor)
def FSC3(%(FP)s, %(SRP)s, a: Tar.Ans, %(HSRA)s, ah: CG3F.AH(%(SR)s, a, D, T0, w0, L), u: CG3F.AH(%(SR)s, a, D, T0, w0, L), %(BPR)s)
    -> %(RA)s:
  match bp:
    case (b1, b2):
      (CG8E.FSTEPB(%(FA)s, %(SR)s, a, hs, hi, b1, ah), (b2, u))

# SCRd: its sink's FW and BXR copied
def FSC4(%(FP)s, fuel: Nat, more: Bool, src: Tar.Cs, ar: Array<U32>, cap: U32, pos: U32, sc: Tar.Sc, bx: Tar.Bx, a: Tar.Ans, %(HSD)s,
    ah: CG3F.AH(%(SD)s, a, D, T0, w0, L), %(FPD)s, %(BPR)s)
    -> %(RD)s:
  match fp:
    case (f1, f2):
      match bp:
        case (b1, b2):
          (CG8E.FSTEPB(%(FA)s, %(SD)s, a, hs, hi, (f1, b1), ah), ((f2, b2), Unit{}))

def FSTEPD(%(FP)s, st: Tar.St, a: Tar.Ans, +hs: {CG5.vs0b(st) == True{} : Bool}, +hi: {C30.im(st) == True{} : Bool},
    fsi: CG8B.FSI(CG3.cs(st), D, T0, w0, L, B, U), ah: CG3F.AH(st, a, D, T0, w0, L))
    -> %(RG)s:
  match st:
""" % dict(FP=_FP, FA=_FA, SS=_SS, SR=_SR, SD=_SD, AR=_AR, SRP=_SRP, HSS=_hsi(_SS), HSR=_hsi(_SR), HSRA=_hsi(_SR), HSD=_hsi(_SD),
           FPS=_fp("ob"), BPS=_bp("bx"), BPR=_bp("bx"), FPR=_fp("Words.Sink{ar, cap, pos}"), FPD=_fp("Words.Sink{ar, cap, pos}"),
           RS=_rt(_SS, "a"), RR=_rt(_SR, _AR), RA=_rt(_SR, "a"), RD=_rt(_SD, "a"), RG=_rt("st", "a")))
  for c, n in _ctors("St"):
    v = _v(c, n, "z")
    zs = ", ".join("z%d" % i for i in range(n))
    if c == "SScan":
      w("""    case %s:
      match fsi:
        case (fw, (bxr, +hh)):
          FSC1(%s, %s, a, hs, hi, ah, hh, FWD(D, T0, w0, L, z3, fw), BXRD(CG3.nb(z4), B, L, bxr))
""" % (v, _FA, zs))
    elif c == "SCRead":
      w("    case %s:\n      match a:\n" % v)
      for ac, an in _ctors("Ans"):
        av = _v(ac, an, "y")
        ys = ", ".join("y%d" % i for i in range(an))
        if ac == "ARead":
          w("""        case %s:
          FSC2(%s, %s, %s, hs, hi, BXRD(CG3.nb(z8), B, L, fsi), FWD(D, T0, w0, L, Words.Sink{y0, z3, z4}, ah))
""" % (av, _FA, zs, ys))
        else:
          w("""        case %s:
          FSC3(%s, %s, %s, hs, hi, ah, Unit{}, BXRD(CG3.nb(z8), B, L, fsi))
""" % (av, _FA, zs, av))
    elif c == "SCRd":
      w("""    case %s:
      match fsi:
        case (fw, bxr):
          FSC4(%s, %s, a, hs, hi, ah, FWD(D, T0, w0, L, Words.Sink{z3, z4, z5}, fw), BXRD(CG3.nb(z7), B, L, bxr))
""" % (v, _FA, zs))
    else:
      w("    case %s:\n      (CG8E.FSTEPB(%s, %s, a, hs, hi, fsi, ah), (Unit{}, Unit{}))\n" % (v, _FA, v))
  return "".join(o)

M = [
  ('@CTXA@', 'ps, inp, out, vo, th, tr, ms, log, w, roots0, C, L'),
  ('@CTX@', '+ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +vo: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, '
            '+ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32'),
  ('@FRMA@', 'T0, w0, B, U'),
  ('@FRM@', '+T0: Arr.D.BT, +w0: Nat, +B: Tar.Bx, +U: Nat'),
  ('@FHA@', 'hd, h2, hBL'),
  ('@FH@', FH),
  ('@ZP@', OP + ', +B40: Nat, +B64: Nat, +eUA: {Arr.C4.Nat.up(32n, 1n) == U : Nat}, ' + FH),
  ('@ZA@', 'out, vo, w, roots0, C, L, T0, w0, B, U, B40, B64, eUA, hd, h2, hBL'),
  ('@OP@', OP),
  ('@OA@', 'out, vo, w, roots0, C, L, T0, w0, B, U'),
  ('@P1A@', 'st1, a1, ps, inp, out1, th, tr, ms, log, T, e1'),
  ('@P1@', 'st1: Tar.St, a1: Tar.Ans, +ps: M.Ps, +inp: List<&2, U32>, +out1: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, '
           '+ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, -T: Tar.Mt, +e1: {T == @MT1@ : Tar.Mt}'),
  ('@ER@', '+er: {Tar.Mr{a1, @MW1@, False{}} == CG4.vmr(Tar.Mr{a1, @MW1@, False{}}, out) : Tar.Mr}'),
  ('@OM1@', 'om: CE9.OM(w, roots0, C, @DD@, L, CG4.imt(@MT1@, vo))'),
  ('@J1@', 'j: C8.J(w, roots0, U, B40, B64, st1, a1, @MW1@)'),
  ('@LF@', 'lf: LFT(w, roots0, C, L, T0, w0, B, U, B40, B64)'),
  ('@WH@', ', '.join(f'+{n}: {t}' for n, t in WH)),
  ('@HPI@', '\n'.join(f'  @{n}: {t} ->' for n, t in H)),
  ('@HL@', ' => '.join(n for n, _ in H)),
  ('@HA@', ', '.join(n for n, _ in H)),
  ('@HP@', ', '.join(f'+{n}: {t}' for n, t in H)),
  ('@FSTEPD@', _fstepd()),
  ('@MT1@', MT1), ('@MW1@', MW1), ('@MWO@', MWO), ('@MWV@', MWV), ('@DD@', DD), ('@C0@', C0),
]

here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, (sys.argv[1] if len(sys.argv) > 1 else 'cg8i4') + '.bend.in')).read()
for k, v in M:
    src = src.replace(k, v)
print(src, end='')
