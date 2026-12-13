# gen_ce29.py: python3 proof/gen_ce29.py > proof/ce29.bend   (run from bend2-tar-demo)
# PZSX part 4 (bridge-entries 14): the O side of a member step at a fill point, part 1.
# Twins of ke1 KFILL, ke2 KCK/KEMIT, ke4 K*, ke6 KXK/KXF (gen_keb.py's method, its own copy
# of the parser): every def whose goal is CE9.OM(.., Tar.m_turn(Tar.f(args), Mw{..})) is
# twinned (name + "W") with goal CE28.OG(.., C22.f(args), out): at the shadow's fill point,
# O's scan-point facts. Leaves: CE9.OCFN -> FILLO (the fill's result: only CfScan at a done
# scan is TAt; LEAFO moves O's OSCN along the shadow's equation), a failed check's die
# (Unit) and the requests -> CE28.NO (the shadow is TNo). Hand: ke7's KEM2/KEM (the
# emission from O's facts and the member's KXP), LPIW (pm_ids: a name to ask is a request),
# KBU / KBG (the KUser / KGroup steps). Other defs: the originals (KE2.XT, KE6.sck2, ..).
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))

OPEN, CLOSE = "([{", ")]}"
def close_of(t, i):
    d = 0; j = i
    while True:
        c = t[j]
        if c == '"':
            j = t.index('"', j + 1)
        elif c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
            if d == 0:
                return j
        j += 1
def split_top(s):
    out, d, cur, j = [], 0, 0, 0
    while j < len(s):
        c = s[j]
        if c == '"':
            j = s.index('"', j + 1)
        elif c in OPEN:
            d += 1
        elif c in CLOSE:
            d -= 1
        elif c == ',' and d == 0:
            out.append(s[cur:j].strip()); cur = j + 1
        j += 1
    out.append(s[cur:].strip())
    return out
IDC = set("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.")
def find_calls(t, name):
    res, i = [], 0
    while True:
        i = t.find(name + "(", i)
        if i < 0:
            return res
        if i == 0 or t[i - 1] not in IDC:
            res.append(i)
        i += 1
def rewrite_calls(t, name, fn):
    for i in reversed(find_calls(t, name)):
        o = i + len(name)
        c = close_of(t, o)
        t = t[:i] + fn(split_top(t[o + 1:c])) + t[c + 1:]
    return t
def call_parts(x):
    o = x.index("(")
    assert close_of(x, o) == len(x) - 1, x[-80:]
    return x[:o], split_top(x[o + 1:-1])
def chunks(t):
    i = t.index("\ndef ") + 1
    head, rest = t[:i], t[i:]
    parts = re.split(r"(?m)^(?=def )", rest)
    return head, [p for p in parts if p]
def def_name(ch):
    return re.match(r"def ([A-Za-z0-9_.]+)\(", ch).group(1)
def sig(ch):
    o = ch.index("(")
    c = close_of(ch, o)
    k = ch.index("->", c) + 3
    d, j = 0, k
    while True:
        x = ch[j]
        if x in OPEN:
            d += 1
        elif x in CLOSE:
            d -= 1
        elif x == ":" and d == 0 and ch[j + 1] == "\n":
            return o, c, k, j - 1
        j += 1

SHADOW = ["sc_cont", "cr_emit", "pm_out", "pm_check", "pm_emit", "pm_ids", "pm_go", "pm_hl", "pm_link",
          "sk_link", "sk_fstat", "sk_type_go", "sk_type", "sk_stat", "sk_step", "cf_next", "cr_read", "cr_resume"]
def swap(x):
    f, a = call_parts(x)
    assert f.startswith("Tar.") and f[4:] in SHADOW, x[:80]
    return "C22." + f[4:] + "(" + ", ".join(a) + ")"
def og(a):
    w, r0, c, d, l, mt = a
    f, ma = call_parts(mt)
    assert f == "Tar.m_turn" and len(ma) == 2, mt[:80]
    x, mw = ma
    if mw == "MW":
        return f"CE28.OG({w}, {r0}, {c}, {d}, {l}, {swap(x)}, out)"
    assert mw.startswith("Tar.Mw{") and mw.endswith("}"), mw
    ws = split_top(mw[len("Tar.Mw{"):-1])
    assert ws[0] == "Tar.OqM{}" and len(ws) == 8, mw
    return f"CE28.OG({w}, {r0}, {c}, {d}, {l}, {swap(x)}, {ws[3]})"
def no_leaf(a):
    # CE15.LEAF(g, w, roots0, C, D, L, hd, h2, hBL, hg, hout, fds, inp, out, ..)
    return f"CE28.NO({a[1]}, {a[2]}, {a[3]}, {a[4]}, {a[5]}, {a[13]})"
def no_err(a):
    # CE15.L.sc_err(path, what, err, sc, fuel, ob, bx, w, roots0, C, D, L, hd, h2, hBL, hg, hout, fds, inp, out, ..)
    return f"CE28.NO({a[7]}, {a[8]}, {a[9]}, {a[10]}, {a[11]}, {a[19]})"
def lpi(a):
    # CE15.PGOK(pm, sc, fuel, ob, bx, w, roots0, C, D, L, hd, h2, hBL, hg, hout, 7 io, o, kx, nu, ng, ke)
    assert len(a) == 27, a
    pm, sc = a[0], a[1]
    ke = a[26]
    assert ke.startswith("e => KE7.KEM("), ke[:40]
    _, ka = call_parts(ke[len("e => "):])
    hy = ka[4:13]
    io = a[15:22]
    return (f"CE29.LPIW(Tar.nm_find(Tar.sc_users({sc}), Tar.pm_uid({pm})), Tar.nm_find(Tar.sc_groups({sc}), Tar.pm_gid({pm})), "
            f"{a[5]}, {a[6]}, {a[7]}, {a[9]}, {', '.join(hy)}, {pm}, {sc}, {a[2]}, {a[3]}, {a[4]}, {', '.join(io)}, {a[22]}, {a[23]}, "
            f"C7.NMF(Tar.sc_users({sc}), Tar.pm_uid({pm}), Fs.users({a[5]}), {a[24]}), C7.NMF(Tar.sc_groups({sc}), Tar.pm_gid({pm}), Fs.groups({a[5]}), {a[25]}))")

def is_twin(ch):
    o, c, k, rc = sig(ch)
    r = ch[k:rc + 1]
    return "CE9.OM(" in r or r.startswith("CE15.KELR(")
def twin_names(t):
    _, cs = chunks(t)
    return [def_name(ch) for ch in cs if is_twin(ch)], [def_name(ch) for ch in cs if not is_twin(ch)]
def twin_def(ch, local, others, xmod, orig, unit_no=False):
    o, c, k, rc = sig(ch)
    name = def_name(ch)
    P = ch[o + 1:c]
    R = ch[k:rc + 1]
    if R.startswith("CE15.KELR("):
        R = "CE31.KELRW(" + R[len("CE15.KELR("):]
    else:
        R = rewrite_calls(R, "CE9.OM", og)
    B = ch[rc + 1:]
    B = rewrite_calls(B, "CE9.OM", og)
    B = rewrite_calls(B, "CE15.LEAF", no_leaf)
    B = rewrite_calls(B, "CE15.L.sc_err", no_err)
    B = rewrite_calls(B, "CE15.PGOK", lpi)
    B = B.replace("CE9.OCFN(", "CE29.FILLO(")
    if unit_no:
        B = B.replace("      Unit{}\n", "      CE28.NO(w, roots0, C, D, L, out)\n")
    for n in local:
        B = re.sub(r"(?<![\w.])" + re.escape(n) + r"\(", n + "W(", B)
    for old, new in xmod:
        B = re.sub(r"(?<![\w.])" + re.escape(old) + r"\(", new + "(", B)
    for n in others:
        B = re.sub(r"(?<![\w.])" + re.escape(n) + r"\(", orig + "." + n + "(", B)
        R = re.sub(r"(?<![\w.])" + re.escape(n) + r"\(", orig + "." + n + "(", R)
        P = re.sub(r"(?<![\w.])" + re.escape(n) + r"\(", orig + "." + n + "(", P)
    return f"def {name}W(" + P + ") " + ch[c + 1:k].strip() + " " + R + B
def twin_src(t, orig, xmod, only=None, unit_no=()):
    local, others = twin_names(t)
    if only is not None:
        others += [n for n in local if n not in only]
        local = [n for n in local if n in only]
    _, cs = chunks(t)
    body = []
    for ch in cs:
        n = def_name(ch)
        if n in local:
            body.append(twin_def(ch, local, others, xmod, orig, n in unit_no).rstrip("\n") + "\n")
    return "\n".join(body), local
def imports_of(t):
    return re.findall(r"(?m)^import (\S+) as (\S+)$", t)
def header(title, srcs, extra):
    seen, lines = {}, []
    for t in srcs:
        for p, a in imports_of(t):
            if a not in seen:
                seen[a] = p
    for p, a in extra:
        seen[a] = p
    return title + "import Base\n" + "".join(f"import {p} as {a}\n" for a, p in seen.items()) + "\n"
def src(n):
    return open(os.path.join(HERE, n)).read()

D0 = "U32.to_nat(Tar.cfg_depth(C))"
HYP = ("+hd: {Nat.is_lt(U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(Tar.cfg_depth(C)), 32n) == True{} : Bool}, "
       "+hBL: {Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(U32.to_nat(Tar.cfg_depth(C)))) == True{} : Bool},\n"
       "    +hg: {Tar.cfg_gz(C) == False{} : Bool}, +hout: {Tar.cfg_out(C) == \"/dev/stdout\" : String}, +hchk: {Tar.cfg_chk(C) == True{} : Bool}, +hverb: {Tar.cfg_verbose(C) == False{} : Bool},\n"
       "    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}")
HYA = "hd, h2, hBL, hg, hout, hchk, hverb, N, eN"
IOP = "+fds: List<&2, M.Fd>, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +mu: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>"
IOA = "fds, inp, out, th, tr, mu, log"
SCP = "+roots: List<&2, String>, +frames: List<&2, Tar.Fr>, +open: U32, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +warned: Bool, +odev: U64.U64, +oino: U64.U64, +tot: U64.U64"
SCA = "roots, frames, open, links, users, groups, warned, odev, oino, tot"
SC = f"Tar.Sc{{{SCA}}}"
def OGD(x):
    return f"CE28.OG(w, roots0, C, {D0}, L, {x}, out)"

HAND = f"""
# The fill's result
# -----------------

def WPO(p: C22.Tp, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +out: List<&2, U32>) -> Type:
  match p:
    case C22.TNo{{}}:
      Unit
    case C22.TAt{{fu, ob, +sc, +bx}}:
      CE9.OSCN(w, roots0, C, D, L, sc, ob, bx, out)

# the fill point: cf_next(CfScan{{fuel0, ob0}}, sc0, bx0, c) is TAt only for a done scan
def LEAFO(c: Bool, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32, +sc0: Tar.Sc, +fuel0: Nat, -ob0: Words.Sink, +bx0: Tar.Bx, +out: List<&2, U32>,
    +hc: {{Tar.sc_done(sc0) == c : Bool}}, osc: CE9.OSCN(w, roots0, C, D, L, sc0, ob0, bx0, out))
    -> CE28.OG(w, roots0, C, D, L, C22.cf_next(Tar.CfScan{{fuel0, ob0}}, sc0, bx0, c), out):
  match c:
    case False{{}}:
      CE28.NO(w, roots0, C, D, L, out)
    case True{{}}:
      fu => ob => sc => bx => e => CE27.TRP(C22.TAt{{fuel0, ob0, sc0, bx0}}, C22.TAt{{fu, ob, sc, bx}}, e, p => WPO(p, w, roots0, C, D, L, out), osc)

# ce9 OCFN's twin (its parameters exactly): a fill point only at CfScan, O's scan-point facts (ce9 OSC's)
def FILLO(cf: Tar.Cf, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +D: Nat, +L: U32,
    +hd: {{Nat.is_lt(D, 32n) == True{{}} : Bool}}, +h2: {{Nat.is_lt(2n+D, 32n) == True{{}} : Bool}}, +hBL: {{Nat.is_lt(Nat.add(16n, U32.to_nat(L)), Lk.Bd(D)) == True{{}} : Bool}},
    +hg: {{Tar.cfg_gz(C) == False{{}} : Bool}}, +hout: {{Tar.cfg_out(C) == "/dev/stdout" : String}},
    +sc: Tar.Sc, +bx: Tar.Bx, {IOP},
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +d: List<&2, U32>, +V: List<&2, U32>, +z: Nat,
    tie: CE9.TIE(w, roots0, ms, xs, Tar.sc_tot(sc)), bk: CE9.BXK(C, L, bx), +hb: {{BL.bytes_ok(V) == True{{}} : Bool}}, +ho: {{Lk.rev_onto(out, V) == CE2.plain(ms, z) : List<&2, U32>}},
    r: CE5.R(cf, D, d, V, L), f: CE9.rf(cf, w, fds, d, z), ksc: CE9.SCK(w, roots0, C, D, L, sc, bx, {IOA}))
    -> CE28.OG(w, roots0, C, D, L, C22.cf_next(cf, sc, bx, Tar.sc_done(sc)), out):
  match cf:
    case Tar.CfNeed{{fuel1, more, s, fd, at, a, start, n, cap, pos, path}}:
      CE28.NO(w, roots0, C, D, L, out)
    case Tar.CfFull{{s, ob1, fin}}:
      CE28.NO(w, roots0, C, D, L, out)
    case Tar.CfScan{{+fuel1, ob1}}:
      match r:
        case (+acc, r1):
          match r1:
            case (+pp, r2):
              match r2:
                case (eob, r3):
                  match r3:
                    case (+hP, r4):
                      match r4:
                        case (+hl, r5):
                          match r5:
                            case (hs, +hV):
                              -LU = List<&2, U32>
                              +hby = Equal.trans(Bool, BL.bytes_ok(Lk.rev_onto(acc, [])), BL.bytes_ok(V), True{{}}, Equal.cong(LU, Bool, y => BL.bytes_ok(y), Lk.rev_onto(acc, []), V, hV), hb)
                              +hacc = CE9.BYL(acc, [], CE9.BYR2(acc, [], hby))
                              +h0 = Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, [])), CE2.plain(ms, z), CE2.plain(ms, 0n),
                                Equal.trans(LU, Lk.rev_onto(out, Lk.rev_onto(acc, [])), Lk.rev_onto(out, V), CE2.plain(ms, z), Equal.cong(LU, LU, y => Lk.rev_onto(out, y), Lk.rev_onto(acc, []), V, hV), ho),
                                Equal.cong(Nat, LU, k => CE2.plain(ms, k), z, 0n, f))
                              LEAFO(Tar.sc_done(sc), w, roots0, C, D, L, sc, fuel1, ob1, bx, out, {{==}},
                                (ms, (xs, (acc, (pp, (tie, (bk, (eob, (hP, (hl, (hacc, h0)))))))))))
"""

KE7H = f"""
# ke7's KEM2 / KEM: the emission's move from O's facts and the member's KXP
def KEM2W(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    {HYP},
    -fuel: Nat, -ob: Words.Sink, {IOP},
    +pm: Tar.Pm, +un: String, +gn: String, {SCP}, +bx2: Tar.Bx,
    +eu: {{un == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}}, +egn: {{gn == M.acct_name(Fs.groups(w), Tar.pm_gid(pm)) : String}},
    +ms: List<&2, CE1.Mm>, +xs: List<&2, Fs.Xe>, +acc: List<&2, U32>, +pp: U32,
    +pre: List<&2, Fs.Xe>, +eF: {{CE9.F(w, roots0) == List.append(&2, Fs.Xe, pre, xs) : List<&2, Fs.Xe>}},
    +erd: {{CE2.rdall(ms) == List.reverse(&2, Fs.Xe, xs) : List<&2, Fs.Xe>}}, +et: {{tot == C7.rtot(xs) : U64.U64}}, +ef: {{C7.rfit(xs) == True{{}} : Bool}},
    +ems: {{CE21.msok(ms) == True{{}} : Bool}}, +eln: {{Nat.is_lt(Pk.lenn(CE2.tarb(ms)), 1n+U64.to_nat(tot)) == True{{}} : Bool}},
    +ec: {{Tar.bx_cfg(bx2) == C : Tar.Cfg}}, +eL: {{Tar.bx_limit(bx2) == L : U32}},
    +eob: {{ob == CE4.snk({D0}, acc, pp) : Words.Sink}}, +hP: {{U32.to_nat(pp) == Pk.lenn(acc) : Nat}}, +hl: {{Nat.is_lt(U32.to_nat(pp), 1n+U32.to_nat(L)) == True{{}} : Bool}},
    +hba: {{BL.bytes_ok(acc) == True{{}} : Bool}}, +hoa: {{Lk.rev_onto(out, Lk.rev_onto(acc, [])) == CE2.plain(ms, 0n) : List<&2, U32>}},
    kxp: CE9.KXP(w, roots0, fds, tot, pm)) -> {OGD(f"C22.pm_emit(pm, un, gn, {SC}, fuel, ob, bx2)")}:
  match kxp:
    case (+xs1, k1):
      match k1:
        case (kx, k2):
          match k2:
            case (+et1, +ef1):
              %Equal.sym(Words.Sink, ob, CE4.snk({D0}, acc, pp), eob) : {OGD(f"C22.pm_emit(pm, un, gn, {SC}, fuel, _, bx2)")}
              kx2 = KE7.XEQ(w, roots0, fds, xs1, xs, pm, tot, kx, et1, ef1, pre, eF, et, ef)
              KXFW(w, roots0, C, {D0}, L, hd, h2, hBL, hg, hout, hchk, hverb, {SCA}, bx2, {IOA},
                fuel, ms, xs, acc, pp, N, eN, pm, un, gn, kx2, eu, egn, (pre, (eF, (erd, (et, (ef, (ems, eln)))))), ec, eL, hP, hl, hba, hoa)(
                CE15.SKA_P(w, roots0, C, L, hd, h2, hBL, hg, hout)(KE6.sck2(pm, un, gn, {SC}), bx2, {IOA}))

def KEMW(+w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    {HYP},
    -fuel: Nat, -ob: Words.Sink, {IOP},
    +pm: Tar.Pm, +un: String, +gn: String, +sc2: Tar.Sc, +bx2: Tar.Bx,
    +eu: {{un == M.acct_name(Fs.users(w), Tar.pm_uid(pm)) : String}}, +egn: {{gn == M.acct_name(Fs.groups(w), Tar.pm_gid(pm)) : String}},
    o: CE9.OSCN(w, roots0, C, {D0}, L, sc2, ob, bx2, out), kxp: CE9.KXP(w, roots0, fds, Tar.sc_tot(sc2), pm))
    -> {OGD("C22.pm_emit(pm, un, gn, sc2, fuel, ob, bx2)")}:
  match sc2:
    case {SC.replace("{", "{+").replace(", ", ", +")}:
      match o:
        case (+ms, o1):
          match o1:
            case (+xs, o2):
              match o2:
                case (+acc, o3):
                  match o3:
                    case (+pp, o4):
                      match o4:
                        case (tie, o5):
                          match tie:
                            case (+pre, t1):
                              match t1:
                                case (+eF, t2):
                                  match t2:
                                    case (+erd, t3):
                                      match t3:
                                        case (+et, t4):
                                          match t4:
                                            case (+ef, t5):
                                              match t5:
                                                case (+ems, +eln):
                                                  match o5:
                                                    case (bxk, o6):
                                                      match bxk:
                                                        case (+ec, +eL):
                                                          match o6:
                                                            case (+eob, o7):
                                                              match o7:
                                                                case (+hP, o8):
                                                                  match o8:
                                                                    case (+hl, o9):
                                                                      match o9:
                                                                        case (+hba, +hoa):
                                                                          KEM2W(w, roots0, C, L, {HYA}, fuel, ob, {IOA}, pm, un, gn, {SCA}, bx2, eu, egn,
                                                                            ms, xs, acc, pp, pre, eF, erd, et, ef, ems, eln, ec, eL, eob, hP, hl, hba, hoa, kxp)

# pm_ids: a name still to ask is a request (TNo), both found emits
def LPIW(fu: Tar.Fnd, fg: Tar.Fnd, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32,
    {HYP},
    +pm: Tar.Pm, +sc: Tar.Sc, -fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx, {IOP},
    o: CE9.OSCN(w, roots0, C, {D0}, L, sc, ob, bx, out), kx: CE9.KXP(w, roots0, fds, Tar.sc_tot(sc), pm),
    fuo: C7.fok(fu, Fs.users(w), Tar.pm_uid(pm)), fgo: C7.fok(fg, Fs.groups(w), Tar.pm_gid(pm)))
    -> {OGD("C22.pm_ids(fu, fg, pm, sc, fuel, ob, bx)")}:
  match fu, fg:
    case Tar.Fnd{{True{{}}, +a}}, Tar.Fnd{{True{{}}, +b}}:
      KEMW(w, roots0, C, L, {HYA}, fuel, ob, {IOA}, pm, a, b, sc, bx, fuo, fgo, o, kx)
    case Tar.Fnd{{True{{}}, +a}}, Tar.Fnd{{False{{}}, b}}:
      CE28.NO(w, roots0, C, {D0}, L, out)
    case Tar.Fnd{{False{{}}, a}}, Tar.Fnd{{True{{}}, b}}:
      CE28.NO(w, roots0, C, {D0}, L, out)
    case Tar.Fnd{{False{{}}, a}}, Tar.Fnd{{False{{}}, b}}:
      CE28.NO(w, roots0, C, {D0}, L, out)

# the KUser step (J's EM: the name caches; the answer is the world's name)
def KBU(+pm: Tar.Pm, +err: U32, +s: String, {SCP}, -fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat,
    {HYP}, {IOP},
    j: C8.JK(w, roots0, U, B40, B64, Tar.KUser{{pm}}, Tar.AStr{{err, s}}, {SC}, bx, fds), o: CE9.OSCN(w, roots0, C, {D0}, L, {SC}, ob, bx, out),
    kx: CE9.KXS(w, roots0, fds, Tar.sc_tot({SC}), Tar.KUser{{pm}}))
    -> {OGD(f"C22.sk_step(Tar.KUser{{pm}}, Tar.AStr{{err, s}}, {SC}, fuel, ob, bx)")}:
  match j:
    case (em, ea):
      CE15.NMEM(w, roots0, U, B40, B64, {SC}, bx, fds, pm, em, {OGD(f"C22.sk_step(Tar.KUser{{pm}}, Tar.AStr{{err, s}}, {SC}, fuel, ob, bx)")}, nu => ng =>
        LPIW(Tar.nm_find(Tar.sc_users(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_uid(pm)), Tar.nm_find(Tar.sc_groups(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_gid(pm)),
          w, roots0, C, L, {HYA}, pm, Tar.sc_add_user({SC}, Tar.pm_uid(pm), s), fuel, ob, bx, {IOA}, o, kx,
          C7.NMF(Tar.sc_users(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_uid(pm), Fs.users(w), (CE15.AS(err, s, 0, M.acct_name(Fs.users(w), Tar.pm_uid(pm)), ea), nu)),
          C7.NMF(Tar.sc_groups(Tar.sc_add_user({SC}, Tar.pm_uid(pm), s)), Tar.pm_gid(pm), Fs.groups(w), ng)))

# the KGroup step: the emission
def KBG(+pm: Tar.Pm, +un: String, +err: U32, +s: String, {SCP}, -fuel: Nat, -ob: Words.Sink, +bx: Tar.Bx, +w: Fs.World, +roots0: List<&2, String>, +C: Tar.Cfg, +L: U32, +U: Nat, +B40: Nat, +B64: Nat,
    {HYP}, {IOP},
    j: C8.JK(w, roots0, U, B40, B64, Tar.KGroup{{pm, un}}, Tar.AStr{{err, s}}, {SC}, bx, fds), o: CE9.OSCN(w, roots0, C, {D0}, L, {SC}, ob, bx, out),
    kx: CE9.KXS(w, roots0, fds, Tar.sc_tot({SC}), Tar.KGroup{{pm, un}}))
    -> {OGD(f"C22.sk_step(Tar.KGroup{{pm, un}}, Tar.AStr{{err, s}}, {SC}, fuel, ob, bx)")}:
  match j:
    case (em, j2):
      match j2:
        case (eun, ea):
          KEMW(w, roots0, C, L, {HYA}, fuel, ob, {IOA}, pm, un, s, Tar.sc_add_group({SC}, Tar.pm_gid(pm), s), bx,
            eun, CE15.AS(err, s, 0, M.acct_name(Fs.groups(w), Tar.pm_gid(pm)), ea), o, kx)
"""

if __name__ == "__main__":
    s1, s2, s4, s6, s7 = src("ke1.bend"), src("ke2.bend"), src("ke4.bend"), src("ke6.bend"), src("ke7.bend")
    b1, l1 = twin_src(s1, "KE1", [])
    b2, l2 = twin_src(s2, "KE2", [("KE1.KFILL", "KFILLW")], unit_no=("KCK",))
    b4, l4 = twin_src(s4, "KE4", [("KE2.KEMIT", "KEMITW")])
    b6, l6 = twin_src(s6, "KE6", [("KE4." + n, n + "W") for n in l4])
    title = """# tar_entries / tar_cli, PZSX part 4 (bridge-entries 14; generated by gen_ce29.py): the O
# side of a scan point's member step at a fill point, part 1. Twins (name + W) of ke1 KFILL,
# ke2 KCK / KEMIT, ke4's per-kind emissions, ke6 KXK / KXF with goal CE28.OG at the shadow
# (cl22) of the move: where the shadow is TAt{fu, ob, sc, bx}, O's scan-point facts (ce9
# OSCN) at (sc, ob, bx). The fill's result (FILLO, ce9 OCFN's twin): only CfScan at a done
# scan is TAt (LEAFO moves OSCN along the shadow's equation); a failed check, a request: the
# shadow is TNo (CE28.NO). ke7's KEM2 / KEM by hand (KEM2W, KEMW), pm_ids (LPIW), the
# KUser / KGroup steps (KBU, KBG).
"""
    extra = [("../world.bend", "Wo"), ("../../bend2-libs/proof-kit/array.bend", "Arr"), ("./cl22.bend", "C22"), ("./cr8.bend", "C8"),
             ("./ce5.bend", "CE5"), ("./ce15.bend", "CE15"), ("./ce26.bend", "CE26"), ("./ce27.bend", "CE27"), ("./ce28.bend", "CE28"),
             ("./ke1.bend", "KE1"), ("./ke2.bend", "KE2"), ("./ke4.bend", "KE4"), ("./ke6.bend", "KE6"), ("./ke7.bend", "KE7"),
             ("./cr7.bend", "C7"), ("./ce21.bend", "CE21")]
    out = header(title, [s1, s2, s4, s6, s7], extra) + HAND + "\n" + b1 + "\n" + b2 + "\n" + b4 + "\n" + b6 + KE7H
    out = out.replace("CE29.FILLO(", "FILLO(").replace("CE29.LPIW(", "LPIW(")
    sys.stdout.write(out)
