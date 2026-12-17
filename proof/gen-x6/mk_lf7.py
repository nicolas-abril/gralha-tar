import re, sys
src = open(sys.argv[1]).read()
body = src[src.index("# Room < left"):]
t = body
t = t.replace("+base: U64.U64, +path: String", "+base: U64.U64, +sz: U64.U64, +path: U32")
t = t.replace("Tar.CIn{n, base, False{}, path}", "Tar.CFile{n, base, sz, path}")
# RL44.look(f, o, W, s, T, n, base, path, x, v, inp) -> XF4.look(f, o, W, s, T, base, sz, path, x, v, B)
t = re.sub(r"RL44\.look\(([^()]*?(?:\([^()]*\)[^()]*?)*?), T, n, base, path, x, v, inp\)", r"XF4.look(\1, T, base, sz, path, x, v, B)", t)
# STEP18q(f, o, W, s, T, h, n, base, False{}, path, x, v, Tar.OqY{k}, ps, inp, out, th, tr, ms, LOG, hN) -> STEP18F(.., n, base, sz, path, x, v, os, .., LOG, B, hI, hR)
t = t.replace("RL47.STEP18q(", "XF2.STEP18F(")
t = t.replace("n, base, False{}, path, x, v, Tar.OqY{k}", "n, base, sz, path, x, v, Tar.OqY{k}")
t = re.sub(r"(XF2\.STEP18F\(.*), hN\)\n", r"\1, B, hI, hR)\n", t)
# PRT_Y / ERT_Y types and calls: n, base, path -> n, base, sz, path ; extra B at the end of the types
t = t.replace("pad, n, base, path, x, v, k, ps", "pad, n, base, sz, path, x, v, k, ps")
# the .a helpers: hN -> B, hI, hR
HR1 = "+B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, n), 0), XF2.kf(Tar.wcap(), sz, base, n)) == True{} : Bool}"
HR0 = "+B: List<&2, U32>, +hI: {inp == B : List<&2, U32>}, +hR: {Tar.rd_ok(0, Tar.llen(XF2.bsf(Tar.wcap(), B, sz, base, t), 0), XF2.kf(Tar.wcap(), sz, base, t)) == True{} : Bool}"
parts = t.split("# No room: the refill alone")
a, b = parts
HN = "+hN: {Nat.is_lt(U32.to_nat(n), 1n+U32.to_nat(Tar.wcap())) == True{} : Bool}"
a = a.replace(HN, "+hE: {XF4.eof(sz, base, n) == False{} : Bool}, " + HR1)
b = b.replace(HN, "+hE: {XF4.eof(sz, base, n) == False{} : Bool}, " + HR0)
t = a + "# No room: the refill alone" + b
t = t.replace(", hN,\n", ", B, hI, hR,\n")
t = re.sub(r"Tar.CFile\{n, base, sz, path\}, n, False\{\}, (.*), \{==\}\)\)", r"Tar.CFile{n, base, sz, path}, n, XF4.eof(sz, base, n), \1, hE))", t)
t = t.replace("ms, hN,", "ms, B, hI, hR,")
# the types PRT_Y / ERT_Y carry B last
t = re.sub(r"(def [PE]RT_Y\(.*?)\) -> Type:", r"\1, +B: List<&2, U32>) -> Type:", t)
t = re.sub(r"-> ([PE]RT_Y\((?:[^()]*)\)):", lambda m: "-> " + m.group(1)[:-1] + ", B):", t)
t = re.sub(r"-> ([PE]RT_Y\((?:[^()]*)\))\n", lambda m: "-> " + m.group(1)[:-1] + ", B)\n", t)
t = t.replace("PRT_Y", "PRT_FY").replace("ERT_Y", "ERT_FY").replace("PART_IN_Y", "PART_FILE_Y").replace("EMPTY_IN_Y", "EMPTY_FILE_Y")
hdr = """# tar t (run_list) of an archive FILE, part 7: the member data loop over
# the file (CFile) under OqY, one window and its refill at run level: ls7's
# twin (xf4's refill: the file window re-read from base + s, xf2 STEP18F at
# OqY{k}; the archive's bytes inp == B (hI), the read whole (hR)).
#   PART_FILE_Y:  room < left, the file not at its end (xf4 eof False):
#                 the room written (ls6 WIN_PART_Y: the log head's data grows
#                 by wb(T, t, K)), then the refill: xf4's look.
#   EMPTY_FILE_Y: no room (t >= n), not at the end: the refill alone (ls6
#                 WIN_EMPTY_Y, then STEP18F); the Mw unchanged.
import Base
import ../core.bend as Tar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl33.bend as RL33
import ./rl36.bend as RL36
import ./xf2.bend as XF2
import ./xf4.bend as XF4
import ./ce3.bend as CE3
import ./ls6.bend as L6
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

"""
sys.stdout.write(hdr + t)
