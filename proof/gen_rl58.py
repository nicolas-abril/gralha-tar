# python3 proof/gen_rl58.py > proof/rl58.bend
# bridge-real 21: a regular member's data on the standard input, from the fs
# layer's FxData to the next head's look (rl53 INV there). Arithmetic
# helpers are copied from ls17 (bridge-list; not imported: heavy ls chain).
import os, re
D = os.path.dirname(os.path.abspath(__file__))
ls17 = open(os.path.join(D, "ls17.bend")).read()

def grab(name):
    i = ls17.index("\ndef " + name + "(") + 1
    j = ls17.find("\ndef ", i)
    k = ls17.find("\n# ", i)
    ends = [x for x in (j, k) if x != -1]
    return ls17[i:min(ends)].rstrip() + "\n"

def wjlp():
    s = grab("WJL")
    head, body = s.split("case (+hB, he):\n", 1)
    lines = [l[22:] if l.startswith(" " * 22) else l for l in body.rstrip().split("\n")]
    sig = ("def WJLP(+T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +inp: List<&2, U32>, +S: List<&2, U32>,\n"
           "    +hJ: {List.append(&2, U32, RL37.rw(T, t, n), RL43.bin(inp, base, n)) == S : List<&2, U32>},\n"
           "    +htn: {Nat.is_lt(U32.to_nat(n), U32.to_nat(t)) == False{} : Bool},\n"
           "    +hB: {Nat.is_lt(Nat.add(U64.to_nat(base), U32.to_nat(n)), 1n+List.length(&2, U32, inp)) == True{} : Bool})\n"
           "    -> {Nat.add(Nat.add(U64.to_nat(base), U32.to_nat(t)), List.length(&2, U32, S)) == List.length(&2, U32, inp) : Nat}:\n")
    return sig + "\n".join("  " + l.lstrip() if l.strip() else l for l in lines) + "\n"

out = [open(os.path.join(D, "rl58_head.bend.in")).read()]
out.append("# Copied from ls17 (bridge-list)\n# -------------------------------\n\n")
for n in ["pr", "SUBADD", "CANL", "CANR"]:
    out.append(grab(n) + "\n")
out.append(grab("ALNN").replace("L14.DDSUB", "DDSUB") + "\n")
out.append(grab("EA") + "\n")
out.append(wjlp() + "\n")
out.append(open(os.path.join(D, "rl58_main.bend.in")).read())
print("".join(out), end="")
