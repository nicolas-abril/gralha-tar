# list kb/ks/k (Bool) arguments at calls of xg defs in the lz twins
import re, sys, glob
sys.path.insert(0, ".")
from addparam import split_args, sig_params
import os as _os; P = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..') + '/'
sigs = {}
for f in glob.glob(P + "xg*.bend"):
    t = open(f).read(); m0 = f.split("/")[-1][:-5].upper()
    for m in re.finditer(r"^def ([A-Za-z0-9_.]+)\(", t, re.M):
        spans, names = sig_params(t, m.end() - 1)
        ks = [i for i, (a, b) in enumerate(spans) if re.match(r"\s*\+?(kb|ks|k)\s*:\s*Bool", t[a:b])]
        if ks: sigs[m0 + "." + m.group(1)] = ks
out = {}
for f in sorted(glob.glob(P + "lz*.bend")):
    t = open(f).read()
    for m in re.finditer(r"(XG[0-9]+\.[A-Za-z0-9_.]+)\(", t):
        if m.group(1) not in sigs: continue
        spans, _ = split_args(t, m.end() - 1)
        for i in sigs[m.group(1)]:
            if i < len(spans):
                a = t[spans[i][0]:spans[i][1]].strip()
                out.setdefault((f.split("/")[-1], m.group(1), i, a), 0); out[(f.split("/")[-1], m.group(1), i, a)] += 1
for k, v in sorted(out.items()):
    print(v, *k)
