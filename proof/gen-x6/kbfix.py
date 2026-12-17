# in a twin text t: every call (ALIAS.name for xg aliases, or a local def of
# t) of a def with a Bool parameter kb/ks/k gets True{} where it has False{}
import re, glob
from addparam import split_args, sig_params
import os as _os; P = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..') + '/'
def kb_sigs(t, prefix):
    sigs = {}
    for m in re.finditer(r"^def ([A-Za-z0-9_.]+)\(", t, re.M):
        spans, names = sig_params(t, m.end() - 1)
        pat = r"\s*\+?(kb|ks|k)\s*:\s*Bool" if prefix in ("XG3.", "XG8.") else r"\s*\+?(kb|ks)\s*:\s*Bool"
        ks = [i for i, (a, b) in enumerate(spans) if re.match(pat, t[a:b])]
        if ks: sigs[prefix + m.group(1)] = ks
    return sigs
SIGS = {}
for f in glob.glob(P + "xg*.bend") + [P + "wk7.bend"]:
    SIGS.update(kb_sigs(open(f).read(), f.split("/")[-1][:-5].upper() + "."))
def kbfix(t):
    sigs = dict(SIGS); sigs.update(kb_sigs(t, ""))
    edits = []
    for m in re.finditer(r"(?<![A-Za-z0-9_.])((?:XG[0-9]+\.)?[A-Za-z0-9_.]+)\(", t):
        name = m.group(1)
        if name not in sigs: continue
        ls = t.rfind("\n", 0, m.start()) + 1
        if t.startswith("def ", ls) and m.start() == ls + 4: continue
        spans, _ = split_args(t, m.end() - 1)
        for i in sigs[name]:
            if i < len(spans) and t[spans[i][0]:spans[i][1]].strip() == "False{}":
                edits.append(spans[i])
    for a, b in sorted(edits, reverse=True):
        t = t[:a] + t[a:b].replace("False{}", "True{}") + t[b:]
    return t, len(edits)
