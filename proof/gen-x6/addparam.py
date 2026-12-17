# addparam: insert a parameter (e.g. "+F: String") before an anchor parameter
# (e.g. z) in every def of a Bend text whose signature has the anchor, and the
# argument (e.g. "F") before the corresponding positional argument at every
# call of those defs (local names, or ALIAS.name for given aliases).
import re

def split_args(s, i):
    """s[i] == '(' ; return (list of (start,end) arg spans, index of ')')"""
    depth = 0; j = i + 1; start = j; spans = []
    n = len(s)
    while j < n:
        c = s[j]
        if s.startswith("=>", j) or s.startswith("->", j):
            j += 2; continue
        if c in "([{<":
            depth += 1
        elif c in ")]}>":
            if depth == 0:
                spans.append((start, j)); return spans, j
            depth -= 1
        elif c == "," and depth == 0:
            spans.append((start, j)); start = j + 1
        j += 1
    raise ValueError("unbalanced at %d" % i)

def sig_params(t, m_end):
    # m_end: index of '(' after def name
    spans, close = split_args(t, m_end)
    names = []
    for a, b in spans:
        p = t[a:b].strip()
        mm = re.match(r"[+\-]?([A-Za-z0-9_]+)\s*:", p)
        names.append(mm.group(1) if mm else None)
    return spans, names

def modify_defs(t, anchor, newparam):
    """returns (new text, {defname: index of anchor in original params})"""
    idx = {}
    out = []; pos = 0
    for m in re.finditer(r"^def ([A-Za-z0-9_.]+)\(", t, re.M):
        op = m.end() - 1
        spans, names = sig_params(t, op)
        if anchor in names:
            k = names.index(anchor)
            idx[m.group(1)] = k
            a, b = spans[k]
            # insert before the anchor param text (keep leading whitespace)
            lead = len(t[a:b]) - len(t[a:b].lstrip())
            ins = a + lead
            out.append(t[pos:ins]); out.append(newparam + ", "); pos = ins
    out.append(t[pos:])
    return "".join(out), idx

def modify_calls(t, idx, arg, prefixes=("",)):
    """insert arg before argument #k of every call NAME( where NAME in idx
    (with any prefix in prefixes, e.g. 'XG21.'), skipping def lines' own
    signatures"""
    names = sorted(idx, key=len, reverse=True)
    pat = re.compile(r"(?<![A-Za-z0-9_.])(" + "|".join(re.escape(p) for p in prefixes if p) + (")?" if any(prefixes) else ")?") + r"(" + "|".join(re.escape(n) for n in names) + r")\(")
    edits = []
    for m in pat.finditer(t):
        pre = m.group(1) or ""
        if pre == "" and "" not in prefixes:
            continue
        # skip the def's own signature
        ls = t.rfind("\n", 0, m.start()) + 1
        if t[ls:m.start()] == "def ":
            continue
        op = m.end() - 1
        try:
            spans, close = split_args(t, op)
        except ValueError:
            continue
        k = idx[m.group(2)]
        if k >= len(spans):
            continue
        a, b = spans[k]
        lead = len(t[a:b]) - len(t[a:b].lstrip())
        edits.append(a + lead)
    for e in sorted(edits, reverse=True):
        t = t[:e] + arg + ", " + t[e:]
    return t
