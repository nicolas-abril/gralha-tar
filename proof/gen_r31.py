# bridge-real 31: lift defs of a v = False module to ANY verbose flag v.
# Each lifted def keeps its name (in the new module), takes +v: Bool as its
# FIRST parameter, and its v-position False{} (given by regexes) become v;
# calls to lifted names get v first; the source module's other defs are
# qualified; calls to other modules' lifted defs are mapped (EXT).
import os, re
here = os.path.dirname(os.path.abspath(__file__))

def read(f):
    return open(os.path.join(here, f)).read()

def blocks(src):
    out = {}
    order = []
    for blk in re.split(r"\n(?=def |type |# |import )", src):
        m = re.match(r"def ([\w.]+)\(", blk)
        if m:
            b = '\n'.join(l for l in blk.rstrip().split('\n') if not l.startswith('#'))
            out[m.group(1)] = b + "\n"
            order.append(m.group(1))
    return out, order

def lift(srcf, mod, names, vpos, ext=None, extra=None):
    src = read(srcf)
    D, order = blocks(src)
    others = sorted([d for d in D if d not in names], key=len, reverse=True)
    ns = sorted(names, key=len, reverse=True)
    res = []
    for n in [o for o in order if o in names]:
        t = D[n]
        t = t.replace('def ' + n + '(', 'def ' + n + '(+v: Bool, ', 1)
        for pat, rep in vpos:
            t = re.sub(pat, rep, t)
        for k, v in (ext or {}).items():
            t = re.sub(r'(?<![\w.])' + re.escape(k) + r'\(', v + '(v, ', t)
        for m in ns:
            t = re.sub(r'(?<![\w.])' + re.escape(m) + r'\(', '\x00' + m + '(v, ', t)
        for m in others:
            t = re.sub(r'(?<![\w.\x00])' + re.escape(m) + r'(?=\()', mod + '.' + m, t)
        t = t.replace('\x00', '')
        t = t.replace('def ' + n + '(v, +v: Bool, ', 'def ' + n + '(+v: Bool, ', 1)
        for f in (extra or []):
            t = f(t)
        res.append(t)
    imps = [l for l in src.split('\n') if l.startswith('import ')]
    return imps, res

def closure(srcf, vpos, ext=None, extra=None, seed=()):
    """the defs of srcf a lift must take: those the rewrites change (or seed),
    and every def calling one of them"""
    src = read(srcf)
    D, order = blocks(src)
    L = set(seed)
    for n, t in D.items():
        u = t
        for pat, rep in vpos:
            u = re.sub(pat, rep, u)
        for k in (ext or {}):
            u = re.sub(r'(?<![\w.])' + re.escape(k) + r'\(', 'X', u)
        for f in (extra or []):
            u = f(u)
        if u != t:
            L.add(n)
    while True:
        new = set(n for n, t in D.items() if n not in L and any(re.search(r'(?<![\w.])' + re.escape(m) + r'\(', t.split('\n', 1)[1] if '\n' in t else '') or re.search(r'(?<![\w.])' + re.escape(m) + r'\(', t[len('def ' + n + '('):]) for m in L))
        if not new:
            return [o for o in order if o in L]
        L |= new

def split_top(s):
    out, cur, depth = [], [], 0
    prev = ''
    for ch in s:
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
        elif ch == '<' and (prev.isalnum() or prev == '_'):
            depth += 1
        elif ch == '>' and prev not in '-<=' and prev != ' ':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
        prev = ch
    if ''.join(cur).strip():
        out.append(''.join(cur).strip())
    return out

def edit_calls(text, name, fn):
    """rewrite every call name(args) (not preceded by a name char or '.')"""
    out = []
    i = 0
    pat = re.compile(r'(?<![\w.])' + re.escape(name) + r'\(')
    while True:
        m = pat.search(text, i)
        if not m:
            out.append(text[i:])
            break
        out.append(text[i:m.start()])
        j = m.end()
        depth = 1
        k = j
        while depth:
            if text[k] in '({[':
                depth += 1
            elif text[k] in ')}]':
                depth -= 1
            k += 1
        args = split_top(text[j:k - 1])
        args = [edit_calls(a, name, fn) for a in args]
        out.append(fn(args))
        i = k
    return ''.join(out)

def uniq(imps):
    seen, out = set(), []
    for l in imps:
        a = l.split(' as ')[-1].strip() if ' as ' in l else l.strip()
        if a in seen:
            continue
        seen.add(a)
        out.append(l)
    return out
