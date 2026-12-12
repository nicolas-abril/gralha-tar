# helpers for gen_rl120..gen_rl139 (bridge-real 29): read a def's signature
# from a generated .bend file and split it into parameters.
import os
here = os.path.dirname(os.path.abspath(__file__))

def read(f):
    return open(os.path.join(here, f)).read()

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

def sig(src, name):
    """(params list, result text, body text) of def name"""
    key = 'def ' + name + '('
    i = src.index(key)
    j = i + len(key)
    depth = 1
    k = j
    prev = ''
    while depth > 0:
        ch = src[k]
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
        k += 1
    params = split_top(src[j:k - 1])
    rest = src[k:]
    a = rest.index('->')
    b = rest.index(':\n', a)
    result = rest[a + 2:b].strip()
    body_start = k + b + 2
    nxt = src.find('\ndef ', body_start)
    body = src[body_start:nxt if nxt >= 0 else len(src)]
    body = '\n'.join(l for l in body.split('\n') if not l.startswith('#'))
    return params, result, body

def pname(p):
    n = p.split(':', 1)[0].strip()
    return n.lstrip('+-')

def erase(p):
    p = p.strip()
    if p.startswith('+') or p.startswith('-'):
        return '+' + p[1:]
    return '+' + p

def names(params):
    return [pname(p) for p in params]

def final_call(body):
    """split a body into (lines before the last call, indent, callee, args).
    The last call starts at the first line (from the end) at the deepest
    match level that begins with a name followed by '('."""
    ls = [l for l in body.split('\n') if l.strip()]
    # the last statement: find the last line with minimal indent among the tail
    i = len(ls) - 1
    # walk back to the line starting the final expression: its indent is the smallest of the tail block
    while i > 0:
        cur = len(ls[i]) - len(ls[i].lstrip())
        prv = len(ls[i - 1]) - len(ls[i - 1].lstrip())
        if prv < cur and not ls[i - 1].strip().startswith(('match ', 'case ')) and not ls[i - 1].rstrip().endswith(':'):
            i -= 1
            continue
        if prv >= cur and not ls[i].lstrip()[0].isalpha():
            i -= 1
            continue
        break
    ind = len(ls[i]) - len(ls[i].lstrip())
    expr = '\n'.join(ls[i:]).strip()
    k = expr.index('(')
    callee = expr[:k]
    assert expr.endswith(')'), expr[-50:]
    args = split_top(expr[k + 1:-1])
    return ls[:i], ind, callee, args

def nest(fs):
    if len(fs) == 1:
        return fs[0]
    return '(' + fs[0] + ', ' + nest(fs[1:]) + ')'

import re as _re

def local_defs(src):
    return sorted(set(_re.findall(r'^def ([\w.]+)\(', src, _re.M)), key=len, reverse=True)

def qualify(s, mod, defs):
    for n in defs:
        s = _re.sub(r'(?<![\w.])' + _re.escape(n) + r'(?=[(\s,)])', mod + '.' + n, s)
    return s

def scrutinees(body):
    return set(_re.findall(r'match ([\w]+)(?:,|:)', body)) | set(_re.findall(r'match \w+, (\w+):', body))

def lemma_params(params, body, keep=()):
    sc = scrutinees(body)
    out = []
    for p in params:
        n = pname(p)
        t = p.strip()
        if t.startswith('+') or t.startswith('-'):
            out.append(t)
        elif n in sc or n in keep:
            out.append(t)
        else:
            out.append('-' + t)
    return out

def result_args(result, head):
    """args of head(...) in a result type text"""
    r = result.strip()
    assert r.startswith(head + '('), (r[:80], head)
    return split_top(r[len(head) + 1:-1])

def tuple_items(e, n):
    """the first n items of a right-nested pair (a, (b, (c, ..)))"""
    out = []
    e = e.strip()
    for _ in range(n):
        assert e.startswith('(') and e.endswith(')'), e[:60]
        parts = split_top(e[1:-1])
        assert len(parts) == 2, len(parts)
        out.append(parts[0])
        e = parts[1]
    return out

def prefix_and_tail(body):
    """lines before the last expression, and that expression (multi-line)"""
    ls = [l for l in body.split('\n') if l.strip()]
    i = len(ls) - 1
    ind = lambda l: len(l) - len(l.lstrip())
    while i > 0 and (ind(ls[i - 1]) > ind(ls[i]) or (ind(ls[i - 1]) == ind(ls[i]) and ls[i].lstrip()[0] not in '(abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ') or (ind(ls[i-1]) < ind(ls[i]) and not ls[i-1].strip().startswith(('case ', 'match ')) and not _re.match(r'\s*[+-]?\w+ = ', ls[i-1]) )):
        i -= 1
    return ls[:i], '\n'.join(ls[i:]).strip()

def _single_call(expr):
    m = _re.match(r'[\w.]+\(', expr)
    if not m:
        return False
    depth = 0
    for k in range(m.end() - 1, len(expr)):
        ch = expr[k]
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
            if depth == 0:
                return k == len(expr) - 1
    return False

def final_call(body):
    ls = [l for l in body.split('\n') if l.strip()]
    best = None
    for i in range(len(ls) - 1, -1, -1):
        st = ls[i].strip()
        if st.startswith(('case ', 'match ')) or _re.match(r'[+-]?\w+ = ', st):
            break
        expr = '\n'.join(ls[i:]).strip()
        if _single_call(expr):
            best = i
    i = best
    ind = len(ls[i]) - len(ls[i].lstrip())
    expr = '\n'.join(ls[i:]).strip()
    k = expr.index('(')
    return ls[:i], ind, expr[:k], split_top(expr[k + 1:-1])
