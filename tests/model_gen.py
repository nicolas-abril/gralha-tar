# Writes a Bend file (argv[1]) whose main checks the model runners against
# the tree of roots (argv[3:]) in the current directory: the model's world
# is read from the disk (modes, mtimes with nanoseconds, owners and their
# names, data, symlink targets, hard links by inode, FIFOs); REAL is the
# (unused: argv[2]). threads: TAR_THREADS.
import os, sys, stat, pwd, grp, time
out, real, roots = sys.argv[1], sys.argv[2], sys.argv[3:]
th = int(os.environ.get('TAR_THREADS', '1'))
nodes, ino, kids = [], {}, {}
def S(b): return 'S([' + ', '.join(str(x) for x in b) + '])'
def u64(v): v &= (1 << 64) - 1; return 'U64.U64{%d, %d}' % (v >> 32, v & 0xffffffff)
uids, gids = set(), set()
def meta(st):
    uids.add(st.st_uid); gids.add(st.st_gid)
    s, ns = divmod(st.st_mtime_ns, 10**9)
    return 'Fs.Meta{%d, %s, %d, %d, %d}' % (st.st_mode & 0o7777, u64(s), ns, st.st_uid, st.st_gid)
def add(path):
    st = os.lstat(path); key = (st.st_dev, st.st_ino)
    if key in ino: return ino[key]
    i = len(nodes); ino[key] = i; nodes.append(None)
    m = meta(st)
    if stat.S_ISDIR(st.st_mode):
        ks = [(os.fsencode(n), add(os.path.join(path, n))) for n in os.listdir(path)]
        nodes[i] = 'Fs.NDir{%s, [%s]}' % (m, ', '.join('Fs.Kid{%s, %dn}' % (S(n), j) for n, j in ks))
    elif stat.S_ISLNK(st.st_mode):
        nodes[i] = 'Fs.NSym{%s, %s}' % (m, S(os.fsencode(os.readlink(path))))
    elif stat.S_ISREG(st.st_mode):
        nodes[i] = 'Fs.NReg{%s, [%s]}' % (m, ', '.join(str(b) for b in open(path, 'rb').read()))
    elif stat.S_ISFIFO(st.st_mode):
        nodes[i] = 'Fs.NFifo{%s}' % m
    else:
        raise SystemExit('unsupported ' + path)
    return i
nodes.append(None)
top = [(os.fsencode(r), add(r)) for r in roots]
nodes[0] = 'Fs.NDir{Fs.Meta{493, %s, 0, 0, 0}, [%s]}' % (u64(0), ', '.join('Fs.Kid{%s, %dn}' % (S(n), j) for n, j in top))
def acct(f, xs, get):
    return '[' + ', '.join('Fs.Acct{%s, %d}' % (S(os.fsencode(get(x))), x) for x in sorted(xs) if x is not None) + ']'
def uname(u):
    try: return pwd.getpwuid(u).pw_name
    except KeyError: return None
users = acct('u', [u for u in uids if uname(u)], lambda u: pwd.getpwuid(u).pw_name)
groups = acct('g', [g for g in gids if g in {x.gr_gid for x in grp.getgrall()}], lambda g: grp.getgrgid(g).gr_name)
um = os.umask(0); os.umask(um)
src = open(os.path.join(os.path.dirname(__file__), 'model_tpl.bend')).read()
src = src.replace('@NODES@', ',\n   '.join(nodes)).replace('@USERS@', users).replace('@GROUPS@', groups)
src = src.replace('@EUID@', str(os.geteuid())).replace('@EGID@', str(os.getegid())).replace('@UMASK@', str(um))
src = src.replace('@NOW@', u64(int(time.time()))).replace('@ROOTS@', '[' + ', '.join(S(os.fsencode(r)) for r in roots) + ']')
src = src.replace('@THREADS@', str(th))
open(out, 'w').write(src)
