# An lstat walk of a tree, printed one line per entry (sorted by path):
# type, mode, mtime (seconds), size, a content hash (regular files), the
# link target (symlinks), the hard-link group (the first path of the
# inode), and the owner if asked. Run with python3 -I.
# Usage: walk.py DIR [--owner] [--ns]
import os, sys, stat, hashlib, unicodedata
root = sys.argv[1]
owner = '--owner' in sys.argv
ns = '--ns' in sys.argv
rows, groups = [], {}
for d, dirs, files in os.walk(root):
    dirs.sort()
    for n in sorted(dirs + files):
        p = os.path.join(d, n)
        r = unicodedata.normalize('NFC', os.path.relpath(p, root))
        s = os.lstat(p)
        t = stat.S_IFMT(s.st_mode)
        kind = {stat.S_IFREG: 'f', stat.S_IFDIR: 'd', stat.S_IFLNK: 'l', stat.S_IFIFO: 'p',
                stat.S_IFCHR: 'c', stat.S_IFBLK: 'b'}.get(t, '?')
        extra = ''
        if kind == 'f':
            extra = hashlib.sha256(open(p, 'rb').read()).hexdigest()[:16]
            if s.st_nlink > 1:
                g = groups.setdefault((s.st_dev, s.st_ino), r)
                extra += ' link=' + g
        elif kind == 'l':
            extra = os.readlink(p)
        elif kind in 'cb':
            extra = '%d,%d' % (os.major(s.st_rdev), os.minor(s.st_rdev))
        mt = s.st_mtime_ns if ns else s.st_mtime_ns // 10**9
        # a symlink's mode is not kept by every system: not compared
        mode = '----' if kind == 'l' else '%04o' % stat.S_IMODE(s.st_mode)
        size = s.st_size if kind == 'f' else 0
        own = ' %d:%d' % (s.st_uid, s.st_gid) if owner else ''
        rows.append('%s %s %s %d %d %s%s' % (r, kind, mode, mt, size, extra, own))
print('\n'.join(sorted(rows)))
