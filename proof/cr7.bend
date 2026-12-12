# tar_check / tar_dies, the scan invariant, part 1: its pieces and the
# model-side facts at its ends.
#
# A run of tar c (chk on) on w with roots0 is tracked against the model's
# walk (M.vroots / M.vw as cr4's frame list). At a scan point,
# CI(w, roots0, U, B40, B64, sc, bad, fds, mfs, va) = CW x CM x BH:
#   CW (the walk): the roots left, then the model frames mfs, complete the
#       walk so far va to the whole walk M.vroots(roots0, .., Va{[], []});
#       every frame's walk ends (mfull); small's name bound (kb_w/kb_roots)
#       along the walk left. (While a member is pending, CW is stated over
#       the member's own frame and vemit: cr4's VK_KID / VR_HIT shapes.)
#   CM (the machine): its frames match mfs one for one (FR: an open
#       directory's descriptor word below a bound B, falling down the stack,
#       B <= flen fds; the same prefix; names == knames of the kids left,
#       each found by name in the directory; its kids well formed); the
#       member's descriptor (OP: none, or at or above B); the hard-link
#       table is rl2's hmap of the model's (in bounds; hnl: only inodes of 2+ names); the name caches hold
#       the world's names (nmok); sc.tot is ents_fit's bound after va's
#       entries (rtot) and all passed (rfit); the output's device is 0.
#   BH: with no error reported, every root taken was found; with one, a
#       root was missed (roots_hit of roots0 is False).
# CM takes B (the frames' bound) and va's parts (xs, hl) apart: while a
# member is pending its emission, the table is already the one after it.
# U = 2^32, B40, B64 stay parameters. EF turns Wo.ents_fit of the entries
# (kept newest first) into rfit/rtot; FIN_OK: at the end create_ok holds;
# NMF: a name found in a cache is the world's; FR_ADD / FR_CLOSE: FR over
# a descriptor opened, or one at or above B closed.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../../bend2-libs/ustar/hdr.bend as Hd
import ./cr4.bend as C4
import ./rl2.bend as R2
import ./fsm1.bend as F1
import ./fsm3.bend as F3
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../small.bend as Sm
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/proof-kit/nat.bend as Nt

# Tar c's check of one entry
# --------------------------

# Wo.ents_fit's step: the bound after x, and whether x passes
def xtot(x: Fs.Xe, +tot: U64.U64) -> U64.U64:
  match x:
    case Fs.Xe{Fs.Ent{p, +k}, +u, +g}:
      +ph = Wo.e_path(p, k)
      +lk = Wo.e_link(k)
      +sz = Wo.e_size(k)
      Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(u), Hd.slen(g), sz))

def xok(x: Fs.Xe, +tot: U64.U64) -> Bool:
  match x:
    case Fs.Xe{Fs.Ent{p, +k}, +u, +g}:
      +ph = Wo.e_path(p, k)
      +lk = Wo.e_link(k)
      +sz = Wo.e_size(k)
      +t2 = Tar.tot_next(tot, sz, Tar.mcost(Hd.slen(ph), Hd.slen(lk), Hd.slen(u), Hd.slen(g), sz))
      Bool.and(Tar.str4_ok(ph, lk, u, g), Tar.room(t2))

# entries newest first: the bound after them all, and whether all passed
def rtot(xs: List<&2, Fs.Xe>) -> U64.U64:
  match xs:
    case Nil{}:
      U64.zero()
    case Con{x, t}:
      xtot(x, rtot(t))

def rfit(xs: List<&2, Fs.Xe>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +t}:
      Bool.and(rfit(t), xok(x, rtot(t)))

def ANDA(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(a, Bool.and(b, c)) == Bool.and(Bool.and(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def EFC(x: Fs.Xe, +r: List<&2, Fs.Xe>, +tot: U64.U64) -> {Wo.ents_fit(x <> r, tot) == Bool.and(xok(x, tot), Wo.ents_fit(r, xtot(x, tot))) : Bool}:
  match x:
    case Fs.Xe{e, u, g}:
      match e:
        case Fs.Ent{p, k}:
          {==}

# ents_fit of xs reversed, then r
def EF(xs: List<&2, Fs.Xe>, +r: List<&2, Fs.Xe>) -> {Wo.ents_fit(List.reverse.go(&2, Fs.Xe, xs, r), U64.zero()) == Bool.and(rfit(xs), Wo.ents_fit(r, rtot(xs))) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Equal.trans(Bool, Wo.ents_fit(List.reverse.go(&2, Fs.Xe, t, x <> r), U64.zero()), Bool.and(rfit(t), Wo.ents_fit(x <> r, rtot(t))), Bool.and(Bool.and(rfit(t), xok(x, rtot(t))), Wo.ents_fit(r, xtot(x, rtot(t)))),
        EF(t, x <> r),
        Equal.trans(Bool, Bool.and(rfit(t), Wo.ents_fit(x <> r, rtot(t))), Bool.and(rfit(t), Bool.and(xok(x, rtot(t)), Wo.ents_fit(r, xtot(x, rtot(t))))), Bool.and(Bool.and(rfit(t), xok(x, rtot(t))), Wo.ents_fit(r, xtot(x, rtot(t)))),
          Equal.cong(Bool, Bool, z => Bool.and(rfit(t), z), Wo.ents_fit(x <> r, rtot(t)), Bool.and(xok(x, rtot(t)), Wo.ents_fit(r, xtot(x, rtot(t)))), EFC(x, r, rtot(t))),
          ANDA(rfit(t), xok(x, rtot(t)), Wo.ents_fit(r, xtot(x, rtot(t))))))

# the walk done, every entry passed and every root found: create_ok
def FIN_OK(+w: Fs.World, +roots: List<&2, String>, +va: M.Va,
    +hV: {va == M.vroots(roots, True{}, w, M.Va{[], []}) : M.Va},
    +hT: {rfit(M.va_xs(va)) == True{} : Bool},
    +hB: {Wo.roots_hit(w, roots) == True{} : Bool})
    -> {Wo.create_ok(w, roots) == True{} : Bool}:
  %Equal.sym(Bool, Wo.roots_hit(w, roots), True{}, hB) : {Bool.and(_, Wo.ents_fit(M.entries(w, roots), U64.zero())) == True{} : Bool}
  %hV : {Wo.ents_fit(List.reverse(&2, Fs.Xe, M.va_xs(_)), U64.zero()) == True{} : Bool}
  %Equal.sym(Bool, Wo.ents_fit(List.reverse.go(&2, Fs.Xe, M.va_xs(va), []), U64.zero()), Bool.and(rfit(M.va_xs(va)), True{}), EF(M.va_xs(va), [])) : {_ == True{} : Bool}
  %Equal.sym(Bool, rfit(M.va_xs(va)), True{}, hT) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

# Name caches
# -----------

def nmok(xs: List<&2, Tar.Nm>, +ac: List<&2, Fs.Acct>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{Tar.Nm{+id, n}, t}:
      Sigma<&1, &1, {n == M.acct_name(ac, id) : String}, _ => nmok(t, ac)>

# a cache's answer: a name found is the world's
def fok(f: Tar.Fnd, +ac: List<&2, Fs.Acct>, +id: U32) -> Type:
  match f:
    case Tar.Fnd{found, n}:
      match found:
        case True{}:
          {n == M.acct_name(ac, id) : String}
        case False{}:
          Unit

def NML(xs: List<&2, Tar.Nm>, +id: U32, hit: Bool, +ac: List<&2, Fs.Acct>, +he: {Tar.nm_head_is(xs, id) == hit : Bool}, h: nmok(xs, ac)) -> fok(Tar.nm_look(xs, id, hit), ac, id):
  match xs:
    case Nil{}:
      Unit{}
    case Con{y, +t}:
      match y:
        case Tar.Nm{+i, +n}:
          match hit:
            case True{}:
              match h:
                case (en, ht):
                  %Nt.ueq(i, id, he) : {n == M.acct_name(ac, _) : String}
                  en
            case False{}:
              match h:
                case (en, ht):
                  NML(t, id, Tar.nm_head_is(t, id), ac, {==}, ht)

def NMF(+xs: List<&2, Tar.Nm>, +id: U32, +ac: List<&2, Fs.Acct>, h: nmok(xs, ac)) -> fok(Tar.nm_find(xs, id), ac, id):
  NML(xs, id, Tar.nm_head_is(xs, id), ac, {==}, h)

# The scan state
# --------------

# with no error reported (bad False): a == b; with one (bad True): a
# root was missed, a is False
def BH(bad: Bool, +a: Bool, +b: Bool) -> Type:
  match bad:
    case True{}:
      {a == False{} : Bool}
    case False{}:
      {a == b : Bool}

# one machine frame Fr{fdw, pre, names} against the model's Mf{pre2, ks, _}:
# descriptor n (below B, its word below U - 1) open on directory d, the
# same prefix, the names of the kids left, each found by name in d
def FR1(+fdw: U32, +pre: String, +names: List<&2, String>, +pre2: String, +ks: List<&2, Fs.Kid>, +n: Nat, +d: Nat, +w: Fs.World, +fds: List<&2, M.Fd>, +B: Nat, +U: Nat) -> Type:
  Sigma<&1, &1, {fdw == U32.from_nat(n) : U32}, _ =>
  Sigma<&1, &1, {M.fget(fds, n) == M.FdOpen{d, False{}, 0n} : M.Fd}, _ =>
  Sigma<&1, &1, {pre == pre2 : String}, _ =>
  Sigma<&1, &1, {names == M.knames(ks) : List<&2, String>}, _ =>
  {Bool.and(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(M.is_dir(M.nget(Fs.nodes(w), d)), Bool.and(C4.kin(ks, M.kids_of(M.nget(Fs.nodes(w), d))), M.kids_ok(M.kids_of(M.nget(Fs.nodes(w), d)), Fs.nodes(w))))) == True{} : Bool}>>>>

def FR(frs: List<&2, Tar.Fr>, mfs: List<&2, C4.Mf>, +w: Fs.World, +fds: List<&2, M.Fd>, +B: Nat, +U: Nat) -> Type:
  match frs, mfs:
    case Nil{}, Nil{}:
      Unit
    case Con{Tar.Fr{fdw, pre, names}, ft}, Con{C4.Mf{pre2, ks, f}, mt}:
      Sigma<&1, &1, Nat, n => Sigma<&1, &1, Nat, d => Sigma<&1, &1, FR1(fdw, pre, names, pre2, ks, n, d, w, fds, B, U), _ => FR(ft, mt, w, fds, n, U)>>>
    case Nil{}, Con{m, mt}:
      Empty
    case Con{f, ft}, Nil{}:
      Empty

# FR over a descriptor added (frames below B <= flen fds keep theirs)
def FR_ADD(frs: List<&2, Tar.Fr>, mfs: List<&2, C4.Mf>, +w: Fs.World, +fds: List<&2, M.Fd>, +x: M.Fd, +B: Nat, +U: Nat,
    +hB: {Nat.is_lt(B, 1n+M.flen(fds)) == True{} : Bool}, h: FR(frs, mfs, w, fds, B, U)) -> FR(frs, mfs, w, M.fadd(fds, x), B, U):
  match frs, mfs:
    case Nil{}, Nil{}:
      Unit{}
    case Con{Tar.Fr{fdw, pre, names}, ft}, Con{C4.Mf{pre2, ks, f}, mt}:
      match h:
        case (+n, q):
          match q:
            case (+d, q2):
              match q2:
                case (h1, ht):
                  match h1:
                    case (efd, r1):
                      match r1:
                        case (eget, r2):
                          match r2:
                            case (epre, r3):
                              match r3:
                                case (enm, +hb):
                                  +hn = F1.andl(Nat.is_lt(n, B), Nat.is_lt(1n+n, U), F1.andl(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(M.is_dir(M.nget(Fs.nodes(w), d)), Bool.and(C4.kin(ks, M.kids_of(M.nget(Fs.nodes(w), d))), M.kids_ok(M.kids_of(M.nget(Fs.nodes(w), d)), Fs.nodes(w)))), hb))
                                  +hl = Nt.lt.le(B, n, M.flen(fds), hn, hB)
                                  +eg = Equal.trans(M.Fd, M.fget(M.fadd(fds, x), n), M.fget(fds, n), M.FdOpen{d, False{}, 0n}, F3.FGA_LT(fds, n, x, hl), eget)
                                  (n, (d, ((efd, (eg, (epre, (enm, hb)))), FR_ADD(ft, mt, w, fds, x, n, U, Nt.lt.le1(n, M.flen(fds), hl), ht))))
    case Nil{}, Con{m, mt}:
      Empty.absurd(FR(Nil{}, Con{m, mt}, w, M.fadd(fds, x), B, U), h)
    case Con{fr, ft}, Nil{}:
      Empty.absurd(FR(Con{fr, ft}, Nil{}, w, M.fadd(fds, x), B, U), h)

# n < o: o is not n
def LTNE(n: Nat, o: Nat, +h: {Nat.is_lt(n, o) == True{} : Bool}) -> {Nat.is_eq(o, n) == False{} : Bool}:
  match n, o:
    case 0n, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n, 1n+p:
      {==}
    case 1n+m, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 1n+m) == False{} : Bool}, h)
    case 1n+m, 1n+p:
      LTNE(m, p, h)

# FR over descriptor o closed, o at or above B
def FR_CLOSE(frs: List<&2, Tar.Fr>, mfs: List<&2, C4.Mf>, +w: Fs.World, +fds: List<&2, M.Fd>, +o: Nat, +B: Nat, +U: Nat,
    +hB: {Nat.is_lt(B, 1n+o) == True{} : Bool}, h: FR(frs, mfs, w, fds, B, U)) -> FR(frs, mfs, w, M.fset(fds, o, M.FdNone{}), B, U):
  match frs, mfs:
    case Nil{}, Nil{}:
      Unit{}
    case Con{Tar.Fr{fdw, pre, names}, ft}, Con{C4.Mf{pre2, ks, f}, mt}:
      match h:
        case (+n, q):
          match q:
            case (+d, q2):
              match q2:
                case (h1, ht):
                  match h1:
                    case (efd, r1):
                      match r1:
                        case (eget, r2):
                          match r2:
                            case (epre, r3):
                              match r3:
                                case (enm, +hb):
                                  +hn = F1.andl(Nat.is_lt(n, B), Nat.is_lt(1n+n, U), F1.andl(Bool.and(Nat.is_lt(n, B), Nat.is_lt(1n+n, U)), Bool.and(M.is_dir(M.nget(Fs.nodes(w), d)), Bool.and(C4.kin(ks, M.kids_of(M.nget(Fs.nodes(w), d))), M.kids_ok(M.kids_of(M.nget(Fs.nodes(w), d)), Fs.nodes(w)))), hb))
                                  +hl = Nt.lt.le(B, n, o, hn, hB)
                                  +eg = Equal.trans(M.Fd, M.fget(M.fset(fds, o, M.FdNone{}), n), M.fget(fds, n), M.FdOpen{d, False{}, 0n}, F3.FGS_NE(fds, o, n, M.FdNone{}, LTNE(n, o, hl)), eget)
                                  (n, (d, ((efd, (eg, (epre, (enm, hb)))), FR_CLOSE(ft, mt, w, fds, o, n, U, Nt.lt.le1(n, o, hl), ht))))
    case Nil{}, Con{m, mt}:
      Empty.absurd(FR(Nil{}, Con{m, mt}, w, M.fset(fds, o, M.FdNone{}), B, U), h)
    case Con{fr, ft}, Nil{}:
      Empty.absurd(FR(Con{fr, ft}, Nil{}, w, M.fset(fds, o, M.FdNone{}), B, U), h)

# the member's descriptor: none, or o with B <= o < flen(fds), o + 1 < U
def OP(+open: U32, +B: Nat, +fds: List<&2, M.Fd>, +U: Nat) -> Type:
  Either<&1, &1, {open == Tar.no_fd() : U32}, Sigma<&1, &1, Nat, o => Sigma<&1, &1, {open == U32.from_nat(o) : U32}, _ => {Bool.and(Bool.and(Nat.is_lt(B, 1n+o), Nat.is_lt(o, M.flen(fds))), Nat.is_lt(1n+o, U)) == True{} : Bool}>>>

# every frame's walk left meets only directories of at most B40 names
def kbs(mfs: List<&2, C4.Mf>, +ns: List<&2, Fs.Node>, +B40: Nat) -> Bool:
  match mfs:
    case Nil{}:
      True{}
    case Con{C4.Mf{pre, ks, +f}, t}:
      Bool.and(Sm.kb_w(f, ks, ns, B40), kbs(t, ns, B40))

# a root found at i: the walk below it is full (fs_ok's vfull); a miss or
# an error: nothing to walk
def rfull(rv: M.Rv, +ns: List<&2, Fs.Node>) -> Bool:
  match rv:
    case M.VHit{d, nm, +i}:
      M.vfull(M.nlen(ns), M.subkids(M.nget(ns, i)), ns)
    case M.VMiss{d, nm}:
      True{}
    case M.VErr{e}:
      True{}

# every root's walk is full (tar_dies/tar_check: from walks_end, crw RFW;
# tar_entries/tar_cli: from rt_ok)
def roots_full(+w: Fs.World, roots: List<&2, String>) -> Bool:
  match roots:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(rfull(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w)), roots_full(w, t))

# small's kb_roots with each root's fullness
def kbr(roots: List<&2, String>, +w: Fs.World, +B40: Nat) -> Bool:
  match roots:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(Bool.and(Sm.kb_root(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w), B40), rfull(M.res(w, Fs.cwd(w), b, False{}), Fs.nodes(w))), kbr(t, w, B40))

def KBR(roots: List<&2, String>, +w: Fs.World, +B40: Nat, +hk: {Sm.kb_roots(roots, w, B40) == True{} : Bool}, +hf: {roots_full(w, roots) == True{} : Bool}) -> {kbr(roots, w, B40) == True{} : Bool}:
  match roots:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      +R = M.res(w, Fs.cwd(w), b, False{})
      +ns = Fs.nodes(w)
      +k1 = F1.andl(Sm.kb_root(R, ns, B40), Sm.kb_roots(t, w, B40), hk)
      +f1 = F1.andl(rfull(R, ns), roots_full(w, t), hf)
      +e1 = Equal.trans(Bool, Bool.and(Sm.kb_root(R, ns, B40), rfull(R, ns)), Bool.and(True{}, rfull(R, ns)), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, rfull(R, ns)), Sm.kb_root(R, ns, B40), True{}, k1), f1)
      +e2 = KBR(t, w, B40, F1.andr(Sm.kb_root(R, ns, B40), Sm.kb_roots(t, w, B40), hk), F1.andr(rfull(R, ns), roots_full(w, t), hf))
      Equal.trans(Bool, Bool.and(Bool.and(Sm.kb_root(R, ns, B40), rfull(R, ns)), kbr(t, w, B40)), Bool.and(True{}, kbr(t, w, B40)), True{}, Equal.cong(Bool, Bool, z => Bool.and(z, kbr(t, w, B40)), Bool.and(Sm.kb_root(R, ns, B40), rfull(R, ns)), True{}, e1), e2)

# the walk's part: the roots left, then the frames (innermost first), take
# va to the whole walk; each frame's walk ends; small's name bound along it
def CW(+w: Fs.World, +roots0: List<&2, String>, +B40: Nat, +roots: List<&2, String>, +mfs: List<&2, C4.Mf>, +va: M.Va) -> Type:
  Sigma<&1, &1, {M.vroots(roots, True{}, w, C4.vks(mfs, w, va)) == M.vroots(roots0, True{}, w, M.Va{[], []}) : M.Va}, _ =>
  {Bool.and(C4.mfull(mfs, Fs.nodes(w)), Bool.and(kbs(mfs, Fs.nodes(w), B40), kbr(roots, w, B40))) == True{} : Bool}>

# every inode in the model's hard-link table has two names or more (only
# those are recorded): a node of one name is never found there
def hnl(hl: List<&2, M.Hl>, +ns: List<&2, Fs.Node>) -> Bool:
  match hl:
    case Nil{}:
      True{}
    case Con{M.Hl{+j, p, l}, t}:
      Bool.and(Nat.is_lt(1n, M.nlink(ns, j)), hnl(t, ns))

# the machine's part past the frames and the member's descriptor: the
# hard-link table, the name caches, the bound so far, the output's device,
# and no more descriptors made than entries (tar c opens one per entry at
# most: a regular file's, a directory's)
def CMT(+w: Fs.World, +U: Nat, +B64: Nat, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +tot: U64.U64, +odev: U64.U64, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +fds: List<&2, M.Fd>) -> Type:
  Sigma<&1, &1, {links == R2.hmap(hl) : List<&2, Tar.Hl>}, _ =>
  Sigma<&1, &1, {Bool.and(R2.hl_ok(hl, B64, U), hnl(hl, Fs.nodes(w))) == True{} : Bool}, _ =>
  Sigma<&1, &1, nmok(users, Fs.users(w)), _ =>
  Sigma<&1, &1, nmok(groups, Fs.groups(w)), _ =>
  Sigma<&1, &1, {tot == rtot(xs) : U64.U64}, _ =>
  Sigma<&1, &1, {rfit(xs) == True{} : Bool}, _ =>
  Sigma<&1, &1, {odev == U64.zero() : U64.U64}, _ =>
  {Nat.is_lt(M.flen(fds), 1n+List.length(&2, Fs.Xe, xs)) == True{} : Bool}>>>>>>>

# CMT over a descriptor set (closed): the count is kept
def CMT_FS(+w: Fs.World, +U: Nat, +B64: Nat, +links: List<&2, Tar.Hl>, +users: List<&2, Tar.Nm>, +groups: List<&2, Tar.Nm>, +tot: U64.U64, +odev: U64.U64, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +fds: List<&2, M.Fd>, +k: Nat, +x: M.Fd,
    ct: CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds)) -> CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, M.fset(fds, k, x)):
  match ct:
    case (e1, c1):
      match c1:
        case (e2, c2):
          match c2:
            case (e3, c3):
              match c3:
                case (e4, c4):
                  match c4:
                    case (e5, c5):
                      match c5:
                        case (e6, c6):
                          match c6:
                            case (e7, +e8):
                              (e1, (e2, (e3, (e4, (e5, (e6, (e7, Equal.trans(Bool, Nat.is_lt(M.flen(M.fset(fds, k, x)), 1n+List.length(&2, Fs.Xe, xs)), Nat.is_lt(M.flen(fds), 1n+List.length(&2, Fs.Xe, xs)), True{},
                                Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+List.length(&2, Fs.Xe, xs)), M.flen(M.fset(fds, k, x)), M.flen(fds), F3.FLS(fds, k, x)), e8))))))))

# the machine's part against the model frames mfs, the entries so far xs
# (newest first) and the hard-link table hl, frames' descriptors below B
def CM(+w: Fs.World, +U: Nat, +B64: Nat, sc: Tar.Sc, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +B: Nat) -> Type:
  match sc:
    case Tar.Sc{roots, frames, +open, links, users, groups, warned, odev, oino, +tot}:
      Sigma<&1, &1, {Nat.is_lt(B, 1n+M.flen(fds)) == True{} : Bool}, _ =>
      Sigma<&1, &1, FR(frames, mfs, w, fds, B, U), _ =>
      Sigma<&1, &1, OP(open, B, fds, U), _ =>
      CMT(w, U, B64, links, users, groups, tot, odev, xs, hl, fds)>>>

# a scan point: the walk's part, the machine's, and the error flag's
def CI(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +sc: Tar.Sc, +bad: Bool, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>) -> Type:
  Sigma<&1, &1, CW(w, roots0, B40, Tar.sc_roots_of(sc), mfs, M.Va{xs, hl}), _ =>
  Sigma<&1, &1, Nat, B =>
  Sigma<&1, &1, CM(w, U, B64, sc, fds, mfs, xs, hl, B), _ =>
  BH(bad, Wo.roots_hit(w, roots0), Wo.roots_hit(w, Tar.sc_roots_of(sc)))>>>

# the start: tar c to stdout, nothing taken
def INIT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B40: Nat, +B64: Nat, +hk: {kbr(roots0, w, B40) == True{} : Bool})
    -> CI(w, roots0, U, B40, B64, Tar.sc_new(roots0, U64.zero(), U64.zero()), False{}, [], [], [], []):
  +hw = Equal.cong(Bool, Bool, z => Bool.and(True{}, Bool.and(True{}, z)), kbr(roots0, w, B40), True{}, hk)
  (({==}, hw), (0n, (({==}, (Unit{}, (Inl{{==}}, ({==}, ({==}, (Unit{}, (Unit{}, ({==}, ({==}, ({==}, {==})))))))))), {==})))
