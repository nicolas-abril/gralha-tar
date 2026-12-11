# tar_check / tar_dies, the scan invariant, part 1: its pieces and the
# model-side facts at its ends.
#
# A run of tar c (chk on) on w with roots0 is tracked against the model's
# walk (M.vroots / M.vw as cr4's frame list). CI(w, roots0, .., sc, bad,
# fds, mfs, va) says of the scan state sc (and the batch's bad flag, the
# model's descriptors fds) with the model frames mfs and the walk so far va:
#   (V) the walk left (roots left, then the frames' kids) completes va to
#       the whole walk M.vroots(roots0, .., Va{[], []});
#   (MF) every model frame's walk ends (mfull);
#   (F) the machine's frames match mfs one for one (FR: the descriptor
#       word of an open directory d of the model, below a bound B, the same
#       prefix, names == knames of the kids left, each found by its name in
#       d (cr4 kin), d's kids well formed), innermost first, descriptors
#       falling, B <= flen(fds);
#   (O) the member's descriptor sc.open: none, or one at or above B;
#   (L) the hard-link table is rl2's hmap of the model's, within bounds;
#   (N) the name caches hold the world's names (nmok);
#   (T) sc.tot is the bound ents_fit has after va's entries (rtot), and
#       they all passed (rfit);
#   (B) with no error reported, every root taken was found (BH);
#   (D) the output's device is 0 (tar c to stdout: no member is "the
#       archive itself").
# rtot/rfit read va's entries newest first; EF turns Wo.ents_fit of their
# reverse into them, so at the end (FIN_OK: no roots, no frames, no error)
# Wo.create_ok holds. NMF: a name found in a cache is the world's.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ../world.bend as Wo
import ../hdr.bend as Hd
import ./cr4.bend as C4
import ./rl2.bend as R2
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

# with no error reported (bad False): a == b
def BH(bad: Bool, +a: Bool, +b: Bool) -> Type:
  match bad:
    case True{}:
      Unit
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

# the member's descriptor: none, or o with B <= o < flen(fds), o + 1 < U
def OP(+open: U32, +B: Nat, +fds: List<&2, M.Fd>, +U: Nat) -> Type:
  Either<&1, &1, {open == Tar.no_fd() : U32}, Sigma<&1, &1, Nat, o => Sigma<&1, &1, {open == U32.from_nat(o) : U32}, _ => {Bool.and(Bool.and(Nat.is_le(B, o), Nat.is_lt(o, M.flen(fds))), Nat.is_lt(1n+o, U)) == True{} : Bool}>>>

def CI(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B64: Nat, sc: Tar.Sc, +bad: Bool, +fds: List<&2, M.Fd>, +mfs: List<&2, C4.Mf>, va: M.Va) -> Type:
  match sc:
    case Tar.Sc{+roots, frames, +open, links, users, groups, warned, odev, oino, +tot}:
      match va:
        case M.Va{+xs, +hl}:
          Sigma<&1, &1, {M.vroots(roots, True{}, w, C4.vks(mfs, w, M.Va{xs, hl})) == M.vroots(roots0, True{}, w, M.Va{[], []}) : M.Va}, _ =>
          Sigma<&1, &1, {C4.mfull(mfs, Fs.nodes(w)) == True{} : Bool}, _ =>
          Sigma<&1, &1, Nat, B =>
          Sigma<&1, &1, {Nat.is_le(B, M.flen(fds)) == True{} : Bool}, _ =>
          Sigma<&1, &1, FR(frames, mfs, w, fds, B, U), _ =>
          Sigma<&1, &1, OP(open, B, fds, U), _ =>
          Sigma<&1, &1, {links == R2.hmap(hl) : List<&2, Tar.Hl>}, _ =>
          Sigma<&1, &1, {R2.hl_ok(hl, B64, U) == True{} : Bool}, _ =>
          Sigma<&1, &1, nmok(users, Fs.users(w)), _ =>
          Sigma<&1, &1, nmok(groups, Fs.groups(w)), _ =>
          Sigma<&1, &1, {tot == rtot(xs) : U64.U64}, _ =>
          Sigma<&1, &1, {rfit(xs) == True{} : Bool}, _ =>
          Sigma<&1, &1, BH(bad, Wo.roots_hit(w, roots0), Wo.roots_hit(w, roots)), _ =>
          {odev == U64.zero() : U64.U64}>>>>>>>>>>>>>

# the start: tar c to stdout, nothing taken
def INIT(+w: Fs.World, +roots0: List<&2, String>, +U: Nat, +B64: Nat) -> CI(w, roots0, U, B64, Tar.sc_new(roots0, U64.zero(), U64.zero()), False{}, [], [], M.Va{[], []}):
  ({==}, ({==}, (0n, ({==}, (Unit{}, (Inl{{==}}, ({==}, ({==}, (Unit{}, (Unit{}, ({==}, ({==}, ({==}, {==})))))))))))))
