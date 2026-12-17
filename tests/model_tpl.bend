# Template for tests/model.sh (model_gen.py fills the @...@ holes): the
# model runners on a world read from a real tree, by running them.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../core.bend as Tar
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64
import ../../bend2-libs/ustar/ustar.bend as Ustar

def S(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{c, t}:
      SCon{Chr{c}, S(t)}

def W() -> Fs.World:
  Fs.World{[@NODES@], 0n, 0n, @USERS@, @GROUPS@, @EUID@, @EGID@, @UMASK@, @NOW@}

def ROOTS() -> List<&2, String>:
  @ROOTS@

def TH() -> U32:
  @THREADS@

def plain() -> List<&2, U32>:
  Tar.run_create(W(), ROOTS(), False{}, 6, TH())

def REAL() -> List<&2, U32>:
  plain()

# Strings to compare by
def hx(+v: U32) -> String:
  SCon{Chr{Tar.pick(U32.is_lt(v, 10), (48 + v : U32), (87 + v : U32))}, ""}

def hex(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+b, t}:
      hx((b >> 4n : U32)) ++ hx((b .&. 15 : U32)) ++ hex(t)

def u(+v: U32) -> String:
  Ustar.dec(v, "")

def u64s(v: U64.U64) -> String:
  match v:
    case U64.U64{h, l}:
      u(h) ++ ":" ++ u(l)

def ms(m: Fs.Meta) -> String:
  match m:
    case Fs.Meta{mode, mt, ns, uid, gid}:
      u(mode) ++ "," ++ u64s(mt) ++ "," ++ u(ns) ++ "," ++ u(uid) ++ "," ++ u(gid)

def eks(k: Fs.EKind) -> String:
  match k:
    case Fs.EReg{m, d}:
      "reg(" ++ ms(m) ++ ";" ++ hex(d) ++ ")"
    case Fs.EDir{m}:
      "dir(" ++ ms(m) ++ ")"
    case Fs.ESym{m, t}:
      "sym(" ++ ms(m) ++ ";" ++ t ++ ")"
    case Fs.EFifo{m}:
      "fifo(" ++ ms(m) ++ ")"
    case Fs.EDev{m, b, x, y}:
      "dev(" ++ ms(m) ++ ";" ++ u(x) ++ "," ++ u(y) ++ ")"
    case Fs.ELink{t}:
      "link(" ++ t ++ ")"

def ents(xs: List<&2, Fs.Ent>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{Fs.Ent{p, k}, t}:
      p ++ " " ++ eks(k) ++ "\n" ++ ents(t)

def xes(xs: List<&2, Fs.Xe>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{Fs.Xe{Fs.Ent{p, k}, un, gn}, t}:
      p ++ " " ++ eks(k) ++ " " ++ un ++ "/" ++ gn ++ "\n" ++ xes(t)

def say(+name: String, ok: Bool) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok   " ++ name)
    case False{}:
      IO.print("FAIL " ++ name)

def same2(eq: Bool, +name: String, +a: String, +b: String) -> IO(Unit):
  match eq:
    case True{}:
      IO.print("ok   " ++ name)
    case False{}:
      IO.print("FAIL " ++ name ++ "\n--- got\n" ++ a ++ "\n--- want\n" ++ b)

def same(+name: String, +a: String, +b: String) -> IO(Unit):
  same2(String.eq(a, b), name, a, b)

def clr() -> Fs.World:
  Wo.clear(W(), ROOTS())


def gz() -> List<&2, U32>:
  Tar.run_create(W(), ROOTS(), True{}, 6, TH())

# a hostile archive: a symlink s -> / then s/a through it; "../b";
# "c<NUL>/../d" (a ustar name: it ends at the NUL, so "c"); then "ok"
def bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{c}, t}:
      c <> bytes(t)

def zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      0 <> zeros(k)

def mh(+p: String, +k: U32, +link: String, +sz: U32) -> Hd.Mh:
  Hd.Mh{p, k, 420, 0, 0, U64.U64{0, sz}, U64.U64{0, 1}, 0, "", "", link, 0, 0}

def reg(+p: String) -> List<&2, U32>:
  List.append(&2, U32, bytes(Hd.head(mh(p, 48, "", 1))), 120 <> zeros(511n))

def bad() -> List<&2, U32>:
  List.append(&2, U32, bytes(Hd.head(mh("s", 50, "/", 0))), List.append(&2, U32, reg("s/a"), List.append(&2, U32, reg("../b"), List.append(&2, U32, reg(String.append("c", SCon{Chr{0}, "/../d"})), List.append(&2, U32, reg("ok"), zeros(1024n))))))

def ug() -> String:
  u(Fs.euid(W())) ++ "," ++ u(Fs.egid(W()))

def cr(+f: String, z: Bool) -> Tar.Cr:
  Tar.cli_create(W(), Wo.c_args(z, True{}, 10n, f, ROOTS()), TH())

def main() -> IO(Unit):
  +nr = Bool.not(U32.is_eq(Fs.euid(W()), 0))
  do IO<Unit>:
    Unit <- IO.print("plain " ++ hex(plain()))
    Unit <- IO.print("gz " ++ hex(gz()))
    Unit <- say("create_ok", Wo.create_ok(W(), ROOTS()))
    Unit <- say("create alive", Bool.not(Tar.create_died(W(), ROOTS(), False{}, 6, TH())))
    Unit <- same("run_list(model archive) == entries", xes(Tar.run_list(REAL(), False{}, "-", 1)), xes(Wo.entries(W(), ROOTS())))
    Unit <- same("run_list(model gz archive) == entries", xes(Tar.run_list(gz(), True{}, "-", 1)), xes(Wo.entries(W(), ROOTS())))
    Unit <- same("tar_real: view(run_extract(model archive)) == expect", ents(Wo.view(Tar.run_extract(REAL(), False{}, "-", 1, clr()), ROOTS())), ents(Wo.expect(W(), ROOTS())))
    Unit <- same("tar_real gz (model archive)", ents(Wo.view(Tar.run_extract(gz(), False{}, "-", 1, clr()), ROOTS())), ents(Wo.expect(W(), ROOTS())))
    Unit <- same("run_extract == fs_apply(entries) (views)", ents(Wo.view(Tar.run_extract(REAL(), False{}, "-", 1, clr()), ROOTS())), ents(Wo.view(M.fs_apply(Wo.entries(W(), ROOTS()), clr()), ROOTS())))
    Unit <- say("extract done, not dead", Tar.extract_done(REAL(), False{}, "-", 1, clr()) && Bool.not(Tar.extract_died(REAL(), False{}, "-", 1, clr())))
    Unit <- say("all_inside(extract_muts)", Wo.all_inside(Tar.extract_muts(REAL(), False{}, "-", 1, clr())))
    Unit <- say("trace_ok(x_trace_w)", Wo.trace_ok(Tar.x_trace_w(REAL(), False{}, "-", 1, clr())))
    Unit <- say("unpriv(x_trace_w) as non-root", Bool.not(nr) || Wo.unpriv(Tar.x_trace_w(REAL(), False{}, "-", 1, clr())))
    Unit <- say("trace_ok(x_trace, no answers)", Wo.trace_ok(Tar.x_trace(REAL(), False{}, "-", 1, Tar.w_empty(), [])))
    Unit <- say("trace_ok(x_trace, answers)", Wo.trace_ok(Tar.x_trace(REAL(), False{}, "-", 1, Tar.w_empty(), [Tar.AWho{0, 0, 18}, Tar.AKv{0, 7}, Tar.AKv{0, 0}, Tar.AKv{0, 9}, Tar.AKv{0, 9}, Tar.ANum{0}, Tar.AKv{1, 3}, Tar.AKv{0, 4}, Tar.AKv{2, 17}, Tar.AKv{0, 7}, Tar.AWr{Array.new(U32, 2n, 0), 0}, Tar.AKv{3, 20}])))
    Unit <- say("cli -cvf a.tar alive", Bool.not(Tar.cli_create_died(W(), Wo.c_args(False{}, True{}, 10n, "a.tar", ROOTS()), TH())))
    Unit <- same("tar_cli -cvf a.tar, -xvf a.tar", ents(Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(cr("a.tar", False{})), ROOTS()), Tar.cli_out(cr("a.tar", False{})), Wo.x_args(False{}, True{}, "a.tar"), 1), ROOTS())), ents(Wo.expect(W(), ROOTS())))
    Unit <- same("tar_cli -czvf -, -xzf -", ents(Wo.view(Tar.cli_extract(Wo.clear(Tar.cli_world(cr("-", True{})), ROOTS()), Tar.cli_out(cr("-", True{})), Wo.x_args(True{}, False{}, "-"), 1), ROOTS())), ents(Wo.expect(W(), ROOTS())))
    Unit <- say("missing root: died, not create_ok, prefix", Tar.create_died(W(), "nope" <> ROOTS(), False{}, 6, TH()) && Bool.not(Wo.create_ok(W(), "nope" <> ROOTS())) && Wo.is_prefix(Tar.run_create(W(), "nope" <> ROOTS(), False{}, 6, TH()), Tar.create_stream(W(), "nope" <> ROOTS(), False{}, 6, TH())))
    Unit <- say("hostile: died (exit 2), all inside, trace ok", Tar.extract_died(bad(), False{}, "-", 1, clr()) && Wo.all_inside(Tar.extract_muts(bad(), False{}, "-", 1, clr())) && Wo.trace_ok(Tar.x_trace_w(bad(), False{}, "-", 1, clr())))
    same("hostile: only s -> /, ok and c made (a ustar name ends at its NUL)", ents(Wo.view(Tar.run_extract(bad(), False{}, "-", 1, clr()), ["ok", "s", "a", "b", "d", "c"])), "ok reg(420,0:1,0," ++ ug() ++ ";78)\ns sym(511,0:1,0," ++ ug() ++ ";/)\nc reg(420,0:1,0," ++ ug() ++ ";78)\n")
