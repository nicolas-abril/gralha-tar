# tar c's limits (world.bend's create_ok) and the model's tar c on a
# concrete world, by evaluation (each whole run costs about 80 s here:
# tests/model.sh runs the rest, compiled).
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../core.bend as Tar
import ../world.bend as Wo
import ../../bend2-libs/u64/u64.bend as U64

def R.t(+s: U32) -> U64.U64:
  U64.U64{0, s}

def R.m(+mode: U32, +t: U32, +u: U32, +g: U32) -> Fs.Meta:
  Fs.Meta{mode, R.t(t), 7, u, g}

# /: d/ (f, l -> f, g = f, e/ (z)), p (FIFO), x (char device 1,3)
def R.nodes() -> List<&2, Fs.Node>:
  [Fs.NDir{R.m(493, 5, 0, 0), [Fs.Kid{"d", 1n}, Fs.Kid{"p", 5n}, Fs.Kid{"x", 7n}]},
   Fs.NDir{R.m(493, 10, 1000, 100), [Fs.Kid{"f", 2n}, Fs.Kid{"l", 3n}, Fs.Kid{"g", 2n}, Fs.Kid{"e", 4n}]},
   Fs.NReg{R.m(420, 20, 1000, 100), [104, 105]},
   Fs.NSym{R.m(493, 21, 1000, 100), "f"},
   Fs.NDir{R.m(448, 11, 0, 0), [Fs.Kid{"z", 6n}]},
   Fs.NFifo{R.m(384, 22, 1000, 100)},
   Fs.NReg{R.m(256, 23, 1000, 100), []},
   Fs.NDev{R.m(384, 24, 0, 0), False{}, 1, 3}]

def R.w(+u: U32, +g: U32) -> Fs.World:
  Fs.World{R.nodes(), 0n, 0n, [Fs.Acct{"root", 0}, Fs.Acct{"nico", 1000}], [Fs.Acct{"wheel", 0}, Fs.Acct{"staff", 100}], u, g, 18, R.t(99)}

def R.roots() -> List<&2, String>:
  ["d", "p", "x"]

def R.cok() -> {Wo.create_ok(R.w(0, 0), R.roots()) == True{} : Bool}:
  {==}

def R.nok() -> {Wo.create_ok(R.w(0, 0), ["d", "nope"]) == False{} : Bool}:
  {==}

def R.alive() -> {Tar.create_died(R.w(0, 0), R.roots(), False{}, 6, 1) == False{} : Bool}:
  {==}
