# fst.bend on fsmt's concrete world, by evaluation: the machine answered
# by the model gives fs_apply's world (as root and as a user; hostile
# entries); its traces are safe; as a user it is unprivileged; a hostile
# answer list still gives a safe trace.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as T
import ./fsmt.bend as C

def X.e(+w: Fs.World) -> List<&2, Fs.Xe>:
  M.entries(w, C.T.roots())

def X.rt0() -> {T.fs_apply_m(X.e(C.T.w(0, 0)), M.clear(C.T.w(0, 0), C.T.roots())) == M.fs_apply(X.e(C.T.w(0, 0)), M.clear(C.T.w(0, 0), C.T.roots())) : Fs.World}:
  {==}

def X.rt1() -> {T.fs_apply_m(X.e(C.T.w(1000, 100)), M.clear(C.T.w(1000, 100), C.T.roots())) == M.fs_apply(X.e(C.T.w(1000, 100)), M.clear(C.T.w(1000, 100), C.T.roots())) : Fs.World}:
  {==}

def X.bad() -> {T.fs_apply_m(C.T.bad(), C.T.qw2()) == C.T.qw2() : Fs.World}:
  {==}

def X.ok0() -> {T.trace_ok(T.fs_apply_trw(X.e(C.T.w(0, 0)), M.clear(C.T.w(0, 0), C.T.roots()))) == True{} : Bool}:
  {==}

def X.ok1() -> {T.trace_ok(T.fs_apply_trw(C.T.bad(), C.T.qw2())) == True{} : Bool}:
  {==}

def X.up() -> {T.unpriv(T.fs_apply_trw(X.e(C.T.w(1000, 100)), M.clear(C.T.w(1000, 100), C.T.roots()))) == True{} : Bool}:
  {==}

def X.nup() -> {T.unpriv(T.fs_apply_trw(X.e(C.T.w(0, 0)), M.clear(C.T.w(0, 0), C.T.roots()))) == False{} : Bool}:
  {==}

# hostile answers: every open answers descriptor 0, every other call ok
def X.as() -> List<&2, T.Ans>:
  [T.ARs{M.ROk{0n}}, T.ARs{M.ROk{0n}}, T.ARs{M.RErr{M.ENoEnt{}}}, T.ARs{M.ROk{0n}}, T.ARs{M.ROk{0n}}, T.AWho{True{}}, T.ARs{M.ROk{3n}}, T.ARs{M.RErr{M.EIsDir{}}}, T.ARs{M.ROk{0n}}, T.ARs{M.ROk{0n}}, T.ARs{M.ROk{0n}}, T.ARs{M.ROk{0n}}, T.ARs{M.ROk{0n}}]

def X.any() -> {T.trace_ok(T.fs_apply_tr(X.e(C.T.w(0, 0)), X.as())) == True{} : Bool}:
  {==}

# the change log: every change inside, nothing followed (root, user,
# hostile entries); an orphaned descriptor's change is not inside
def X.in0() -> {T.all_inside(T.extract_muts(T.fs_apply_trw(X.e(C.T.w(0, 0)), M.clear(C.T.w(0, 0), C.T.roots())), M.clear(C.T.w(0, 0), C.T.roots()))) == True{} : Bool}:
  {==}

def X.in1() -> {T.all_inside(T.extract_muts(T.fs_apply_trw(X.e(C.T.w(1000, 100)), M.clear(C.T.w(1000, 100), C.T.roots())), M.clear(C.T.w(1000, 100), C.T.roots()))) == True{} : Bool}:
  {==}

def X.in2() -> {T.all_inside(T.extract_muts(T.fs_apply_trw(C.T.bad(), C.T.qw2()), C.T.qw2())) == True{} : Bool}:
  {==}

def X.n0() -> {List.length(&2, Fs.Mut, T.extract_muts(T.fs_apply_trw(X.e(C.T.w(0, 0)), M.clear(C.T.w(0, 0), C.T.roots())), M.clear(C.T.w(0, 0), C.T.roots()))) == 11n : Nat}:
  {==}

# mkdir a; open a (descriptor 0); rmdir a; mkdir b in descriptor 0
def X.orph() -> List<&2, T.Ev>:
  +z = {T.ARs{M.ROk{0n}} : T.Ans}
  [T.Ev{T.QMkdir{M.DFd{0n}, "b", 448}, z}, T.Ev{T.QUnlink{M.DCwd{}, "a", True{}}, z}, T.Ev{T.QOpen{M.DCwd{}, "a", M.fl_dir(), 0}, z}, T.Ev{T.QMkdir{M.DCwd{}, "a", 448}, z}]

def X.orph_ok() -> {T.trace_ok(X.orph()) == True{} : Bool}:
  {==}

def X.orph_out() -> {T.all_inside(T.extract_muts(X.orph(), C.T.qw2())) == False{} : Bool}:
  {==}
