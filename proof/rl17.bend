# bridge-real, layer 17: a cleaned name passes tar x's checks and splits as
# fs_apply's: components fit for a name (fsm's cs_ok) are not empty
# (LNIL_F) and hold no ".." or NUL (HASDD_F: tar x's has_dd is False);
# tar x's ini/lst are fsm's sinit/slast (INI_EQ, LST_EQ).
import Base
import ../core.bend as Tar
import ../fsm.bend as M
import ../../bend2-libs/proof-kit/array.bend as Arr

def AND_L(a: Bool, b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a, b:
    case True{}, y:
      {==}
    case False{}, True{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case False{}, False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def AND_R(a: Bool, b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a, b:
    case x, True{}:
      {==}
    case True{}, False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)
    case False{}, False{}:
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, h)

def NOT_T(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def OR_L(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a, b:
    case False{}, y:
      {==}
    case True{}, True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case True{}, False{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)

def OR_R(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a, b:
    case x, False{}:
      {==}
    case True{}, True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)
    case False{}, True{}:
      Arr.C1.Bool.clash.tf({True{} == False{} : Bool}, h)

def NSL_NUL(s: String, +h: {M.nslnul(s) == True{} : Bool}) -> {Tar.has_nul(s) == False{} : Bool}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+x}, +t}:
      +a = Bool.not(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47)))
      +h1 = AND_L(a, M.nslnul(t), h)
      +h0 = OR_L(U32.is_eq(x, 0), U32.is_eq(x, 47), NOT_T(Bool.or(U32.is_eq(x, 0), U32.is_eq(x, 47)), h1))
      +ht = NSL_NUL(t, AND_R(a, M.nslnul(t), h))
      %Equal.sym(Bool, U32.is_eq(x, 0), False{}, h0) : {Bool.or(_, Tar.has_nul(t)) == False{} : Bool}
      %Equal.sym(Bool, Tar.has_nul(t), False{}, ht) : {Bool.or(False{}, _) == False{} : Bool}
      {==}

def HASDD_F(cs: List<&2, String>, +h: {M.all_safe(cs) == True{} : Bool}) -> {Tar.has_dd(cs) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +sc = AND_L(M.safe_c(c), M.all_safe(t), h)
      +ht = HASDD_F(t, AND_R(M.safe_c(c), M.all_safe(t), h))
      +a = Bool.and(Bool.not(String.is_empty(c)), M.nslnul(c))
      +o = Bool.or(M.is_dot(c), M.is_dotdot(c))
      +hl = AND_L(a, Bool.not(o), sc)
      +hn = NSL_NUL(c, AND_R(Bool.not(String.is_empty(c)), M.nslnul(c), hl))
      +hd = OR_R(M.is_dot(c), M.is_dotdot(c), NOT_T(o, AND_R(a, Bool.not(o), sc)))
      %Equal.sym(Bool, String.eq(c, ".."), False{}, hd) : {Bool.or(Bool.or(_, Tar.has_nul(c)), Tar.has_dd(t)) == False{} : Bool}
      %Equal.sym(Bool, Tar.has_nul(c), False{}, hn) : {Bool.or(Bool.or(False{}, _), Tar.has_dd(t)) == False{} : Bool}
      %Equal.sym(Bool, Tar.has_dd(t), False{}, ht) : {Bool.or(False{}, _) == False{} : Bool}
      {==}

def LNIL_F(cs: List<&2, String>, +h: {M.cs_ok(cs) == True{} : Bool}) -> {Tar.lnil(cs) == False{} : Bool}:
  match cs:
    case Nil{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case Con{c, t}:
      {==}

def INI_EQ(cs: List<&2, String>) -> {Tar.ini(cs) == M.sinit(cs) : List<&2, String>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      match t:
        case Nil{}:
          {==}
        case Con{+h2, +t2}:
          Equal.cong(List<&2, String>, List<&2, String>, z => h <> z, Tar.ini(Con{h2, t2}), M.sinit(Con{h2, t2}), INI_EQ(Con{h2, t2}))

def LST_EQ(cs: List<&2, String>) -> {Tar.lst(cs) == M.slast(cs) : String}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, t}:
      match t:
        case Nil{}:
          {==}
        case Con{+h2, +t2}:
          LST_EQ(Con{h2, t2})
