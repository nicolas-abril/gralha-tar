# The members as Data (Md), so that the walk's proofs can match on them
# and use them more than once: mup gives the members back, and MDUP finds
# a copy of any member list.
import Base
import ../../bend2-libs/ustar/tar.bend as T

type Md is Data:
  Md{name: String, data: List<&2, U32>}

def mup(c: List<&2, Md>) -> List<&1, T.NMember>:
  match c:
    case Nil{}:
      []
    case Con{Md{name, data}, t}:
      Con{T.NMember{name, data}, mup(t)}

def MDC(+name: String, +data: List<&2, U32>, -t: List<&1, T.NMember>, r: Sigma<&2, &2, List<&2, Md>, c => {mup(c) == t : List<&1, T.NMember>}>) -> Sigma<&2, &2, List<&2, Md>, c => {mup(c) == Con{T.NMember{name, data}, t} : List<&1, T.NMember>}>:
  match r:
    case (+c, +e):
      (Con{Md{name, data}, c}, Equal.cong(List<&1, T.NMember>, List<&1, T.NMember>, l => Con{T.NMember{name, data}, l}, mup(c), t, e))

def MDUP(ms: List<&1, T.NMember>) -> Sigma<&2, &2, List<&2, Md>, c => {mup(c) == ms : List<&1, T.NMember>}>:
  match ms:
    case Nil{}:
      ([], {==})
    case Con{T.NMember{+name, +data}, t}:
      MDC(name, data, t, MDUP(t))
