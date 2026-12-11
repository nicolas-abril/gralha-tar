# Nanoseconds dropped by kx (zns) keep the owner, the mode and meta_ok;
# a symlink's shown metadata is fixed by m_sym.
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ./fsm1.bend as F1
import ./fsm11.bend as F11

def ZNS_UID(m: Fs.Meta, k: Bool) -> {M.m_uid(M.zns(m, k)) == M.m_uid(m) : U32}:
  match m, k:
    case m2, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}

def ZNS_GID(m: Fs.Meta, k: Bool) -> {M.m_gid(M.zns(m, k)) == M.m_gid(m) : U32}:
  match m, k:
    case m2, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}

def ZNS_OK(m: Fs.Meta, k: Bool, +h: {M.meta_ok(m) == True{} : Bool}) -> {M.meta_ok(M.zns(m, k)) == True{} : Bool}:
  match m, k:
    case m2, True{}:
      h
    case Fs.Meta{+md, t, +x, u, g}, False{}:
      +A = U32.is_eq(U32.and(md, 4095), md)
      F11.ANDT(A, U32.is_lt(0, 1000000000), F1.andl(A, U32.is_lt(x, 1000000000), h), {==})

def MSYM_ZNS(m: Fs.Meta, k: Bool) -> {M.m_sym(M.zns(M.m_sym(m), k)) == M.zns(M.m_sym(m), k) : Fs.Meta}:
  match m, k:
    case Fs.Meta{md, t, x, u, g}, True{}:
      {==}
    case Fs.Meta{md, t, x, u, g}, False{}:
      {==}
