# tar_dies, part 2: the end's zero blocks never meet cf_end's die. The
# fill from CsZero (or CsDone) only writes zeros: cf_go returns CfFull at
# any fuel, more, sink and limit (CFS over zsrc's sources; ZP: the next
# source, picked by whether zeros are left, is one again), so cf_end(cf_zero(..)) goes to
# cb_mode, never to die (a caller matches the Cf and refutes the other
# two constructors by full's clash).
import Base
import ../core.bend as Tar
import ../../bend2-libs/byte-words/words.bend as Words
import ../../bend2-libs/proof-kit/array.bend as Arr

# a fill result that is a full batch
def full(c: Tar.Cf) -> Bool:
  match c:
    case Tar.CfFull{src, ob, d}:
      True{}
    case _:
      False{}

# a zeros-only source
def zsrc(s: Tar.Cs) -> Bool:
  match s:
    case Tar.CsDone{}:
      True{}
    case Tar.CsZero{l}:
      True{}
    case _:
      False{}

def ZP(b: Bool, +l: U32) -> {zsrc(Bool.pick(Tar.Cs, b, Tar.CsDone{}, Tar.CsZero{l})) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def CFS(f: Nat, m: Bool, s: Tar.Cs, ob: Words.Sink, +limit: U32, +h: {zsrc(s) == True{} : Bool}) -> {full(Tar.cf_go(f, m, s, ob, limit)) == True{} : Bool}:
  match f:
    case 0n:
      match m:
        case True{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{+left}:
              {==}
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, True{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, True{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, True{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, True{}, Tar.CsPad{x0}, ob, limit)) == True{} : Bool}, h)
        case False{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{+left}:
              {==}
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, False{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, False{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, False{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(0n, False{}, Tar.CsPad{x0}, ob, limit)) == True{} : Bool}, h)
    case 1n+p:
      match m:
        case False{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{+left}:
              {==}
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, False{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, False{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, False{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, False{}, Tar.CsPad{x0}, ob, limit)) == True{} : Bool}, h)
        case True{}:
          match s:
            case Tar.CsDone{}:
              {==}
            case Tar.CsZero{+left}:
                match ob:
                  case Words.Sink{a, +cap, +pos}:
                    +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
                    CFS(p, U32.is_lt((pos + take : U32), limit), Bool.pick(Tar.Cs, U32.is_eq((left - take : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - take : U32)}), Words.Sink{a, cap, (pos + take : U32)}, limit, ZP(U32.is_eq((left - take : U32), 0), (left - take : U32)))
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, True{}, Tar.CsNext{}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, True{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, True{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)) == True{} : Bool}, h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft({full(Tar.cf_go(1n+p, True{}, Tar.CsPad{x0}, ob, limit)) == True{} : Bool}, h)

# the same as a fill's continuation: P of the full batch
def CEZ(f: Nat, m: Bool, s: Tar.Cs, ob: Words.Sink, +limit: U32, +h: {zsrc(s) == True{} : Bool}, -P: Tar.Cf -> Type, k: @src: Tar.Cs -> @ob2: Words.Sink -> @fin: Bool -> @hz: {zsrc(src) == True{} : Bool} -> P(Tar.CfFull{src, ob2, fin})) -> P(Tar.cf_go(f, m, s, ob, limit)):
  match f:
    case 0n:
      match m:
        case True{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, ob, True{}, {==})
            case Tar.CsZero{+left}:
              k(Tar.CsZero{left}, ob, False{}, {==})
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsNext{}, ob, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, True{}, Tar.CsPad{x0}, ob, limit)), h)
        case False{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, ob, True{}, {==})
            case Tar.CsZero{+left}:
              k(Tar.CsZero{left}, ob, False{}, {==})
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsNext{}, ob, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(0n, False{}, Tar.CsPad{x0}, ob, limit)), h)
    case 1n+p:
      match m:
        case False{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, ob, True{}, {==})
            case Tar.CsZero{+left}:
              k(Tar.CsZero{left}, ob, False{}, {==})
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsNext{}, ob, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, False{}, Tar.CsPad{x0}, ob, limit)), h)
        case True{}:
          match s:
            case Tar.CsDone{}:
              k(Tar.CsDone{}, ob, True{}, {==})
            case Tar.CsZero{+left}:
                match ob:
                  case Words.Sink{a, +cap, +pos}:
                    +take = Tar.pick(U32.is_lt(left, (limit - pos : U32)), left, (limit - pos : U32))
                    CEZ(p, U32.is_lt((pos + take : U32), limit), Bool.pick(Tar.Cs, U32.is_eq((left - take : U32), 0), Tar.CsDone{}, Tar.CsZero{(left - take : U32)}), Words.Sink{a, cap, (pos + take : U32)}, limit, ZP(U32.is_eq((left - take : U32), 0), (left - take : U32)), P, k)
            case Tar.CsNext{}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsNext{}, ob, limit)), h)
            case Tar.CsHead{x0, x1, x2, x3, x4}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsHead{x0, x1, x2, x3, x4}, ob, limit)), h)
            case Tar.CsData{x0, x1, x2, x3}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsData{x0, x1, x2, x3}, ob, limit)), h)
            case Tar.CsPad{x0}:
              Arr.C1.Bool.clash.ft(P(Tar.cf_go(1n+p, True{}, Tar.CsPad{x0}, ob, limit)), h)

# the end's fill
def CF0(+fuel: Nat, ob: Words.Sink, +bx: Tar.Bx) -> {full(Tar.cf_zero(fuel, ob, bx)) == True{} : Bool}:
  match ob:
    case Words.Sink{a, +cap, +pos}:
      CFS(fuel, True{}, Tar.CsZero{Tar.zeros(bx, pos)}, Words.Sink{a, cap, pos}, Tar.bx_limit(bx), {==})
