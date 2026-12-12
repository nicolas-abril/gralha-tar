# bridge-cli L10, part 1 (the frame of the view's walk): the walk below a
# kid list reads the world only through the nodes it visits, their link
# counts, and the owner name lists. AG(f, ks, ns, ns2): along the walk over
# ks (fuel f, nodes ns), every kid's node and link count are the same in
# ns2. FRAME: then the walk in a world with nodes ns2 is the walk in the
# same world with nodes ns. VEM: one entry (vemit) needs only the kid's
# link count. (L10 then needs AG for tar c's world with the archive F: a
# new node appended, the current directory's names gained F.)
import Base
import ../fs.bend as Fs
import ../fsm.bend as M
import ../../bend2-libs/u64/u64.bend as U64

def AG(f: Nat, ks: List<&2, Fs.Kid>, ns: List<&2, Fs.Node>, ns2: List<&2, Fs.Node>) -> Type:
  match f, ks:
    case g, Nil{}:
      {True{} == True{} : Bool}
    case 0n, Con{k, r}:
      {True{} == True{} : Bool}
    case 1n+g, Con{Fs.Kid{n, i}, r}:
      Sigma<&1, &1, {M.nget(ns2, i) == M.nget(ns, i) : Fs.Node}, _ => Sigma<&1, &1, {M.nlink(ns2, i) == M.nlink(ns, i) : Nat}, _ => Sigma<&1, &1, AG(g, M.subkids(M.nget(ns, i)), ns, ns2), _ => AG(1n+g, r, ns, ns2)>>>

def VSE(f: Maybe<&2, String>, +cd: Bool, +k: Fs.EKind, +m: Fs.Meta, +i: Nat, +p: String, +nl: Nat, +xs: List<&2, Fs.Xe>, +hl: List<&2, M.Hl>, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64) -> {M.v_seen(f, cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, k, m, i, p, nl, xs, hl) == M.v_seen(f, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, k, m, i, p, nl, xs, hl) : M.Va}:
  match f:
    case None{}:
      {==}
    case Some{q}:
      {==}

def VEM(+cd: Bool, n: Fs.Node, +i: Nat, +p: String, acc: M.Va, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, e: {M.nlink(ns2, i) == M.nlink(ns, i) : Nat}) -> {M.vemit(cd, n, i, p, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc) == M.vemit(cd, n, i, p, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc) : M.Va}:
  match n:
    case Fs.NReg{+m, +d}:
      match acc:
        case M.Va{+xs, +hl}:
          %Equal.sym(Nat, M.nlink(ns2, i), M.nlink(ns, i), e) : {M.v_seen(M.hfind(hl, i), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NReg{m, d}), M.meta_of(Fs.NReg{m, d}), i, p, _, xs, hl) == M.v_seen(M.hfind(hl, i), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NReg{m, d}), M.meta_of(Fs.NReg{m, d}), i, p, M.nlink(ns, i), xs, hl) : M.Va}
          VSE(M.hfind(hl, i), cd, M.ekind(Fs.NReg{m, d}), M.meta_of(Fs.NReg{m, d}), i, p, M.nlink(ns, i), xs, hl, ns, ns2, wr, wc, us, gs, eu, eg, um, nw)
    case Fs.NDir{+m, +ks}:
      match acc:
        case M.Va{xs, hl}:
          {==}
    case Fs.NSym{+m, +t}:
      match acc:
        case M.Va{+xs, +hl}:
          %Equal.sym(Nat, M.nlink(ns2, i), M.nlink(ns, i), e) : {M.v_seen(M.hfind(hl, i), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NSym{m, t}), M.meta_of(Fs.NSym{m, t}), i, p, _, xs, hl) == M.v_seen(M.hfind(hl, i), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NSym{m, t}), M.meta_of(Fs.NSym{m, t}), i, p, M.nlink(ns, i), xs, hl) : M.Va}
          VSE(M.hfind(hl, i), cd, M.ekind(Fs.NSym{m, t}), M.meta_of(Fs.NSym{m, t}), i, p, M.nlink(ns, i), xs, hl, ns, ns2, wr, wc, us, gs, eu, eg, um, nw)
    case Fs.NFifo{+m}:
      match acc:
        case M.Va{+xs, +hl}:
          %Equal.sym(Nat, M.nlink(ns2, i), M.nlink(ns, i), e) : {M.v_seen(M.hfind(hl, i), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, _, xs, hl) == M.v_seen(M.hfind(hl, i), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, M.nlink(ns, i), xs, hl) : M.Va}
          VSE(M.hfind(hl, i), cd, M.ekind(Fs.NFifo{m}), M.meta_of(Fs.NFifo{m}), i, p, M.nlink(ns, i), xs, hl, ns, ns2, wr, wc, us, gs, eu, eg, um, nw)
    case Fs.NDev{+m, +b, +x, +y}:
      match acc:
        case M.Va{+xs, +hl}:
          %Equal.sym(Nat, M.nlink(ns2, i), M.nlink(ns, i), e) : {M.v_seen(M.hfind(hl, i), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NDev{m, b, x, y}), M.meta_of(Fs.NDev{m, b, x, y}), i, p, _, xs, hl) == M.v_seen(M.hfind(hl, i), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, M.ekind(Fs.NDev{m, b, x, y}), M.meta_of(Fs.NDev{m, b, x, y}), i, p, M.nlink(ns, i), xs, hl) : M.Va}
          VSE(M.hfind(hl, i), cd, M.ekind(Fs.NDev{m, b, x, y}), M.meta_of(Fs.NDev{m, b, x, y}), i, p, M.nlink(ns, i), xs, hl, ns, ns2, wr, wc, us, gs, eu, eg, um, nw)
    case Fs.NFree{}:
      {==}

def FRAME(f: Nat, ks: List<&2, Fs.Kid>, +cd: Bool, +pre: String, +acc: M.Va, +ns: List<&2, Fs.Node>, +ns2: List<&2, Fs.Node>, +wr: Nat, +wc: Nat, +us: List<&2, Fs.Acct>, +gs: List<&2, Fs.Acct>, +eu: U32, +eg: U32, +um: U32, +nw: U64.U64, h: AG(f, ks, ns, ns2)) -> {M.vw(f, ks, cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, pre, acc) == M.vw(f, ks, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, pre, acc) : M.Va}:
  match f ks:
    case g Nil{}:
      {==}
    case 0n Con{x, rest}:
      {==}
    case 1n+(+g) Con{Fs.Kid{+nm, +i}, +rest}:
      match h:
        case (e1, h1):
          match h1:
            case (e2, h2):
              match h2:
                case (ha, hb):
                  %Equal.sym(Fs.Node, M.nget(ns2, i), M.nget(ns, i), e1) : {M.vw(1n+g, rest, cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, pre, M.vw(g, M.subkids(_), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, _, i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc))) == M.vw(1n+g, rest, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, pre, M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc))) : M.Va}
                  Equal.trans(M.Va, M.vw(1n+g, rest, cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, pre, M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc))), M.vw(1n+g, rest, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, pre, M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc))), M.vw(1n+g, rest, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, pre, M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc))), FRAME(1n+g, rest, cd, pre, M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc)), ns, ns2, wr, wc, us, gs, eu, eg, um, nw, hb), Equal.cong(M.Va, M.Va, z => M.vw(1n+g, rest, cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, pre, z), M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc)), M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc)), Equal.trans(M.Va, M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc)), M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc)), M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc)), FRAME(g, M.subkids(M.nget(ns, i)), cd, String.append(String.append(pre, nm), "/"), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc), ns, ns2, wr, wc, us, gs, eu, eg, um, nw, ha), Equal.cong(M.Va, M.Va, y => M.vw(g, M.subkids(M.nget(ns, i)), cd, Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, String.append(String.append(pre, nm), "/"), y), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns2, wr, wc, us, gs, eu, eg, um, nw}, acc), M.vemit(cd, M.nget(ns, i), i, String.append(pre, nm), Fs.World{ns, wr, wc, us, gs, eu, eg, um, nw}, acc), VEM(cd, M.nget(ns, i), i, String.append(pre, nm), acc, ns, ns2, wr, wc, us, gs, eu, eg, um, nw, e2)))))
