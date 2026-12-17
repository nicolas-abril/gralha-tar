# bridge-ext, layer 63: tar x's run glue and EXT for a plain standard input.
#   RUNX: run_extract(B, gz, C) is the world of any stopped state that
#     single steps reach from extract_run's first state (ls1's RUNEQ with
#     cl2's REC; tm3 TOTAL: the run stops within its depth).
#   EXTR: from the start (rl62: 4 steps to look(Q0)) and a run from that
#     look (rl53 RT: C steps to a stopped state whose world is xw(rdall ms,
#     X0(C)) = fs_apply(rdall ms, C)), run_extract(plain(ms, z), False, C)
#     == fs_apply(rdall ms, C).
#   EXT_PLAIN: the same with the run given as a function of rl53 INV at
#     the first look (rl62 INV0 supplies it), the form rl53 RUN (with its
#     member steps HYP, the end ES, tameness, descriptor budget and fuel at
#     Q0 -- rl62 QFL0/QLW0/DRES0) takes; MS and ES are not used here.
import Base
import ../core.bend as Tar
import ../fs.bend as Fs
import ../fsm.bend as M
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl53.bend as RL53
import ./rl62.bend as RL62
import ./ls1.bend as L1
import ./ls2.bend as L2
import ./tm3.bend as Tm
import ./cl2.bend as C2
import ./ce1.bend as CE1
import ./ce2.bend as CE2
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/u64/u64.bend as U64

def WEQ(-a: Tar.Mt, -b: Tar.Mt, e: {a == b : Tar.Mt}) -> {Tar.mt_world(a) == Tar.mt_world(b) : Fs.World}:
  %Equal.sym(Tar.Mt, a, b, e) : {Tar.mt_world(_) == Tar.mt_world(b) : Fs.World}
  {==}

# tar x's world is that of any stopped state its run reaches
def RUNX(+xt: U32, +B: List<&2, U32>, +gz: Bool, +C: Fs.World, +Cn: Nat, T: Tar.Mt, +e: {Tar.m_steps(Cn, RL62.S0G(xt, B, gz, C)) == T : Tar.Mt}, hT: {Tar.mt_stop(T) == True{} : Bool})
    -> {Tar.run_extract(B, gz, "-", xt, C) == Tar.mt_world(T) : Fs.World}:
  +d = Tar.xdepth_in(B)
  WEQ(Tar.m_run(d, RL62.S0G(xt, B, gz, C)), T, L1.RUNEQ(d, RL62.S0G(xt, B, gz, C), Cn, T, C2.REC(d, RL62.S0G(xt, B, gz, C)), L1.MS_ADD(Cn, C2.pw(d), RL62.S0G(xt, B, gz, C)), e, hT, Tm.TOTAL(B, gz, "-", xt, C)))

# the start, then the run from the first look (L the first look)
def EXTR.k(+xt: U32, +B: List<&2, U32>, +C: Fs.World, +W: Fs.World, L: Tar.Mt, +es: {Tar.m_steps(4n, RL62.S0X(xt, B, C)) == L : Tar.Mt}, +Cn: Nat,
    +ew: {Tar.mt_world(Tar.m_steps(Cn, L)) == W : Fs.World}, +est: {Tar.mt_stop(Tar.m_steps(Cn, L)) == True{} : Bool}) -> {Tar.run_extract(B, False{}, "-", xt, C) == W : Fs.World}:
  +eS = Equal.trans(Tar.Mt, Tar.m_steps(Nat.add(4n, Cn), RL62.S0X(xt, B, C)), Tar.m_steps(Cn, Tar.m_steps(4n, RL62.S0X(xt, B, C))), Tar.m_steps(Cn, L),
    RL29.MS_ADD(4n, Cn, RL62.S0X(xt, B, C)),
    Equal.cong(Tar.Mt, Tar.Mt, y => Tar.m_steps(Cn, y), Tar.m_steps(4n, RL62.S0X(xt, B, C)), L, es))
  Equal.trans(Fs.World, Tar.run_extract(B, False{}, "-", xt, C), Tar.mt_world(Tar.m_steps(Cn, L)), W,
    RUNX(xt, B, False{}, C, Nat.add(4n, Cn), Tar.m_steps(Cn, L), eS, est), ew)

def EXTR(+xt: U32, +B: List<&2, U32>, +ms: List<&2, CE1.Mm>, +C: Fs.World, +o: U64.U64, +z0: U32,
    +es: {Tar.m_steps(4n, RL62.S0X(xt, B, C)) == RL53.look(RL62.Q0(B, C, o, z0), B, [], xt) : Tar.Mt},
    r: RL53.RT(ms, RL62.Q0(B, C, o, z0), RL62.X0(C), B, [], xt)) -> {Tar.run_extract(B, False{}, "-", xt, C) == M.fs_apply(CE2.rdall(ms), C) : Fs.World}:
  match r:
    case (+Cn, r1):
      match r1:
        case (+ew, +est):
          EXTR.k(xt, B, C, M.fs_apply(CE2.rdall(ms), C), RL53.look(RL62.Q0(B, C, o, z0), B, [], xt), es, Cn, ew, est)

# EXT on a plain standard input: plain(ms, z) extracted into C is
# fs_apply(rdall ms, C), given the run from the first look as a function of
# its invariant (rl53 RUN applied to the members' steps and the end)
def EXT_PLAIN(+xt: U32, +ms: List<&2, CE1.Mm>, +z: Nat, +C: Fs.World, +mm: Fs.Meta, +ks: List<&2, Fs.Kid>,
    +hc: {M.nget(Fs.nodes(C), Fs.cwd(C)) == Fs.NDir{mm, ks} : Fs.Node},
    +hu: {M.acct_id(Fs.users(C), "") == None{} : Maybe<&2, U32>}, +hg: {M.acct_id(Fs.groups(C), "") == None{} : Maybe<&2, U32>},
    +hI: {Nat.is_lt(List.length(&2, U32, CE2.plain(ms, z)), U64.up(64n, 1n)) == True{} : Bool}, +h8: {RL40.m8(CE2.plain(ms, z)) == CE2.plain(ms, z) : List<&2, U32>},
    +hm: {L2.mgz(CE2.plain(ms, z)) == False{} : Bool},
    +k0: U32, +ek: {k0 == Tar.wcap() : U32}, +o: U64.U64, +ho: {o == Tar.u64_max() : U64.U64}, +z0: U32, +ez: {z0 == 0 : U32},
    run: @i: RL53.INV(RL62.Q0(CE2.plain(ms, z), C, o, z0), CE2.plain(ms, z), CE2.plain(ms, z), RL62.X0(C)) -> RL53.RT(ms, RL62.Q0(CE2.plain(ms, z), C, o, z0), RL62.X0(C), CE2.plain(ms, z), [], xt))
    -> {Tar.run_extract(CE2.plain(ms, z), False{}, "-", xt, C) == M.fs_apply(CE2.rdall(ms), C) : Fs.World}:
  +B = CE2.plain(ms, z)
  EXTR(xt, B, ms, C, o, z0, RL62.START(xt, B, C, mm, ks, hc, k0, ek, hm, o, ho, z0, ez), run(RL62.INV0(B, C, o, z0, ez, hu, hg, hI, h8)))
