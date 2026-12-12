# bridge-paxrs 3, layer 7h (hand): the CFile twins of rl51 HX and rp7 PX/SPXT.
#   HXF(f, o, T, t, n, base, sz, ip, x, v, os, ps, inp, out, th, tr, ms, log, B, h, Q, c):
#     from the ready look at WHead{t} over CFile{n, base, sz, ip} (fuel
#     1 + f), C steps reach rl51 XQE over CFile{n2, base2, sz, ip} at off
#     with the same Mw; xf7 WJF(T2, off + 512, n2, base2, sz, B, Q) (the
#     window holds the file B's bytes, Q left of the stream past the
#     member's header); off + 512 <= n2; or(eof(sz, base2, n2), n2 ==
#     wcap); base2 and off multiples of 4; lw(1 + f, o) < 1 + c + lw(f2, o2).
#     RL51.HX's tuple without eof2 (the file's eof is xf4 eof(sz, base2, n2)).
#   PXF: the same from the look at WMeta{M0(h), t + 512} at fuel f (rp7 PX's twin).
#   SPXFT(h, Q, pc): rp7 SPXT's twin over the file: FRONT's xf12 SJF over
#     head(h) ++ Q at t, t + 512 <= n, 4 | t, the member facts, |B| == sz,
#     m8(B) == B, hF (the world's file at ip is B), pc < lw(f, o).
import Base
import ../core.bend as Tar
import ../hdr.bend as Hs
import ../fs.bend as Fs
import ../fsm.bend as M
import ../fst.bend as Ft
import ./rl29.bend as RL29
import ./rl40.bend as RL40
import ./rl41.bend as RL41
import ./rl51.bend as RL51
import ./rp3.bend as RP3
import ./rp6.bend as RP6
import ./xf4.bend as XF4
import ./xf7.bend as XF7
import ./xf12.bend as XF12
import ../../bend2-libs/ustar/ustar.bend as Ustar
import ../../bend2-libs/ustar/hdr.bend as Hd
import ../../bend2-libs/ustar/tar.bend as UT
import ../../bend2-libs/ustar/SPEC.bend as U
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/array.bend as Arr
import ../../bend2-libs/proof-kit/nat.bend as Nt
import ../../bend2-libs/u64/u64.bend as U64

# rl51 HX over the file
def HXF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, U32, off => Sigma<&1, &1, U32, g => Sigma<&1, &1, List<&2, Tar.Kv>, kv =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}, e =>
  Sigma<&1, &1, XF7.WJF(T2, (off + 512 : U32), n2, base2, sz, B, Q), w =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, ho =>
  Sigma<&1, &1, {Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, na2 =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {U64.to_nat(base2) == RL41.dd(q) : Nat}>, hq =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, qo => {U32.to_nat(off) == RL41.dd(qo) : Nat}>, hqo =>
  {Nat.is_lt(RL29.lw(1n+f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool}>>>>>>>>>>>>>>>

def MKHXF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat,
    +C: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>,
    +e: {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(1n+f, o, Tar.AcWin{Tar.WHead{t}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    w: XF7.WJF(T2, (off + 512 : U32), n2, base2, sz, B, Q),
    +ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool},
    +na2: {Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool},
    +q: Nat, +eq: {U64.to_nat(base2) == RL41.dd(q) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},
    +hc: {Nat.is_lt(RL29.lw(1n+f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool})
    -> HXF(f, o, T, t, n, base, sz, ip, x, v, os, ps, inp, out, th, tr, ms, log, B, h, Q, c):
  (C, (f2, (o2, (T2, (n2, (base2, (off, (g, (kv, (e, (w, (ho, (na2, ((q, eq), ((qo, eqo), hc)))))))))))))))

# rp7 PX over the file (from the records' first look)
def PXF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat) -> Type:
  Sigma<&1, &1, Nat, C => Sigma<&1, &1, Nat, f2 => Sigma<&1, &1, U64.U64, o2 => Sigma<&1, &1, Arr.D.BT, T2 => Sigma<&1, &1, U32, n2 =>
  Sigma<&1, &1, U64.U64, base2 => Sigma<&1, &1, U32, off => Sigma<&1, &1, U32, g => Sigma<&1, &1, List<&2, Tar.Kv>, kv =>
  Sigma<&1, &1, {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WMeta{Tar.Mx{Tar.MLen{}, U64.from_u32(RP3.XL(h)), Ustar.padding(U64.from_u32(RP3.XL(h))), U64.zero(), 0, "", "", 0, False{}, U64.zero(), False{}, 0, []}, (t + 512 : U32)}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt}, e =>
  Sigma<&1, &1, XF7.WJF(T2, (off + 512 : U32), n2, base2, sz, B, Q), w =>
  Sigma<&1, &1, {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool}, ho =>
  Sigma<&1, &1, {Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool}, na2 =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, q => {U64.to_nat(base2) == RL41.dd(q) : Nat}>, hq =>
  Sigma<&1, &1, Sigma<&1, &1, Nat, qo => {U32.to_nat(off) == RL41.dd(qo) : Nat}>, hqo =>
  {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool}>>>>>>>>>>>>>>>

def MKPXF(+f: Nat, +o: U64.U64, +T: Arr.D.BT, +t: U32, +n: U32, +base: U64.U64, +sz: U64.U64, +ip: String, +x: Tar.Xs, +v: Bool, -os: Tar.Oq, +ps: M.Ps, +inp: List<&2, U32>, +out: List<&2, U32>, +th: U32, +tr: List<&2, Ft.Ev>, +ms: List<&2, Fs.Mut>, +log: List<&2, Fs.Xe>, +B: List<&2, U32>, +h: Hd.Mh, +Q: List<&2, U32>, +c: Nat,
    +C: Nat, +f2: Nat, +o2: U64.U64, +T2: Arr.D.BT, +n2: U32, +base2: U64.U64, +off: U32, +g: U32, +kv: List<&2, Tar.Kv>,
    +e: {Tar.m_steps(C, Tar.m_turn(Tar.pl_go(f, o, Tar.AcWin{Tar.WMeta{Tar.Mx{Tar.MLen{}, U64.from_u32(RP3.XL(h)), Ustar.padding(U64.from_u32(RP3.XL(h))), U64.zero(), 0, "", "", 0, False{}, U64.zero(), False{}, 0, []}, (t + 512 : U32)}, Arr.AR.toArr(T), Tar.CFile{n, base, sz, ip}}, x, v), Tar.Mw{os, ps, inp, out, th, tr, ms, log})) == Tar.m_turn(RL51.XQE(h, Arr.AR.toArr(T2), Tar.CFile{n2, base2, sz, ip}, f2, o2, x, v, off, n2, g, kv), Tar.Mw{os, ps, inp, out, th, tr, ms, log}) : Tar.Mt},
    w: XF7.WJF(T2, (off + 512 : U32), n2, base2, sz, B, Q),
    +ho: {Nat.is_lt(U32.to_nat(n2), Nat.add(U32.to_nat(off), 512n)) == False{} : Bool},
    +na2: {Bool.or(XF4.eof(sz, base2, n2), U32.is_eq(n2, Tar.wcap())) == True{} : Bool},
    +q: Nat, +eq: {U64.to_nat(base2) == RL41.dd(q) : Nat}, +qo: Nat, +eqo: {U32.to_nat(off) == RL41.dd(qo) : Nat},
    +hc: {Nat.is_lt(RL29.lw(f, o), 1n+Nat.add(c, RL29.lw(f2, o2))) == True{} : Bool})
    -> PXF(f, o, T, t, n, base, sz, ip, x, v, os, ps, inp, out, th, tr, ms, log, B, h, Q, c):
  (C, (f2, (o2, (T2, (n2, (base2, (off, (g, (kv, (e, (w, (ho, (na2, ((q, eq), ((qo, eqo), hc)))))))))))))))

# rp7 SPXT over the file, member facts fixed
def SPXFT(+h: Hd.Mh, +Q: List<&2, U32>, +pc: Nat) -> Type:
  @+f: Nat -> @+o: U64.U64 -> @+T: Arr.D.BT -> @+t: U32 -> @+n: U32 -> @+base: U64.U64 -> @+sz: U64.U64 -> @+ip: String -> @+x: Tar.Xs -> @+v: Bool -> @+oc: RP6.OC ->
  @+ps: M.Ps -> @+inp: List<&2, U32> -> @+out: List<&2, U32> -> @+th: U32 -> @+tr: List<&2, Ft.Ev> -> @+ms: List<&2, Fs.Mut> -> @+log: List<&2, Fs.Xe> -> @+B: List<&2, U32> ->
  @j: XF12.SJF(T, t, n, base, sz, B, BL.app(BL.str_bytes(Hd.head(h)), Q)) -> @+hf: {Nat.is_lt(U32.to_nat(n), Nat.add(U32.to_nat(t), 512n)) == False{} : Bool} ->
  @+q: Nat -> @+eq: {U32.to_nat(t) == RL41.dd(q) : Nat} ->
  @+he: {List.is_empty(&2, U32, U.bsd_recs(UT.spec_of(h))) == False{} : Bool} -> @+hon: {Tar.xs_on(x) == True{} : Bool} -> @+hg: {Tar.xs_gk(x) == [] : List<&2, Tar.Kv>} ->
  @+hS: {U64.to_nat(sz) == List.length(&2, U32, B) : Nat} -> @+h8: {RL40.m8(B) == B : List<&2, U32>} ->
  @+hF: {Tar.wfile(M.ps_w(ps), Hs.utf8(ip)) == Some{B} : Maybe<&2, List<&2, U32>>} ->
  @+hc: {Nat.is_lt(pc, RL29.lw(f, o)) == True{} : Bool} ->
  PXF(f, o, T, t, n, base, sz, ip, x, v, RP6.oqc(oc), ps, inp, out, th, tr, ms, log, B, h, Q, pc)
