# The model's tgz round trip (it was gralha-deflate's PROOF.bend TG/TGZ and
# tar5's TGZu/TGZ): a gzip stream of batches whose bytes are a tarball
# (T.tarball: bsdtar heads, data, padding, trailer) reads back, by the
# pax-aware walk T.xunarchive, as the members' paths and data (T.names).
# TGZu/TGZ derive it from an instance of the gzip law, TG/TGZs instantiate
# it with gralha-gzip-frame's law gzip (its LAWS.bend, proven by its
# PROOF.bend); the tarball side is ustar's archive and archive_bytes laws.
# N is the strings' bound 65537, given as eN (as the ustar laws take it).
import Base
import ../../bend2-libs/deflate/roundtrip.bend as R
import ../../bend2-libs/gzip-frame/roundtrip.bend as GR
import ../../bend2-libs/gzip-frame/LAWS.bend as GzL
import ../../bend2-libs/gzip-frame/PROOF.bend as GzP
import ../../bend2-libs/ustar/tar.bend as T
import ../../bend2-libs/byte-words/lists.bend as BL
import ../../bend2-libs/proof-kit/lists.bend as Lk
import ../../bend2-libs/ustar/proof/bm1.bend as MD
import ../../bend2-libs/ustar/LAWS.bend as UL
import ../../bend2-libs/ustar/PROOF.bend as UP

# the tgz law from the gzip law's instance hg
def TGZu(+level: U32, +crc: U32, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +c: List<&2, MD.Mm>, -bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.tarball(MD.mup(c)) : List<&2, U32>}, +mok: {T.mmembers_okn(N, MD.mup(c)) == True{} : Bool}, +big: {BL.large(T.tarball(MD.mup(c))) == True{} : Bool}, +hg: {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}) -> {T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(MD.mup(c)))))) == T.names(MD.mup(c)) : List<&1, T.NMember>}:
  +XA = T.tarball(MD.mup(c))
  +e1 = Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(XA))), GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), XA,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(l))), XA, R.all_bytes(bs), Equal.sym(List<&2, U32>, R.all_bytes(bs), XA, same)),
    Equal.trans(List<&2, U32>, GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))), BL.bytes(R.all_bytes(bs)), XA, hg,
      Equal.trans(List<&2, U32>, BL.bytes(R.all_bytes(bs)), BL.bytes(XA), XA, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.bytes(l), R.all_bytes(bs), XA, same), UL.archive_bytes(MD.mup(c), N, eN, mok))))
  Equal.trans(List<&1, T.NMember>, T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(XA)))), T.xunarchive(XA), T.names(MD.mup(c)),
    Equal.cong(List<&2, U32>, List<&1, T.NMember>, l => T.xunarchive(l), GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(XA))), XA, e1),
    UL.archive(MD.mup(c), N, eN, mok, big))

def TGZ(+level: U32, +crc: U32, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, -ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, MD.Mm>, c => {MD.mup(c) == ms : List<&1, T.Member>}>, -bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.tarball(ms) : List<&2, U32>}, +mok: {T.mmembers_okn(N, ms) == True{} : Bool}, +big: {BL.large(T.tarball(ms)) == True{} : Bool}, +hg: {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}) -> {T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(ms))))) == T.names(ms) : List<&1, T.NMember>}:
  match r:
    case (+c, +ec):
      +same2 = Equal.trans(List<&2, U32>, R.all_bytes(bs), T.tarball(ms), T.tarball(MD.mup(c)), same, Equal.cong(List<&1, T.Member>, List<&2, U32>, l => T.tarball(l), ms, MD.mup(c), Equal.sym(List<&1, T.Member>, MD.mup(c), ms, ec)))
      +mok2 = Equal.trans(Bool, T.mmembers_okn(N, MD.mup(c)), T.mmembers_okn(N, ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.mmembers_okn(N, l), MD.mup(c), ms, ec), mok)
      +big2 = Equal.trans(Bool, BL.large(T.tarball(MD.mup(c))), BL.large(T.tarball(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => BL.large(T.tarball(l)), MD.mup(c), ms, ec), big)
      Equal.trans(List<&1, T.NMember>, T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(ms))))), T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(MD.mup(c)))))), T.names(ms),
        Equal.sym(List<&1, T.NMember>, T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(MD.mup(c)))))), T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(ms))))), Equal.cong(List<&1, T.Member>, List<&1, T.NMember>, l => T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(l))))), MD.mup(c), ms, ec)),
        Equal.trans(List<&1, T.NMember>, T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(MD.mup(c)))))), T.names(MD.mup(c)), T.names(ms), TGZu(level, crc, N, eN, c, bs, same2, mok2, big2, hg), Equal.cong(List<&1, T.Member>, List<&1, T.NMember>, l => T.names(l), MD.mup(c), ms, ec)))

# the tgz lemma from the gzip law for bs
def TG(+level: U32, +crc: U32, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, -ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, MD.Mm>, c => {MD.mup(c) == ms : List<&1, T.Member>}>, bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.tarball(ms) : List<&2, U32>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +mok: {T.mmembers_okn(N, ms) == True{} : Bool}, +big: {BL.large(T.tarball(ms)) == True{} : Bool}) -> {T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(ms))))) == T.names(ms) : List<&1, T.NMember>}:
  +bigb = Equal.trans(Bool, BL.large(R.all_bytes(bs)), BL.large(T.tarball(ms)), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), R.all_bytes(bs), T.tarball(ms), same), big)
  TGZ(level, crc, N, eN, ms, r, bs, same, mok, big, GzL.gzip(level, crc, bs, ok, bigb))

def TGZs(+level: U32, +crc: U32, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, ms: List<&1, T.Member>, bs: List<&1, List<&2, U32>>, +same: {R.all_bytes(bs) == T.tarball(ms) : List<&2, U32>}, +ok: {R.batches_ok(bs) == True{} : Bool}, +mok: {T.mmembers_okn(N, ms) == True{} : Bool}, +big: {BL.large(T.tarball(ms)) == True{} : Bool}) -> {T.xunarchive(GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(T.tarball(ms))))) == T.names(ms) : List<&1, T.NMember>}:
  TG(level, crc, N, eN, ms, MD.MDUP(ms), bs, same, ok, mok, big)
