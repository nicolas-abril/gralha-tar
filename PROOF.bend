# Proofs of LAWS.bend (phase 2), from the proofs in proof/ (layers listed in
# each file's header) over the libraries' code and proofs in ../bend2-libs.
# proof/tgz.bend is the model's tgz round trip from gralha-gzip-frame's
# gzip law; it is checked here too.
#
# Phase 2 restated every law over fs.bend's World (LAWS.bend) and proved
# each again below over the new world. The phase-1 proofs that no longer
# checked (over the old List<Wf> world and the old runners Wt/Xt) were
# removed from proof/; what is left there is in this file's import closure
# or regenerates a file in it.
import Base
import ./LAWS.bend as Laws
import ./proof/bh.bend as Bh
import ./proof/tgz.bend as Tgz
import ./proof/su5.bend as Su
import ./proof/sx7.bend as Sa
import ./proof/sx23.bend as Sf
import ./proof/cr3.bend as Cr
import ./proof/cr20.bend as Cr20
import ./proof/cr38.bend as Cr38
import ./proof/tm3.bend as Tm
import ./proof/gzr8.bend as Gzb
import ./proof/wr1.bend as WR1
import ./proof/wr2.bend as WR2
import ./proof/wr3.bend as WR3
import ./proof/cg9c1.bend as CG9C1
import ./proof/pz8x.bend as PZ8X
import ./proof/hl1.bend as HL1

# A header whose checksum fails stops the walk there: proof/bh.bend. The
# walk goes to the deferred directories' pass (x_fin), whose every move is
# an fs call, a message or the end (never QEntry or QWrite), so the entry
# log stays as it was, at any fuel.
def Laws.tar_bad_header(fuel, f, a, name, size, off, n, extract, verbose, files):
  Bh.BADH(fuel, f, a, name, size, off, n, extract, verbose, files)

# Unprivileged extraction: proof/su1-su5.bend. As non-root, every move of
# the fs layer asks no chown and no device mknod and keeps the Xs
# non-root (su1); the walk and the input's start hand on only such
# requests (su3, su4); each step keeps the run fine (su5's STEP), so does
# the run at any depth (RUN), and a fine run's trace is unprivileged (FIN).
def Laws.tar_unprivileged(bytes, gz, w, nr):
  Su.UNPRIV(bytes, gz, w, nr)

# Safe extraction whatever the filesystem answers: proof/sx1-sx7.bend and
# sxr1-sxr4.bend. Each state of tar x tracks the handles it will hold
# (sx2's invariant: a subsequence of the trace's), the fs layer's moves keep
# it (sx4-sx6), so do the walk and the input's start (sxr1-sxr4); each step
# hands on its Go with that invariant (STEP), any answer from the list keeps
# the run fine (TURN), so does the run at any depth (RUN), and a fine run's
# trace is safe (FIN).
def Laws.tar_safe_any(bytes, gz, answers):
  Sa.SAFEANY(bytes, gz, answers)

# Safe extraction on the model: proof/sx8-sx23.bend. The model's run is
# replayed from w (fst.bend's xrun: the names each call changed, Fs.Mut);
# each state of tar x keeps its stack's descriptors the replay's ghosts of
# safe directories (sx8-sx11's J: xs_ok, swa, gin; sx18's Bool view for the
# reading states), so every logged change is inside; the fs layer's moves
# keep it (sx14-sx16), so do the deferred pass and the walk (sx17,
# sx19-sx21); each step hands on its Go with that invariant (sx22's STEP),
# the model's answer keeps the run fine (sx12-sx13's TURN), so does the run
# at any depth (sx23's RUN), and a fine run's replay is inside (FIN).
def Laws.tar_safe(bytes, gz, w):
  Sf.SAFE(bytes, gz, w)

# A dead tar c left a prefix of its stream: proof/cr1-cr3.bend. The run with
# its limits checked and the run with them off (create_stream) move in
# lockstep: the flag is read only by pm_check, every other create def hands
# it on (cr1, one lemma per def), so each step from a create state gives
# the same request, answered the same (cr2's STEP, TURN), until a check
# kills the first run; from then on the second only appends to its output
# (OUTG, MONO). The prefix holds for every run (RUN, FIN); dead is not used.
def Laws.tar_dead_prefix(w, roots, gz, level, threads, dead):
  Cr.DEADP(w, roots, gz, level, threads, dead)

# tar c dies when the check fails: proof/cr4-cr20.bend. Every create state
# of the checked run carries the scan's invariant (cr7's CW/CM over the
# model's walk, cr8's J; cr9-cr18: one lemma per scan move, the member's
# emission and pm_check against Wo.create_ok's per-entry checks), each step
# keeps it (cr19's STEP) and the run at any depth does (cr20's RUN); a
# stopped state only ended if create_ok held (cr8's GR), so with create_ok
# False the run did not end: it died (CK, TAR_CHECK).
def Laws.tar_check(w, roots, gz, level, threads, ok, we, sm, bad):
  Cr20.TAR_CHECK(w, roots, gz, level, threads, ok, we, sm, bad)

# tar c dies exactly when the check fails: proof/cr24-cr38.bend. With
# create_ok False, TAR_CHECK. With it True the run stops within its depth:
# a potential per create state (cr30's phi, under cr30's im) drops at every
# step (cr31-cr37: one lemma per state, cr37's TDEC), the start's is below
# 2^64 (cr38's STT, NB1), so cr24's run lemma stops it (cr38's STOPS); Q
# there (cr20's RUN) says a stopped state ended iff create_ok held.
def Laws.tar_dies(w, roots, gz, level, threads, ok, we, sm):
  Cr38.TAR_DIES(w, roots, gz, level, threads, ok, we, sm)

# tar x stops within its 2^112 steps: proof/tm1-tm3.bend. A potential per
# state of tar x (tm2's sp: four times the walk's fuel f + 2^21 o, plus a
# constant per state; the start 4 + 4 2^85) drops at every step: the walk
# and the fs layer spend fuel or a unit of o on every request (tm2), each
# step hands on a fine state of lower potential or a request that ends the
# run (tm3's STEP, TURN), and tm1's run lemma stops a run whose potential
# is below 2^depth (R, STOPS).
def Laws.tar_total(bytes, gz, w):
  Tm.TOTAL(bytes, gz, w)

# tar x of damaged gzip input dies: proof/gzr1-gzr8.bend. The reader's
# reachable states (gzr1) never finish on damaged input (gzr2: DM, from
# gralha-gzip-frame's damage law); each request of the gzip walk keeps a
# reached state (gzr4-gzr6's GI: the window, fill, yield and park of
# pl_go, and the fs layer between), the model answers so the run goes on
# (gzr7's Q, TURN), every step keeps Q (gzr8's STEP; the start's first
# fill passes gin's magic test, MTWk), and the run, which stops (tm3's
# TOTAL), stops dead (FIN, LAW).
def Laws.tar_gz_bad(bytes, gz, out, v, isb, hz, ho, gin, w):
  Gzb.LAW(bytes, gz, out, v, isb, hz, ho, gin, w)

# tar t lists the entries tar c saw: proof/wr1.bend (TENTW) over the
# create run's entry log (cl27's PEN, ce24's TAR_ENTRIES) with the gzip
# frame's encoder (cg9c1's CE_GZ) and its plain walk (pz8x's PXZL0).
def Laws.tar_entries(w, roots, gz, level, threads, ok, alive, sm):
  WR1.TENTW(CG9C1.CE_GZ(), PZ8X.PXZL0())(w, roots, gz, level, threads, ok, alive, sm)

# tar c then tar x gives the roots back: proof/wr2.bend (TREALW, rl67's
# TREAL) from the entry log (wr1's PENW) and tar x's replay of the stream
# (wr2's PXSW: the gzip reader over CE_GZ, pz8x's PXZL0 and PXAL0).
def Laws.tar_real(w, roots, gz, level, threads, ok, alive, sm):
  WR2.TREALW(CG9C1.CE_GZ(), CG9C1.CE_GZ(), PZ8X.PXZL0(), PZ8X.PXZL0(), PZ8X.PXAL0())(w, roots, gz, level, threads, ok, alive, sm)

# The command line: proof/wr3.bend (TCLID, cl33's TCLIZ) from the entry
# log, tar x's replay over the stream and over the archive file (wr3's
# PXFW, pz8x's PXFL0), and the archive file's fresh inode (hl1's PTQA_MK).
# Direct-call form: the applied-lambda form overflows the checker here.
def Laws.tar_cli(z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive):
  WR3.TCLID(CG9C1.CE_GZ(), CG9C1.CE_GZ(), CG9C1.CE_GZ(), PZ8X.PXZL0(), PZ8X.PXZL0(), PZ8X.PXZL0(), PZ8X.PXAL0(), PZ8X.PXFL0(), HL1.PTQA_MK(), z, cv, k, xv, w, roots, threads, f, ok, fo, sm, hL, alive)
