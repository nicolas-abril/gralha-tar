# Bounds-check cutoff experiment

The current cutoff of 16 had the best geometric mean in this screen.
There was no material memory advantage to lowering it.

I used stock `opt/integration` at `2da46c66` and `bend-benchmarks` at
`aef9629` on macOS ARM64, Apple Clang 17, -O3, one CPU thread, GPU off.
The 262 programs include all 17 core runtime benchmarks, verified to
match the integration checkout after removing attribution headers.
No tar-specific compiler patches or changes to benchmark sources were used.

The C backend emits two loop bodies when it can check array bounds at
entry. The countdown must meet the cutoff before those checks run.
I counted entries by countdown in a separate build, before the bounds
tests. Counts indicate opportunities, not successful bounds tests.
Of 599 sites in 135 programs, 51 programs entered a loop with a countdown
of 4 to 15. The 28 programs with at least 10,000 such entries accounted
for 853,307,680 of 853,309,861 entries. No core benchmark entered in
that range. Programs without sites were compiled to C only.

I varied only the cutoff in the generated C guard, keeping every safety
check. The cost variant uses four iterations per distinct entry condition,
capped at 16. The timed builds contained no counters. Every run used
the suite's standard arguments and passed its expected-output check.
After one warmup, I rotated the five variants over three measured runs
per program. Each program has equal weight in the geometric mean of
median elapsed times relative to the default. Positive values are slower.

| Cutoff | Elapsed change | CPU time change | Clang total, s |
|---|---:|---:|---:|
| 16 | baseline | baseline | 14.44 |
| 15 | +0.22% | +0.26% | 14.62 |
| 8 | +0.74% | +0.76% | 14.72 |
| 4 | +1.14% | +1.20% | 14.44 |
| Cost | +0.86% | +0.90% | 14.46 |

Peak runtime RSS changed by at most 0.02 MiB per program across medians.
The 28 programs shared 9.57 s of Bend emission with 427 MiB maximum
peak RSS. Clang peaked at about 125 MiB for each set. Build times sum
per-file elapsed time from single builds with some concurrent work.
They give a rough cost estimate only.

[Coverage](bounds-coverage.csv) records emitted sites, Bend emission
time and peak RSS, and entry counts from 0 to 15. [Timings](bounds-timings.csv)
contains per-run samples. Each binary's single Clang build measurement
is repeated on its rows. The main series is called `timelog`. The
`recheck` series repeats every comparison with an absolute difference
of at least 2%, using one warmup and six timed runs.

All six flagged comparisons were slower again in the repeat. Parallel ML
OCaml Game of Life regressed 19.6% at 8, 20.1% at 4 and 19.6% under
the cost rule. At 4, SciMark sparse matrix multiplication regressed
3.1% and fannkuch-redux 2.9%. At 15, k-nucleotide regressed 2.6%
despite zero observed entries at exactly 15. That last result cannot
be explained by switching paths on this input. Repeated timings of the
same binaries do not isolate code layout or other code generation effects.
