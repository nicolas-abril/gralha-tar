#!/usr/bin/env python3
# The run lemma R and STOPS (proof/tm1.bend's corollary) for one step
# lemma: tm_run.bend.in with {I}, {P} (the invariant and potential, defs
# over Tar.Mt) and STEP (the step lemma's name, a def of type
#   (st, ans, mw, +B, {P(Mt{st, Mr{ans, mw, False}}) == B},
#    {I(Mt{st, Mr{ans, mw, False}}) == True}) -> T1.RP(I, P, 0n, B, m_turn(step(st, ans), mw))
# defined before it in the same file). tm1.bend must be imported as T1.
# Usage: python3 proof/gen_tm.py I P STEP  (prints the defs)
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
i, p, step = sys.argv[1:4]
t = open(os.path.join(here, 'tm_run.bend.in')).read()
sys.stdout.write(t.replace('{I}', i).replace('{P}', p).replace('STEP(', step + '('))
