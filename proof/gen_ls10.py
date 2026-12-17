#!/usr/bin/env python3
# python3 proof/gen_ls10.py > proof/ls10.bend
# bridge-list, layer 10: ls9 MT48's twin for the size-0 kinds over stdin
# (CIn), as wk8's tail at that source (gen_wk8.py, MODE "I").
import os
here = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(here, "gen_wk8.py")).read(), {"MODE": "I", "__file__": os.path.join(here, "gen_wk8.py")})
