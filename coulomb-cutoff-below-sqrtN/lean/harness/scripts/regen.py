#!/usr/bin/env python3
"""Regenerate the oleans of the given modules and of every project module downstream of them.

Usage: python3 harness/scripts/regen.py [-j JOBS] [--dry-run] Module.Name [...]
Compiles with `lake env lean -o … -i …` in topological levels (JOBS files in parallel per level),
for use while provers hold `lake build` off (no trace files are written; a later full
`lake build` recompiles anyway).  Stops at the first level with an error.
"""
import argparse
import concurrent.futures
import glob
import os
import re
import subprocess
import sys


def graph():
    deps = {}
    for f in glob.glob('CoulombCutoff/**/*.lean', recursive=True) + ['CoulombCutoff.lean']:
        m = f[:-5].replace('/', '.')
        deps[m] = re.findall(r'^(?:public )?import (CoulombCutoff[\w.]*)', open(f).read(), re.M)
    return deps


def compile_module(m):
    path = m.replace('.', '/')
    out = f'.lake/build/lib/lean/{path}'
    os.makedirs(os.path.dirname(out), exist_ok=True)
    r = subprocess.run(['lake', 'env', 'lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-o', out + '.olean', '-i', out + '.ilean',
                        path + '.lean'], capture_output=True, text=True)
    errs = [l for l in r.stdout.splitlines() if ': error' in l]
    return m, r.returncode, errs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('-j', type=int, default=4)
    ap.add_argument('--dry-run', action='store_true')
    ap.add_argument('modules', nargs='+')
    a = ap.parse_args()
    deps = graph()
    down = set(a.modules)
    changed = True
    while changed:
        changed = False
        for m, ds in deps.items():
            if m not in down and m != 'CoulombCutoff' and any(d in down for d in ds):
                down.add(m)
                changed = True
    level = {}

    def lev(m):
        if m not in level:
            level[m] = 1 + max([lev(d) for d in deps.get(m, []) if d in down], default=-1)
        return level[m]
    for m in down:
        lev(m)
    for k in sorted(set(level.values())):
        batch = sorted(m for m in down if level[m] == k)
        print(f'level {k}: {len(batch)} modules', flush=True)
        if a.dry_run:
            print('  ' + ' '.join(batch))
            continue
        with concurrent.futures.ThreadPoolExecutor(a.j) as ex:
            bad = [r for r in ex.map(compile_module, batch) if r[1] != 0]
        for m, _, errs in bad:
            print(f'  FAILED {m}: ' + ' | '.join(errs[:3]))
        if bad:
            return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
