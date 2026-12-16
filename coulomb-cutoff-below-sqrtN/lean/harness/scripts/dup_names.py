#!/usr/bin/env python3
"""List public declaration names defined in more than one file of the library.

Two public declarations with the same full name in different modules make every module that
imports both fail ("environment already contains"), in particular the root `CoulombCutoff.lean`.
Lean accepts the import when both are theorems with the same statement (still to be merged);
a hit with different statements breaks the build.  Heuristic scan (namespace tracking, `private`
skipped); confirm a hit by importing both modules into a scratch file.
Exit status 1 if a duplicate is found.
"""
import collections
import glob
import re
import sys

PAT = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:protected\s+)?(?:noncomputable\s+)?'
                 r'(theorem|lemma|def|abbrev|structure|class)\s+([^\s(:{\[]+)')


def main() -> int:
    seen = collections.defaultdict(list)
    for f in sorted(glob.glob('CoulombCutoff/**/*.lean', recursive=True)):
        ns = []
        for i, line in enumerate(open(f, encoding='utf-8')):
            if line.startswith('private '):
                continue
            m = re.match(r'^namespace\s+(\S+)', line)
            if m:
                ns.append(m.group(1))
                continue
            m = re.match(r'^end\s+(\S+)', line)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
                continue
            m = PAT.match(line)
            if m:
                seen['.'.join(ns + [m.group(2)])].append(f'{f}:{i + 1}')
    dups = {k: v for k, v in seen.items() if len(v) > 1}
    for k, v in sorted(dups.items()):
        print(k, ' '.join(v))
    return 1 if dups else 0


if __name__ == '__main__':
    sys.exit(main())
