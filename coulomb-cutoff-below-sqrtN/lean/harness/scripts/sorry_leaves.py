#!/usr/bin/env python3
"""List the sorry leaves of declarations: the reachable constants whose own value uses sorryAx.

Usage: python3 harness/scripts/sorry_leaves.py Module.Name decl1 [decl2 ...]
(names without the `CoulombCutoff.` prefix are prefixed). Needs fresh oleans (regen.py first).
The Lean helper is written to a temporary file outside the library.
"""
import os, subprocess, sys, tempfile

HELPER = r'''
open Lean Elab Command

/-- Constants reachable from `root` whose own value mentions `sorryAx`. -/
partial def sorryLeavesOf (root : Name) : CommandElabM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack := #[root]
  let mut out := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let deps := ci.getUsedConstantsAsSet
    if deps.contains ``sorryAx then out := out.push n
    for d in deps do
      unless seen.contains d do stack := stack.push d
  return out

elab "#sorry_leaves " id:ident : command => do
  let leaves ← sorryLeavesOf id.getId
  logInfo m!"{id.getId}: {leaves.size} leaves: {leaves}"
'''

def main():
    if len(sys.argv) < 3:
        print(__doc__); sys.exit(1)
    mod, decls = sys.argv[1], sys.argv[2:]
    decls = [d if d.startswith('CoulombCutoff.') else 'CoulombCutoff.' + d for d in decls]
    src = f'import {mod}\n' + HELPER + '\n'.join(f'#sorry_leaves {d}' for d in decls) + '\n'
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False) as fh:
        fh.write(src); path = fh.name
    try:
        r = subprocess.run(['lake', 'env', 'lean', path], capture_output=True, text=True)
        print(r.stdout + r.stderr)
    finally:
        os.unlink(path)

if __name__ == '__main__':
    main()
