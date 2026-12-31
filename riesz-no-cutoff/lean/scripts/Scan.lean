import Lean
open Lean System
/-! Reads every compiled module below the given directories, with its private part, and reports each
declaration that is an axiom or that uses `sorryAx` or a compiler axiom. Compiled files whose source
no longer exists are skipped.

usage: lake env lean --run Scan.lean DIR/.lake/build/lib/lean/LIBRARY ... -/

partial def walk (d : FilePath) (acc : Array FilePath) : IO (Array FilePath) := do
  let mut acc := acc
  for e in ← d.readDir do
    if ← e.path.isDir then acc ← walk e.path acc
    else if e.fileName.endsWith ".olean" then acc := acc.push e.path
  return acc
/-- The source file of a compiled module of a package. -/
def source (olean : String) : Option FilePath :=
  match olean.splitOn "/.lake/build/lib/lean/" with
  | [d, r] => some (FilePath.mk d / (FilePath.mk r).withExtension "lean")
  | [r] => match r.splitOn ".lake/build/lib/lean/" with
    | ["", r] => some ((FilePath.mk r).withExtension "lean")
    | _ => none
  | _ => none
def bad : List Name := [``sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler]
def main (args : List String) : IO UInt32 := do
  let mut tot := 0; let mut thms := 0; let mut mods := 0; let mut err := 0; let mut noPriv := 0; let mut old := 0
  for a in args do
    let mut fs ← walk a #[]
    if ← (FilePath.mk (a ++ ".olean")).pathExists then fs := fs.push (a ++ ".olean")
    for f in fs do
      let s := f.toString
      if let some p := source s then
        unless ← p.pathExists do old := old + 1; continue
      let mut parts := #[f]
      for x in [".server", ".private"] do
        if ← (FilePath.mk (s ++ x)).pathExists then parts := parts.push (s ++ x)
      if parts.size < 3 then noPriv := noPriv + 1
      let ds ← readModuleDataParts parts
      let some (md, _) := ds.back? | continue
      mods := mods + 1
      for c in md.constants do
        tot := tot + 1
        if c matches .thmInfo _ then thms := thms + 1
        if c matches .axiomInfo _ then IO.println s!"AXIOM {c.name} in {s}"; err := err + 1
        if c matches .opaqueInfo _ then IO.println s!"OPAQUE {c.name} in {s}"
        for d in bad do
          if c.getUsedConstantsAsSet.contains d then IO.println s!"USES {d}: {c.name} in {s}"; err := err + 1
  IO.println s!"modules {mods} (without private part {noPriv}), constants {tot}, theorems {thms}, problems {err}, without source {old}"
  return if err == 0 then 0 else 1
