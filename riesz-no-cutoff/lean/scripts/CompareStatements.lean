import Lean

/-!
# Two modules state the same thing

`lake env lean --run scripts/CompareStatements.lean Challenge Solution NAME…` (the library is imported at level `exported`).

`Challenge` is read from its compiled file alone (`readModuleData`), without its imports, so that the statements of
`Challenge.lean` (which imports all of Mathlib) and the library can be loaded in one process: the memory map limit of
the operating system does not allow two full Mathlib environments. `Solution` is a comma-separated list of modules of the
library, which are imported with all their dependencies. The file `Challenge.olean` must be found by `LEAN_PATH`.

For each `NAME`: its type (and its value, unless it is a theorem) is the same term in the two modules, and the same holds
for every constant which occurs in it, directly or through other constants, down to Mathlib. For theorems only the types
are compared, and proofs inside definitions are compared by the proposition which they prove. The constants which come from
Mathlib or Lean are the same in both, since the version is the same: they are not opened, and a constant of the library
which is not in `Challenge` is reported as missing. The program fails only on differences. The axioms are not checked here: at the level
`exported`, in which the library is imported, theorems appear as axioms; `audit.sh` checks them with `#print axioms`.
-/

open Lean

/-- Is the constant declared in one of the project's own modules? -/
def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some i => match env.header.moduleNames[i.toNat]! with
    | m => !([`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
        `LeanSearchClient].contains m.getRoot)

/-- The terms which fix the meaning of a constant. -/
def meaning : ConstantInfo → List Expr
  | .thmInfo i => [i.type]
  | .inductInfo i => [i.type]
  | c => c.type :: c.value?.toList

/-- Constants attached to an inductive type. -/
def attached : ConstantInfo → List Name
  | .inductInfo i => i.ctors
  | _ => []

/-- Lean stores proofs inside definitions as lemmas `X._proof_k`, once per file, so `X` depends on the file. Replace each
such lemma by the proposition which it proves (itself with its own proofs replaced): two proofs of one proposition are equal.
Likewise the auxiliary function `X.match_k` of a `match` is named after the first definition of the file which uses it, so
it is replaced by its value. -/
partial def eraseProofs (find : Name → Option ConstantInfo) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      if n.isInternal && (n.componentsRev.headD .anonymous).toString.startsWith "_proof_" then
        (find n).map fun c => .app (.const `proofOf []) (eraseProofs find (c.type.instantiateLevelParams c.levelParams ls))
      else if (n.componentsRev.headD .anonymous).toString.startsWith "match_" then
        (find n).bind fun c => c.value?.map fun v => eraseProofs find (v.instantiateLevelParams c.levelParams ls)
      else none
    | _ => none

/-- Compare the closure of `roots`; returns the names compared and the differences. The first module is given by its
constants (`c1`), the second by its environment. -/
partial def compareFrom (c1 : Std.HashMap Name ConstantInfo) (e2 : Environment) (roots : List Name) :
    Array Name × Array String × Array (Name × List Expr × List Expr) := Id.run do
  let find1 : Name → Option ConstantInfo := fun n => c1.get? n
  let find2 : Name → Option ConstantInfo := fun n => e2.find? n
  -- auxiliary proofs and matchers of Mathlib are not in `Challenge`: they are read from the library environment, which
  -- has the same Mathlib (the same version); only the erasure of proofs uses this fallback
  let erase1 : Name → Option ConstantInfo := fun n => match c1.get? n with
    | some c => some c
    | none => e2.find? n
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut names := #[]
  let mut errors := #[]
  let mut suspects : Array (Name × List Expr × List Expr) := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let local1 := (find1 n).isSome
      let local2 := (find2 n).isSome && isLocal e2 n
      unless local1 || local2 do continue
      names := names.push n
      match find1 n, find2 n with
      | some c1, some c2 =>
        if c1.levelParams != c2.levelParams || attached c1 != attached c2 then
          errors := errors.push s!"different: {n}"
        else if (meaning c1).map (eraseProofs erase1) != (meaning c2).map (eraseProofs find2) then
          -- not equal after the erasure: decided below by definitional equality in the library environment
          suspects := suspects.push (n, (meaning c1).map (eraseProofs erase1), (meaning c2).map (eraseProofs find2))
        todo := attached c1 ++ (meaning c1).flatMap (fun e => (eraseProofs erase1 e).getUsedConstants.toList.filter (· != `proofOf)) ++ todo
      | none, _ => errors := errors.push s!"missing in the first module: {n}"
      | _, none => errors := errors.push s!"missing in the second module: {n}"
  return (names, errors, suspects)

/-- The constants of a module, read from its compiled file without importing its dependencies. -/
def readConstants (path : System.FilePath) : IO (Std.HashMap Name ConstantInfo) := do
  let (data, _) ← readModuleData path
  let mut m : Std.HashMap Name ConstantInfo := {}
  for n in data.constNames, c in data.constants do
    m := m.insert n c
  return m

/-- Definitional equality of two lists of terms, pairwise, in all transparency modes. -/
def defEqAll (ts1 ts2 : List Expr) : MetaM Bool := do
  if ts1.length != ts2.length then return false
  for (a, b) in ts1.zip ts2 do
    unless (← Meta.withTransparency .all (Meta.isDefEq a b)) do return false
  return true

/-- The command line program. -/
def main (args : List String) : IO UInt32 := do
  let m1 :: m2 :: names := args | IO.eprintln "usage: MODULE1 MODULE2[,MODULE…] NAME…"; return 2
  if names.isEmpty then IO.eprintln "no name given"; return 2
  initSearchPath (← findSysroot)
  let c1 ← readConstants (← findOLean m1.toName)
  let mods := (m2.splitOn ",").map fun m => ({ module := m.toName } : Import)
  let e2 ← importModules mods.toArray {} (level := OLeanLevel.exported)
  let roots := names.map String.toName
  let (seen, errors0, suspects) := compareFrom c1 e2 roots
  let mut errors := errors0
  let mut accepted := 0
  for (n, ts1, ts2) in suspects do
    -- the erased terms differ: they are accepted only if they are definitionally equal (all transparency), in the
    -- library environment, term by term (no name is ignored)
    let ok : Bool ← try
        let (b, _) ← (defEqAll ts1 ts2).run' {} {} |>.toIO { fileName := "", fileMap := default } { env := e2 }
        pure b
      catch _ => pure false
    if ok then
      accepted := accepted + 1
      IO.println s!"definitionally equal, accepted: {n}"
    else
      errors := errors.push s!"different: {n}"
  for e in errors do IO.println s!"error: {e}"
  IO.println s!"constants compared: {seen.size}, differences: {errors.size}, accepted by definitional equality: {accepted}"
  let bad := !errors.isEmpty
  return if bad then 1 else 0
