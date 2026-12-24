import Lean

/-!
# Two modules state the same thing

`lake env lean --run scripts/CompareStatements.lean Challenge Solution NAME…`

For each `NAME`: its type (and its value, unless it is a theorem) is the same term in the two modules, and the same holds
for every constant which occurs in it, directly or through other constants, down to Mathlib. For theorems only the types
are compared, and proofs inside definitions are compared by the proposition which they prove. The constants which come from Mathlib or Lean are the same in both, since the version is the same: they are
recognised by their module and not opened. The program also prints the axioms on which each `NAME` depends in the second
module and fails when one of them is not standard.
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
such lemma by the proposition which it proves: two proofs of one proposition are equal. Likewise the auxiliary function
`X.match_k` of a `match` is named after the first definition of the file which uses it, so it is replaced by its value. -/
def eraseProofs (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls =>
      if n.isInternal && (n.componentsRev.headD .anonymous).toString.startsWith "_proof_" then
        (env.find? n).map fun c => .app (.const `proofOf []) (c.type.instantiateLevelParams c.levelParams ls)
      else if (n.componentsRev.headD .anonymous).toString.startsWith "match_" then
        (env.find? n).bind fun c => c.value?.map (·.instantiateLevelParams c.levelParams ls)
      else none
    | _ => none

/-- Compare the closure of `roots`; returns the names compared and the differences. -/
partial def compareFrom (e1 e2 : Environment) (roots : List Name) : Array Name × Array String := Id.run do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut names := #[]
  let mut errors := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match e1.find? n, e2.find? n with
      | some c1, some c2 =>
        unless isLocal e1 n || isLocal e2 n do continue
        names := names.push n
        if c1.levelParams != c2.levelParams || 
            (meaning c1).map (eraseProofs e1) != (meaning c2).map (eraseProofs e2) || attached c1 != attached c2 then
          errors := errors.push s!"different: {n}"
        todo := attached c1 ++ (meaning c1).flatMap (fun e => (eraseProofs e1 e).getUsedConstants.toList.filter (· != `proofOf)) ++ todo
      | none, _ => errors := errors.push s!"missing in the first module: {n}"
      | _, none => errors := errors.push s!"missing in the second module: {n}"
  return (names, errors)

/-- The command line program. -/
def main (args : List String) : IO UInt32 := do
  let m1 :: m2 :: names := args | IO.eprintln "usage: MODULE1 MODULE2 NAME…"; return 2
  if names.isEmpty then IO.eprintln "no name given"; return 2
  initSearchPath (← findSysroot)
  let load (m : String) : IO Environment := importModules #[{ module := m.toName }] {}
  let e1 ← load m1
  let e2 ← load m2
  let roots := names.map String.toName
  let (seen, errors) := compareFrom e1 e2 roots
  for e in errors do IO.println s!"error: {e}"
  IO.println s!"constants compared: {seen.size}, differences: {errors.size}"
  let mut bad := !errors.isEmpty
  for n in roots do
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO { fileName := "", fileMap := default } { env := e2 }
    IO.println s!"axioms of {n}: {axs}"
    if axs.any fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a) then bad := true
  return if bad then 1 else 0
