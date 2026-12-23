import RepulsiveChaos
/-!
Finds integrals (also `⨆`, `⨅`) whose integrand is a sum with a summand that does not depend on the variable of integration.
Reason: in Lean `∫ z, A z + C` means `∫ z, (A z + C)`; for a constant `C ≠ 0` on an infinite measure space this integral is `0` by default,
so such a statement is wrong without looking wrong. Write `(∫ z, A z) + C`. An integral with an explicit measure, `∫ z, A z ∂μ + C`, is safe.
A hit is not always an error: `∫ s in a..b, (1 + ℓ s)` is meant like this. Check each hit.
Usage: write `import <your root module>` as the first line of a copy of this file, change the name in the last line, and run it with `lake env lean`.
-/
open Lean Meta
/-- summands of an expression (through + and -) -/
partial def summands (e : Expr) : List Expr :=
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_,_,_,_,a,b]) => summands a ++ summands b
  | (``HSub.hSub, #[_,_,_,_,a,b]) => summands a ++ summands b
  | _ => [e]
partial def bad (e : Expr) : Bool := Id.run do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let mut r := false
  if let .const n _ := fn then
    if n == ``MeasureTheory.integral || n == ``intervalIntegral || n == ``MeasureTheory.lintegral || n == ``iSup || n == ``iInf then
      for a in args do
        if let .lam _ _ b _ := a then
          let b := b.headBeta
          let ss := summands b
          if ss.length ≥ 2 && ss.any (fun s => !s.hasLooseBVar 0) then r := true
  if r then return true
  match e with
  | .app f a => bad f || bad a
  | .lam _ t b _ => bad t || bad b
  | .forallE _ t b _ => bad t || bad b
  | .letE _ t v b _ => bad t || bad v || bad b
  | .mdata _ b => bad b
  | .proj _ _ b => bad b
  | _ => false
def scan (pre : Name) : MetaM Unit := do
  let env ← getEnv
  let mut out : Array Name := #[]
  let mut cnt := 0
  for (n, c) in env.constants.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless pre.isPrefixOf m || pre == .anonymous do continue
    cnt := cnt + 1
    let isDef := match c with | .defnInfo _ => true | _ => false
    if bad c.type || (isDef && (match c.value? with | some v => bad v | none => false)) then
      out := out.push (m ++ n)
  logInfo m!"{pre}: scanned {cnt}, suspicious {out.size}\n{out}"

run_meta scan `RepulsiveChaos
