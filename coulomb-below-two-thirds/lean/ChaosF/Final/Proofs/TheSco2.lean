module

public import ChaosF.Final.Proofs.TheFlow
public import ChaosF.Final.Proofs.TheLadder
public import ChaosF.Final.Proofs.TheSym2
public import RepulsiveChaos.Final.Example.Score

/-! # Thermal score, lemmas S1 (symmetry) and S2 (Hessian formula along characteristics)

`tsc_scoT`: the bracket `⟨v,ξ_v⟩ - ⟨V_0, D_ξV_0⟩` written with `E` and the characteristics (the γ-term of S2).
S1 `tsc_symm`: `D E` is symmetric. S2 `tsc_hess`: `D_z H_t = D(h ∘ φ_{0,t}) + γ · tsc_scoT`, with
`H_t = log f_t + γ|v|²/2`, `h = log g + γ|v|²/2`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The bracket of S2: `ξ ↦ ⟨v, ξ_v⟩ - ⟨V_0, D_ξ V_0⟩` written through `E` (`φ_{t,t} = id`, `P(s)` integrated over `[0,t]`). -/
noncomputable def tsc_scoT (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (w : Phase) :
    Phase →L[ℝ] ℝ :=
  (innerSL ℝ (E f t w.1)).comp (ContinuousLinearMap.fst ℝ Pos Pos)
    - (innerSL ℝ (E f 0 (φ 0 t w).1)).comp (fderiv ℝ (fun u : Phase => (φ 0 t u).1) w)
    - (∫ s in (0 : ℝ)..t, (innerSL ℝ (deriv (fun r : ℝ => E f r (φ s t w).1) s)).comp
        (fderiv ℝ (fun u : Phase => (φ s t u).1) w))

/-- S1 (symmetry of the spatial derivative of the self-field): `D E_t(x)` is symmetric for `t ∈ (-1,2)`. -/
theorem tsc_symm {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (x ξ k : Pos) :
    inner ℝ (fderiv ℝ (E f t) x ξ) k = inner ℝ (fderiv ℝ (E f t) x k) ξ :=
  tsy_symm_E hS ht x ξ k

end ChaosF.Proofs
