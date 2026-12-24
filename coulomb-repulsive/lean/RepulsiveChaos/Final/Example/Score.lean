module

public import RepulsiveChaos.Final.Example.RegDefs

/-!
# Score of the example (plan `ExampleSplit`, stream A)

A1 `ex_score_formula` (formula for the score through the characteristics) and A2 `ex_score_bounds`.
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- (A1) Formula for the score: `log f_t = ℓ ∘ φ_{0,t}` with `ℓ = log exampleDensity` (B2, `Real.log` of the composite; positivity
D2), so the `v`-gradient at `z` is the Riesz representative of `Dℓ(φ z) ∘ Dφ(z) ∘ inr` (chain rule, `HasFDerivAt.comp`;
`gradient f x = (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ f x)` by definition).  [~40 lines] -/
theorem ex_score_formula {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : ExSetup f φ)
    (hM : MS f φ 1) {t : ℝ} (ht : t ∈ I2) (z : Phase) :
    score f t z = -((InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t z)).comp
        ((fderiv ℝ (φ 0 t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)))) := by
  have h0 : (0 : ℝ) ∈ I2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := hM
  have hφ1 : ContDiff ℝ 1 (φ 0 t) := ((hC t ht).2 0 h0).1
  have hfeq : ∀ w : Phase, f t w = exampleDensity (φ 0 t w) := fun w => by
    rw [← hS.datum]
    exact (CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hS.sol hS.char 0 t w).symm
  have hℓ : DifferentiableAt ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t z) :=
    (FinalProofs.contDiff_exampleDensity.differentiable (by norm_num) _).log (FinalProofs.exampleDensity_pos _).ne'
  have hφd : DifferentiableAt ℝ (φ 0 t) z := hφ1.differentiable (by norm_num) z
  have hcomp1 : HasFDerivAt (fun y : Phase => Real.log (exampleDensity (φ 0 t y)))
      ((fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t z)).comp (fderiv ℝ (φ 0 t) z)) z :=
    hℓ.hasFDerivAt.comp z hφd.hasFDerivAt
  have hinner : HasFDerivAt (fun v : Pos => (z.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hcomp2 : HasFDerivAt (fun v : Pos => Real.log (exampleDensity (φ 0 t (z.1, v))))
      (((fderiv ℝ (fun y : Phase => Real.log (exampleDensity y)) (φ 0 t z)).comp
        (fderiv ℝ (φ 0 t) z)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    HasFDerivAt.comp (f := fun v : Pos => (z.1, v)) z.2 hcomp1 hinner
  have hfun : (fun v : Pos => Real.log (f t (z.1, v))) =
      fun v => Real.log (exampleDensity (φ 0 t (z.1, v))) :=
    funext fun v => by rw [hfeq]
  unfold score gradient
  rw [hfun, hcomp2.fderiv, ContinuousLinearMap.comp_assoc]

end RepulsiveChaos.ExampleSplit
