module

public import RieszChaos.ProofsB.SoftReverse.Sde6Dot
public import RieszChaos.ProofsB.E4Inc.E4TripleResidual

/-! # E3: the triple kernel `⟨γ(x,y), L(x,w)⟩` (prefix `sde6_`)

The distinct-triple sum of the residual kernel `m₀ - q` has second moment at most
`6 N⁻¹ Γ² a²`. Proof: `indeA_sub_proj_sq_le` followed by `tripleDot_integral_sq_le`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.E4Inc

/-- **E3.** Triple-kernel residual bound. -/
theorem sde6_triple (N : ℕ) (ν : Measure Phase) [IsProbabilityMeasure ν]
    (γ L : Phase → Phase → Pos) (hγm : Measurable (Function.uncurry γ))
    (hLm : Measurable (Function.uncurry L)) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hγb : ∀ x y, ‖γ x y‖ ≤ Mg) {b : ℝ} (hb0 : 0 ≤ b) (hLb : ∀ x y, ‖L x y‖ ≤ b)
    (hγmean : ∀ x, ∫ y, γ x y ∂ν = 0) (hLmean : ∀ x, ∫ y, L x y ∂ν = 0)
    {Γ a : ℝ} (hΓ : ∫ x, ∫ y, ‖γ x y‖ ^ 2 ∂ν ∂ν ≤ Γ ^ 2)
    (ha : ∀ x, ∫ z, ‖L x z‖ ^ 2 ∂ν ≤ a ^ 2) :
    ∫ W : Fin N → Phase,
        (indeA (fun x y w => inner ℝ (γ x y) (L x w) - ∫ x', inner ℝ (γ x' y) (L x' w) ∂ν) N W) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν) ≤
      6 * (N : ℝ)⁻¹ * (Γ ^ 2 * a ^ 2) := by
  have hM : ∀ x y z, |inner ℝ (γ x y) (L x z)| ≤ Mg * b := fun x y z =>
    (abs_real_inner_le_norm _ _).trans (by
      calc ‖γ x y‖ * ‖L x z‖ ≤ Mg * ‖L x z‖ :=
            mul_le_mul_of_nonneg_right (hγb x y) (norm_nonneg _)
        _ ≤ Mg * b := mul_le_mul_of_nonneg_left (hLb x z) hMg0)
  have hγint : ∀ x, Integrable (fun y => γ x y) ν := fun x =>
    Integrable.of_bound (sde6_sec_left hγm x).aestronglyMeasurable Mg
      (ae_of_all _ fun y => hγb x y)
  have hLint : ∀ x, Integrable (fun z => L x z) ν := fun x =>
    Integrable.of_bound (sde6_sec_left hLm x).aestronglyMeasurable b
      (ae_of_all _ fun z => hLb x z)
  have hc1 : ∀ x z, ∫ y, inner ℝ (γ x y) (L x z) ∂ν = 0 := by
    intro x z
    calc ∫ y, inner ℝ (γ x y) (L x z) ∂ν
        = ∫ y, inner ℝ (L x z) (γ x y) ∂ν :=
          integral_congr_ae (ae_of_all _ fun y => (real_inner_comm _ _).symm)
      _ = inner ℝ (L x z) (∫ y, γ x y ∂ν) := integral_inner (hγint x) _
      _ = 0 := by rw [hγmean x, inner_zero_right]
  have hc2 : ∀ x y, ∫ z, inner ℝ (γ x y) (L x z) ∂ν = 0 := by
    intro x y
    calc ∫ z, inner ℝ (γ x y) (L x z) ∂ν = inner ℝ (γ x y) (∫ z, L x z ∂ν) :=
          integral_inner (hLint x) _
      _ = 0 := by rw [hLmean x, inner_zero_right]
  have hm0 : Measurable (fun p : Phase × Phase × Phase => inner ℝ (γ p.1 p.2.1) (L p.1 p.2.2)) :=
    measurable_tripleDot_inner hγm hLm
  have hres := indeA_sub_proj_sq_le (N := N) ν
    (fun x y z => inner ℝ (γ x y) (L x z)) (Mg * b) hm0 hM hc1 hc2
  have hM2 := tripleDot_integral_sq_le (μ := ν) γ L hγm hLm hMg0 hb0 hγb hLb hΓ ha
  have hM2' : ∫ x : Fin 3 → Phase, (inner ℝ (γ (x 0) (x 1)) (L (x 0) (x 2))) ^ 2
      ∂(Measure.pi fun _ : Fin 3 => ν) ≤ Γ ^ 2 * a ^ 2 := by
    simpa only [tripleDotKernel] using hM2
  calc ∫ W : Fin N → Phase,
        (indeA (fun x y w => inner ℝ (γ x y) (L x w) - ∫ x', inner ℝ (γ x' y) (L x' w) ∂ν) N W) ^ 2
          ∂(Measure.pi fun _ : Fin N => ν)
      ≤ 6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → Phase, (inner ℝ (γ (x 0) (x 1)) (L (x 0) (x 2))) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => ν) := hres
    _ ≤ 6 * (N : ℝ)⁻¹ * (Γ ^ 2 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hM2' (by positivity)

end RieszChaos.ProofsB
