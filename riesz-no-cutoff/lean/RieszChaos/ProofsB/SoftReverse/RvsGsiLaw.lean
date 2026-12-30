module

public import RieszChaos.ProofsB.SoftReverse.RvsGsiDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Complex Set Filter Topology
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

lemma rvs_gsi_charFun {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ξ : RvsV m) :
    charFun (((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))).map
      (fun q : RvsV m × RvsV m => rvsU p q.1 q.2)) ξ
      = charFun (stdGaussian (RvsV m)) ξ := by
  rw [charFun_apply, integral_map (rvsU_continuous p).measurable.aemeasurable
    (by fun_prop : Continuous fun x : RvsV m => cexp (⟪x, ξ⟫ * I)).aestronglyMeasurable]
  have hpt : ∀ q : RvsV m × RvsV m, cexp (⟪rvsU p q.1 q.2, ξ⟫ * I)
      = cexp (⟪q.1, √p • ξ⟫ * I) * cexp (⟪q.2, √(1 - p) • ξ⟫ * I) := by
    intro q
    rw [← Complex.exp_add]
    congr 1
    unfold rvsU
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
    push_cast
    ring
  simp only [hpt]
  have hprod := integral_prod_mul (μ := stdGaussian (RvsV m)) (ν := stdGaussian (RvsV m))
    (fun x : RvsV m => cexp (⟪x, √p • ξ⟫ * I)) (fun x : RvsV m => cexp (⟪x, √(1 - p) • ξ⟫ * I))
  simp only at hprod
  rw [hprod, ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have e1 : ‖√p • ξ‖ = √p * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have e2 : ‖√(1 - p) • ξ‖ = √(1 - p) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have s1 : √p ^ 2 = p := Real.sq_sqrt hp0
  have s2 : √(1 - p) ^ 2 = 1 - p := Real.sq_sqrt (by linarith)
  have s1' : ((√p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by exact_mod_cast s1
  have s2' : ((√(1 - p) : ℝ) : ℂ) ^ 2 = 1 - (p : ℂ) := by exact_mod_cast s2
  rw [e1, e2]
  push_cast
  linear_combination (-(((‖ξ‖ : ℝ) : ℂ) ^ 2) / 2) * s1' + (-(((‖ξ‖ : ℝ) : ℂ) ^ 2) / 2) * s2'

/-- The image of `γ ⊗ γ` under `(w,w') ↦ √p w + √(1−p) w'` is `γ`. -/
theorem rvs_gsi_law {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))).map
      (fun q : RvsV m × RvsV m => rvsU p q.1 q.2) = stdGaussian (RvsV m) :=
  Measure.ext_of_charFun (funext fun ξ => rvs_gsi_charFun hp0 hp1 ξ)

/-- Transfer: `E φ(U(w,w')) = E φ(W)` for measurable `φ`. -/
theorem rvs_gsi_integral {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : RvsV m → ℝ) (hφ : Measurable φ) :
    ∫ q, φ (rvsU p q.1 q.2) ∂((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m)))
      = ∫ x, φ x ∂(stdGaussian (RvsV m)) := by
  calc ∫ q, φ (rvsU p q.1 q.2) ∂((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m)))
      = ∫ y, φ y ∂(((stdGaussian (RvsV m)).prod (stdGaussian (RvsV m))).map
          (fun q : RvsV m × RvsV m => rvsU p q.1 q.2)) :=
        (integral_map (rvsU_continuous p).measurable.aemeasurable hφ.aestronglyMeasurable).symm
    _ = ∫ x, φ x ∂(stdGaussian (RvsV m)) := by rw [rvs_gsi_law hp0 hp1]

end RieszChaos.ProofsB
