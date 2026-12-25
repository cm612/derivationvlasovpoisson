module

public import ChaosF.Final.Proofs.WpoB

/-! # Job WPO, step W3a (E1): the vector-valued phase mollification `wpo_molF`.

`wpo_molF ψ η z = ∫ η(y) • ψ(z - y)` for `ψ : Phase → F`; the scalar case is `wpo_mol`.
Derivative, commutation with continuous linear maps and the sup bound. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- The vector-valued phase mollification. -/
noncomputable def wpo_molF (ψ : Phase → F) (η : Phase → ℝ) (z : Phase) : F :=
  ∫ y : Phase, η y • ψ (z - y)

theorem wpo_molF_real (ψ η : Phase → ℝ) (z : Phase) : wpo_molF ψ η z = wpo_mol ψ η z := by
  unfold wpo_molF wpo_mol
  congr 1
  funext y
  rw [smul_eq_mul, mul_comm]

theorem wpo_integrable_smulF {ψ : Phase → F} (hψ : Continuous ψ) {η : Phase → ℝ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (z : Phase) :
    Integrable (fun y : Phase => η y • ψ (z - y)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hη.smul (hψ.comp (continuous_const.sub continuous_id))
  · exact hηc.smul_right

/-- Derivative of `x ↦ η(y) • ψ(x - y)`. -/
theorem wpo_hasFDerivAt_integrandF {ψ : Phase → F} (hψ : ContDiff ℝ 1 ψ) (η : Phase → ℝ) (y z : Phase) :
    HasFDerivAt (fun x : Phase => η y • ψ (x - y)) (η y • fderiv ℝ ψ (z - y)) z := by
  have h0 := (hψ.differentiable one_ne_zero (z - y)).hasFDerivAt
  have h3 := h0.comp z ((hasFDerivAt_id z).sub_const y)
  rw [ContinuousLinearMap.comp_id] at h3
  exact h3.const_smul (η y)

/-- Derivative of the vector-valued mollification of a `C^1` function with bounded derivative. -/
theorem wpo_hasFDerivAt_molF {ψ : Phase → F} {η : Phase → ℝ} {M : ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hd : ∀ z, ‖fderiv ℝ ψ z‖ ≤ M) (hη : Continuous η) (hηc : HasCompactSupport η) (z : Phase) :
    HasFDerivAt (wpo_molF ψ η) (∫ y : Phase, η y • fderiv ℝ ψ (z - y)) z := by
  have hψc : Continuous ψ := hψ.continuous
  have hfc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hbd : Integrable (fun y : Phase => M * ‖η y‖) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hη.norm).const_mul M
    · exact hηc.norm.mul_left
  unfold wpo_molF
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun y : Phase => M * ‖η y‖)
    (F := fun x y => η y • ψ (x - y)) (F' := fun x y => η y • fderiv ℝ ψ (x - y)) univ_mem
  · exact Eventually.of_forall fun w => (wpo_integrable_smulF hψc hη hηc w).aestronglyMeasurable
  · exact wpo_integrable_smulF hψc hη hηc z
  · exact (hη.smul (hfc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun y x _ => ?_
    rw [norm_smul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hd _) (norm_nonneg _)
  · exact hbd
  · exact Eventually.of_forall fun y x _ => wpo_hasFDerivAt_integrandF hψ η y x

/-- Commutation with a continuous linear map. -/
theorem wpo_molF_clm (L : F →L[ℝ] G) {ψ : Phase → F} (hψ : Continuous ψ) {η : Phase → ℝ}
    (hη : Continuous η) (hηc : HasCompactSupport η) (z : Phase) :
    wpo_molF (fun w => L (ψ w)) η z = L (wpo_molF ψ η z) := by
  unfold wpo_molF
  have h : ∀ y : Phase, η y • L (ψ (z - y)) = L (η y • ψ (z - y)) := fun y => (map_smul L _ _).symm
  simp only [h]
  exact L.integral_comp_comm (wpo_integrable_smulF hψ hη hηc z)

/-- Sup bound of the vector-valued mollification (`η ≥ 0`, `∫ η = 1`). -/
theorem wpo_molF_norm_le {ψ : Phase → F} {B : ℝ} (hB : ∀ w, ‖ψ w‖ ≤ B) (hψ : Continuous ψ)
    {η : Phase → ℝ} (hη0 : ∀ y, 0 ≤ η y) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hint : ∫ y : Phase, η y = 1) (z : Phase) :
    ‖wpo_molF ψ η z‖ ≤ B := by
  unfold wpo_molF
  have hg : Integrable (fun y : Phase => η y * B) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hη.mul_const B
    · exact hηc.mul_right
  calc ‖∫ y : Phase, η y • ψ (z - y)‖
      ≤ ∫ y : Phase, η y * B := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono (wpo_integrable_smulF hψ hη hηc z).norm hg (fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hη0 y)]
        exact mul_le_mul_of_nonneg_left (hB _) (hη0 y)
    _ = B := by rw [integral_mul_const, hint, one_mul]

/-- (E2) Iterated derivatives of the mollification: if `‖∂^j ψ‖ ≤ M` for `j ≤ k`, then `‖∂^k (ψ ∗ η)‖ ≤ M`. -/
theorem wpo_iter_norm_le (η : Phase → ℝ) (hη0 : ∀ y, 0 ≤ η y) (hη : Continuous η)
    (hηc : HasCompactSupport η) (hint : ∫ y : Phase, η y = 1) (k : ℕ) :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (ψ : Phase → X) (M : ℝ),
      ContDiff ℝ k ψ → (∀ j ≤ k, ∀ w, ‖iteratedFDeriv ℝ j ψ w‖ ≤ M) →
      ∀ z, ‖iteratedFDeriv ℝ k (wpo_molF ψ η) z‖ ≤ M := by
  induction k with
  | zero =>
    intro X _ _ _ ψ M hψ hb z
    rw [norm_iteratedFDeriv_zero]
    refine wpo_molF_norm_le (B := M) (fun w => ?_) hψ.continuous hη0 hη hηc hint z
    have := hb 0 (le_refl 0) w
    rwa [norm_iteratedFDeriv_zero] at this
  | succ k ih =>
    intro X _ _ _ ψ M hψ hb z
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_cast; omega)
    have hd : ∀ w, ‖fderiv ℝ ψ w‖ ≤ M := by
      intro w
      have h1 : ‖fderiv ℝ ψ w‖ = ‖iteratedFDeriv ℝ 1 ψ w‖ := by
        have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := ψ) (x := w) (n := 0)
        rw [norm_iteratedFDeriv_zero] at this
        simpa using this
      rw [h1]
      exact hb 1 (by omega) w
    have hlin : fderiv ℝ (wpo_molF ψ η) = wpo_molF (fderiv ℝ ψ) η := by
      funext w
      exact (wpo_hasFDerivAt_molF hψ1 hd hη hηc w).fderiv
    have hψk : ContDiff ℝ k (fderiv ℝ ψ) := hψ.fderiv_right (m := k) (by norm_cast)
    have hbk : ∀ j ≤ k, ∀ w, ‖iteratedFDeriv ℝ j (fderiv ℝ ψ) w‖ ≤ M := by
      intro j hj w
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (j + 1) (by omega) w
    rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := wpo_molF ψ η), hlin]
    exact ih (Phase →L[ℝ] X) (fderiv ℝ ψ) M hψk hbk z

end ChaosF.Proofs
