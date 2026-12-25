module

public import ChaosF.Final.Proofs.WpoI

/-! # Job WPO, step J: the mollifier `eta` and the closeness of the velocity gradient of the mollified test

* `wpo_eta`: for `δ > 0` a smooth, non-negative, compactly supported kernel of unit mass vanishing outside `‖y‖ ≤ δ`
  (`ContDiffBump.normed` on the phase space).
* `wpo_grad_close`: `|∇_v φ^δ_t(z) - ∇_v φ_t(z)| ≤ C₁ K δ` with `C₁ = ‖wpoRestrL‖` absolute, for a `WeakTest` `φ`
  and a mollifier of support radius `δ`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A smooth, non-negative mollifier of unit mass supported in `‖y‖ ≤ δ` (the input of `wpo_pot`). -/
theorem wpo_eta {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : Phase → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ (∀ y, 0 ≤ η y) ∧
      (∫ y : Phase, η y = 1) ∧ (∀ y : Phase, δ < ‖y‖ → η y = 0) := by
  let b : ContDiffBump (0 : Phase) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hsupp : ∀ y : Phase, δ < ‖y‖ → b.normed volume y = 0 := by
    intro y hy
    have hd : b.rOut ≤ dist y 0 := by
      show δ ≤ dist y 0
      rw [dist_zero_right]
      exact hy.le
    rw [ContDiffBump.normed_def, b.zero_of_le_dist hd, zero_div]
  refine ⟨b.normed volume, b.contDiff_normed, ?_, ?_, b.integral_normed, hsupp⟩
  · exact HasCompactSupport.intro (isCompact_closedBall (0 : Phase) δ) (fun y hy => hsupp y (by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy))
  · intro y
    rw [ContDiffBump.normed_def]
    exact div_nonneg b.nonneg (integral_nonneg fun _ => b.nonneg)

/-- The first derivative of a `WeakTest` is Lipschitz with constant `K` (second derivative bound). -/
theorem wpo_fderiv_lip {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y z : Phase) :
    ‖fderiv ℝ (φ t) (z - y) - fderiv ℝ (φ t) z‖ ≤ K * ‖y‖ := by
  have hφ4 : ContDiff ℝ 4 (φ t) := hT.smooth_phase t ht
  have hd : Differentiable ℝ (fderiv ℝ (φ t)) :=
    (hφ4.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hb : ∀ w, ‖fderiv ℝ (fderiv ℝ (φ t)) w‖ ≤ K := by
    intro w
    have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := φ t) (x := w) (n := 1)
    rw [norm_iteratedFDeriv_one] at h1
    exact h1.trans_le (hT.bounded t ht w 2 (by norm_num))
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (φ t)) (C := K) (s := univ)
    (x := z) (y := z - y) (fun x _ => hd.differentiableAt) (fun x _ => hb x) convex_univ (mem_univ _) (mem_univ _)
  rw [sub_sub_cancel_left, norm_neg] at h
  exact h

/-- The velocity gradient of the mollified test is `C₁ K δ`-close to that of the test (`C₁ = ‖wpoRestrL‖`). -/
theorem wpo_grad_close {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hη0 : ∀ y, 0 ≤ η y)
    (hint : ∫ y : Phase, η y = 1) {δ : ℝ} (hsupp : ∀ y : Phase, δ < ‖y‖ → η y = 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖velocityGrad (fun s => wpo_mol (φ s) η) t z - velocityGrad φ t z‖ ≤ ‖wpoRestrL‖ * (K * δ) := by
  have hψ4 : ContDiff ℝ 4 (φ t) := hT.smooth_phase t ht
  have hψ1 : ContDiff ℝ 1 (φ t) := hψ4.of_le (by norm_num)
  have hKpos : 0 ≤ K := hT.K_pos.le
  have hbd1 : ∀ w, ‖fderiv ℝ (φ t) w‖ ≤ K := fun w => by
    have h := hT.bounded t ht w 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hdiff : Differentiable ℝ (wpo_mol (φ t) η) :=
    (wpo_mol_contDiff hη hηc hψ4.continuous).differentiable (by simp)
  have hmol := wpo_hasFDerivAt_mol hψ1 hbd1 hη.continuous hηc z
  have hA : Continuous (fun y : Phase => fderiv ℝ (φ t) (z - y)) :=
    (hψ4.continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)
  have hηint : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
  have hI1 : Integrable (fun y : Phase => η y • fderiv ℝ (φ t) (z - y)) :=
    (hη.continuous.smul hA).integrable_of_hasCompactSupport hηc.smul_right
  have hI2 : Integrable (fun y : Phase => η y • fderiv ℝ (φ t) z) := hηint.smul_const _
  have h0 : fderiv ℝ (φ t) z = ∫ y : Phase, η y • fderiv ℝ (φ t) z := by
    rw [integral_smul_const, hint, one_smul]
  have hkey : fderiv ℝ (wpo_mol (φ t) η) z - fderiv ℝ (φ t) z =
      ∫ y : Phase, η y • (fderiv ℝ (φ t) (z - y) - fderiv ℝ (φ t) z) := by
    rw [hmol.fderiv]
    conv_lhs => rw [h0]
    rw [← integral_sub hI1 hI2]
    congr 1
    funext y
    simp only [smul_sub]
  have hbound : ‖fderiv ℝ (wpo_mol (φ t) η) z - fderiv ℝ (φ t) z‖ ≤ K * δ := by
    rw [hkey]
    calc ‖∫ y : Phase, η y • (fderiv ℝ (φ t) (z - y) - fderiv ℝ (φ t) z)‖
        ≤ ∫ y : Phase, η y * (K * δ) := by
          apply norm_integral_le_of_norm_le (hηint.mul_const (K * δ))
          refine Eventually.of_forall fun y => ?_
          rw [norm_smul, Real.norm_of_nonneg (hη0 y)]
          by_cases hy : η y = 0
          · simp [hy]
          · have hyδ : ‖y‖ ≤ δ := by
              by_contra h
              exact hy (hsupp y (not_le.mp h))
            exact mul_le_mul_of_nonneg_left ((wpo_fderiv_lip hT ht y z).trans
              (mul_le_mul_of_nonneg_left hyδ hKpos)) (hη0 y)
      _ = K * δ := by rw [integral_mul_const, hint, one_mul]
  have e1 : velocityGrad (fun s => wpo_mol (φ s) η) t z =
      (InnerProductSpace.toDual ℝ Pos).symm (wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z)) :=
    wpo_velGrad_eq _ hdiff z
  have e2 : velocityGrad φ t z = (InnerProductSpace.toDual ℝ Pos).symm (wpoRestrL (fderiv ℝ (φ t) z)) :=
    wpo_velGrad_eq _ (hψ4.differentiable (by norm_num)) z
  rw [e1, e2, ← map_sub, LinearIsometryEquiv.norm_map, ← map_sub]
  exact (wpoRestrL.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg _))

end ChaosF.Proofs
