module

public import ChaosF.MathlibImports

@[expose] public section

/-! Second-order Taylor remainder with constant `K₂ / 2` on the open ball, for a `C²` map `ℝ³ → (ℝ³ →L ℝ³)`. -/

open MeasureTheory Set Metric

namespace ChaosF.Proofs

theorem taylor_rem_ball {ρ K₂ : ℝ} (hρ : 0 < ρ)
    (T : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)))
    (hT : ContDiffOn ℝ 2 T (closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ))
    (hT2 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ,
      ‖iteratedFDerivWithin ℝ 2 T (closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ) x‖ ≤ K₂)
    (Y : EuclideanSpace ℝ (Fin 3)) (hY : ‖Y‖ < ρ) :
    ‖T Y - T 0 - fderiv ℝ T 0 Y‖ ≤ K₂ / 2 * ‖Y‖ ^ 2 := by
  -- explicit normed instances on the nested CLM spaces (instance search fails for the third level)
  letI : NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
    ContinuousLinearMap.toNormedSpace
  have hball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, ContDiffAt ℝ 2 T z := fun z hz =>
    hT.contDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hdiffT : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, DifferentiableAt ℝ (fderiv ℝ T) z := fun z hz =>
    ((hball z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hK : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, ‖fderiv ℝ (fderiv ℝ T) z‖ ≤ K₂ := by
    intro z hz
    have hev : closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ =ᶠ[nhds z] ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact ⟨fun _ => hy, fun _ => ball_subset_closedBall hy⟩
    have e1 : iteratedFDerivWithin ℝ 2 T (closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ) z
        = iteratedFDeriv ℝ 2 T z := by
      rw [iteratedFDerivWithin_congr_set hev 2, iteratedFDerivWithin_of_isOpen 2 isOpen_ball hz]
    have h2 := hT2 z (ball_subset_closedBall hz)
    rw [e1] at h2
    have h3 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := T) (x := z)
    have h4 := norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ T) (x := z)
    rw [← h4, h3]
    exact h2
  have hmvt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, ‖fderiv ℝ T z - fderiv ℝ T 0‖ ≤ K₂ * ‖z‖ := by
    intro z hz
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := mem_ball_self hρ
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ T) (s := ball (0 : EuclideanSpace ℝ (Fin 3)) ρ)
      (x := 0) (y := z) (C := K₂) hdiffT hK (convex_ball _ _) h0 hz
    simpa using this
  set B : ℝ → ℝ := fun s => K₂ / 2 * ‖Y‖ ^ 2 * s ^ 2 with hB_def
  set B' : ℝ → ℝ := fun s => K₂ * ‖Y‖ ^ 2 * s with hB'_def
  set c := fderiv ℝ T 0 Y with hc_def
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s • Y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
    intro s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    have : s * ‖Y‖ ≤ ‖Y‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith [hs.1]
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => T (t • Y) - T 0 - t • c)
      (fderiv ℝ T (s • Y) Y - c) s := by
    intro s hs
    have hd : HasFDerivAt T (fderiv ℝ T (s • Y)) (s • Y) :=
      ((hball _ (hmem s hs)).differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => t • Y) Y s := by
      simpa using (hasDerivAt_id s).smul_const Y
    have h1 : HasDerivAt (fun t : ℝ => T (t • Y)) (fderiv ℝ T (s • Y) Y) s := hd.comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun t : ℝ => t • c) c s := by
      simpa using (hasDerivAt_id s).smul_const c
    exact (h1.sub_const (T 0)).sub h2
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t : ℝ => T (t • Y) - T 0 - t • c) (f' := fun s => fderiv ℝ T (s • Y) Y - c)
    (a := 0) (b := 1) (B := B) (B' := B')
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun x hx => (hderiv x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [hB_def, zero_smul])
    (fun x => by
      have := ((hasDerivAt_pow 2 x).const_mul (K₂ / 2 * ‖Y‖ ^ 2))
      convert this using 1
      simp only [hB'_def]; ring)
    (fun x hx => by
      have hx0 : 0 ≤ x := hx.1
      have hxm : x • Y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := hmem x (Ico_subset_Icc_self hx)
      have hdiff : ‖fderiv ℝ T (x • Y) Y - c‖ ≤ K₂ * x * ‖Y‖ * ‖Y‖ := by
        have e : fderiv ℝ T (x • Y) Y - c = (fderiv ℝ T (x • Y) - fderiv ℝ T 0) Y := by
          simp [hc_def]
        rw [e]
        have h1 := ((fderiv ℝ T (x • Y) - fderiv ℝ T 0)).le_opNorm Y
        have h2 := hmvt (x • Y) hxm
        rw [norm_smul, Real.norm_of_nonneg hx0] at h2
        have h3 : ‖fderiv ℝ T (x • Y) - fderiv ℝ T 0‖ ≤ K₂ * (x * ‖Y‖) := by
          simpa [norm_smul, Real.norm_of_nonneg hx0] using h2
        calc ‖(fderiv ℝ T (x • Y) - fderiv ℝ T 0) Y‖
            ≤ ‖fderiv ℝ T (x • Y) - fderiv ℝ T 0‖ * ‖Y‖ := h1
          _ ≤ K₂ * (x * ‖Y‖) * ‖Y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = K₂ * x * ‖Y‖ * ‖Y‖ := by ring
      have hB'x : K₂ * x * ‖Y‖ * ‖Y‖ = B' x := by simp only [hB'_def]; ring
      rw [hB'x] at hdiff
      exact hdiff)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, le_rfl⟩)
  simp only [one_smul] at key
  have hB1 : B 1 = K₂ / 2 * ‖Y‖ ^ 2 := by simp [hB_def]
  rw [hB1] at key
  exact key

end ChaosF.Proofs
