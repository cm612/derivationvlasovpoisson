module

public import RieszChaos.ProofsB.Cut.CutRepeatCone
public import RieszChaos.ProofsB.S2.S2ODE

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

/-- A close predicted pair that is active at one offset has a single direction
of progress over the prediction window. Position and velocity errors enter
at their respective scales. -/
theorem cut_repeat_direction_of_close {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X V A Y W : ℝ → E} {h L r w ε δ t₀ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L) (hLh : L * h ≤ 1 / 12)
    (hw : 0 < w) (hδ : δ ≤ w / 8) (hscale : 2 * r + ε ≤ 3 * w / 4)
    (hX : ∀ u ∈ Icc 0 h, HasDerivWithinAt X (V u) (Icc 0 h) u)
    (hV : ∀ u ∈ Icc 0 h, HasDerivWithinAt V (A u) (Icc 0 h) u)
    (hA : ∀ u ∈ Icc 0 h, ‖A u‖ ≤ L * ‖X u‖)
    (hY : ContinuousOn Y (Icc 0 h))
    (hY' : ∀ u ∈ Ioo 0 h, HasDerivAt Y (W u) u)
    (ht₀ : t₀ ∈ Icc 0 h) (hvisit : ‖Y t₀‖ ≤ 2 * r) (hactive : w ≤ ‖W t₀‖)
    (hpos : ‖X t₀ - Y t₀‖ ≤ ε) (hvel : ∀ u ∈ Icc 0 h, ‖W u - V u‖ ≤ δ) :
    let U := ‖V t₀‖ / 2
    w / 4 ≤ U ∧ ∃ e : E, ‖e‖ ≤ 1 ∧
      (∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
        U * (v - u) ≤ ⟪Y v, e⟫_ℝ - ⟪Y u, e⟫_ℝ) ∧
      (∀ u ∈ Icc 0 h, ‖W u‖ ≤ 3 * U) := by
  intro U
  have hV₀ : 7 * w / 8 ≤ ‖V t₀‖ := by
    linarith [norm_sub_norm_le (W t₀) (V t₀), hvel t₀ ht₀]
  have hU : 0 < U := by dsimp [U]; linarith
  have hLh2 : L * h ^ 2 ≤ 1 / 8 := calc
    _ = (L * h) * h := by ring
    _ ≤ L * h := mul_le_of_le_one_right (mul_nonneg hL hh.le) hh1
    _ ≤ _ := by linarith
  have hX₀ : ‖X t₀‖ ≤ ‖V t₀‖ := by
    linarith [norm_sub_norm_le (X t₀) (Y t₀)]
  have hXcap := (s2_case1_speed_bounds hh hh1 hL (by linarith) hLh2 hX hV hA ht₀ hX₀).2.2
  have hnear (u : ℝ) (hu : u ∈ Icc 0 h) : ‖W u - V t₀‖ ≤ U := by
    have hAb (v : ℝ) (hv : v ∈ Icc 0 h) : ‖A v‖ ≤ L * (3 * ‖V t₀‖) :=
      (hA v hv).trans (mul_le_mul_of_nonneg_left (hXcap v hv) hL)
    have htime : ‖u - t₀‖ ≤ h := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hu.1, hu.2, ht₀.1, ht₀.2]
    have hVdiff : ‖V u - V t₀‖ ≤ ‖V t₀‖ / 4 := calc
      _ ≤ L * (3 * ‖V t₀‖) * ‖u - t₀‖ :=
        (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le hV hAb ht₀ hu
      _ ≤ L * (3 * ‖V t₀‖) * h :=
        mul_le_mul_of_nonneg_left htime (by positivity)
      _ = (3 * (L * h)) * ‖V t₀‖ := by ring
      _ ≤ _ := by
        simpa only [div_eq_mul_inv, mul_comm ‖V t₀‖] using
          mul_le_mul_of_nonneg_right (show 3 * (L * h) ≤ (4 : ℝ)⁻¹ by linarith)
            (norm_nonneg (V t₀))
    calc
      _ = ‖(W u - V u) + (V u - V t₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖W u - V u‖ + ‖V u - V t₀‖ := norm_add_le _ _
      _ ≤ U := by dsimp [U]; linarith [hvel u hu]
  let e : E := ‖V t₀‖⁻¹ • V t₀
  have hVpos : 0 < ‖V t₀‖ := by dsimp [U] at hU; linarith
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hVpos.le), inv_mul_cancel₀ hVpos.ne']
  have hinner : ⟪V t₀, e⟫_ℝ = ‖V t₀‖ := by
    dsimp [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨by dsimp [U]; linarith, e, he.le, ?_, ?_⟩
  · have hD (u : ℝ) (hu : u ∈ Ioo 0 h) :
        HasDerivAt (fun t => ⟪Y t, e⟫_ℝ) ⟪W u, e⟫_ℝ u := by
      simpa using (HasDerivAt.inner ℝ (hY' u hu) (hasDerivAt_const u e))
    refine (convex_Icc 0 h).mul_sub_le_image_sub_of_le_deriv
      (hY.inner continuousOn_const) ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hD u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hb : |⟪W u - V t₀, e⟫_ℝ| ≤ U := calc
        _ ≤ ‖W u - V t₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
        _ ≤ _ := by rw [he, mul_one]; exact hnear u (Ioo_subset_Icc_self hu)
      rw [inner_sub_left, hinner] at hb
      rw [(hD u hu).deriv]
      dsimp [U] at *
      linarith [(abs_le.mp hb).1]
  · intro u hu
    dsimp [U] at *
    linarith [hnear u hu, norm_sub_norm_le (W u) (V t₀)]

end RieszChaos.ProofsB
