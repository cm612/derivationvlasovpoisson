module

public import ChaosF.Section9.Proofs.LngBProjection

/-! # Part F, Section 9: the occupation weight along a fast crossing (L10115–10153) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open MeasureTheory Set

theorem lngB_occ_proj {N : ℕ} (D : Block N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hD : S9.Physical D T pad f) (i j : Fin N) {t₁ t₂ ε : ℝ} (hε : 0 < ε)
    (h1 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ D.tf) (W : Pos) (hW0 : 0 < ‖W‖)
    (hW : ∀ u ∈ Icc t₁ t₂, ‖((D.γ u i).2 - (D.γ u j).2) - W‖ ≤ ‖W‖ / 2) :
    ∫ u in t₁..t₂, ((1 + D.r u i j / ε) ^ 2)⁻¹ ≤ 2 * Real.pi * ε / ‖W‖ := by
  let e : Pos := ‖W‖⁻¹ • W
  have hen : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW0.le), inv_mul_cancel₀ hW0.ne']
  have hei : inner ℝ W e = ‖W‖ := by
    unfold e
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  let X := fun u => (D.γ u i).1 - (D.γ u j).1
  let V := fun u => (D.γ u i).2 - (D.γ u j).2
  let s := fun u => inner ℝ (X u) e
  let s' := fun u => inner ℝ (V u) e
  have hsub : Icc t₁ t₂ ⊆ Icc 0 D.tf := Icc_subset_Icc h1 h2
  have hXd : ∀ u ∈ Icc t₁ t₂, HasDerivWithinAt X (V u) (Icc t₁ t₂) u := by
    intro u hu
    exact (((hD.system.position i (Finset.mem_univ _) u (hsub hu)).mono hsub).sub
      ((hD.system.position j (Finset.mem_univ _) u (hsub hu)).mono hsub))
  have hd : ∀ u ∈ Icc t₁ t₂, HasDerivWithinAt s (s' u) (Icc t₁ t₂) u := by
    intro u hu
    simpa only [s, s', inner_zero_right, zero_add] using
      (hXd u hu).inner ℝ (hasDerivWithinAt_const u (Icc t₁ t₂) e)
  have hXc : ContinuousOn X (Icc t₁ t₂) := fun u hu => (hXd u hu).continuousWithinAt
  have hVc : ContinuousOn V (Icc t₁ t₂) := by
    intro u hu
    exact ((hD.system.velocity i (Finset.mem_univ _) u (hsub hu)).continuousWithinAt.sub
      (hD.system.velocity j (Finset.mem_univ _) u (hsub hu)).continuousWithinAt).mono hsub
  have hsc : ContinuousOn s (Icc t₁ t₂) := hXc.inner continuousOn_const
  have hsc' : ContinuousOn s' (Icc t₁ t₂) := hVc.inner continuousOn_const
  have hproj (u : ℝ) (hu : u ∈ Icc t₁ t₂) : ‖W‖ / 2 ≤ s' u := by
    have hb := abs_real_inner_le_norm (V u - W) e
    rw [hen, mul_one, inner_sub_left, hei] at hb
    have hb' := (abs_le.mp (hb.trans (hW u hu))).1
    change - (‖W‖ / 2) ≤ s' u - ‖W‖ at hb'
    linarith
  let G := fun u => s' u / (ε ^ 2 + (s u) ^ 2)
  let A := 2 * ε ^ 2 / ‖W‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hGc : ContinuousOn G (Icc t₁ t₂) :=
    hsc'.div (continuousOn_const.add (hsc.pow 2)) (fun u _ => by positivity)
  have hweight : ContinuousOn (fun u => ((1 + D.r u i j / ε) ^ 2)⁻¹) (Icc t₁ t₂) := by
    change ContinuousOn (fun u => ((1 + ‖X u‖ / ε) ^ 2)⁻¹) (Icc t₁ t₂)
    refine ((continuousOn_const.add (hXc.norm.div_const ε)).pow 2).inv₀ (fun u _ => ?_)
    exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (norm_nonneg (X u)) hε.le)))
  have hpoint (u : ℝ) (hu : u ∈ Icc t₁ t₂) : ((1 + D.r u i j / ε) ^ 2)⁻¹ ≤ A * G u := by
    have hbound := abs_real_inner_le_norm (X u) e
    rw [hen, mul_one] at hbound
    have hs2 : (s u) ^ 2 ≤ ‖X u‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
      simpa only [sq_abs, s] using hsq
    have hden : 0 < ε ^ 2 + (s u) ^ 2 := by positivity
    have hprod : ε ^ 2 ≤ A * s' u := by
      dsimp only [A]
      rw [div_mul_eq_mul_div, le_div_iff₀ hW0]
      nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr (hproj u hu))]
    change ((1 + ‖X u‖ / ε) ^ 2)⁻¹ ≤ _
    calc
      _ = ε ^ 2 / (ε + ‖X u‖) ^ 2 := by
        rw [show 1 + ‖X u‖ / ε = (ε + ‖X u‖) / ε by field_simp, div_pow, inv_div]
      _ ≤ ε ^ 2 / (ε ^ 2 + (s u) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden
          (by nlinarith [mul_nonneg hε.le (norm_nonneg (X u))])
      _ ≤ A * G u := by
        dsimp only [G]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hprod hden.le
  have harctan : (Real.arctan (s t₂ / ε) - Real.arctan (s t₁ / ε)) / ε ≤ Real.pi / ε := by
    refine div_le_div_of_nonneg_right ?_ hε.le
    linarith [Real.arctan_lt_pi_div_two (s t₂ / ε), Real.neg_pi_div_two_lt_arctan (s t₁ / ε)]
  calc
    _ ≤ ∫ u in t₁..t₂, A * G u := intervalIntegral.integral_mono_on h12
      (hweight.intervalIntegrable_of_Icc h12) ((continuousOn_const.mul hGc).intervalIntegrable_of_Icc h12) hpoint
    _ = A * ((Real.arctan (s t₂ / ε) - Real.arctan (s t₁ / ε)) / ε) := by
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (A * ·) (lngB_arctan_FTC hε s s' h12 hd hsc')
    _ ≤ A * (Real.pi / ε) := mul_le_mul_of_nonneg_left harctan hA
    _ = _ := by dsimp [A]; field_simp [hε.ne', hW0.ne'] <;> ring

#print axioms lngB_occ_proj

end ChaosF.Proofs
