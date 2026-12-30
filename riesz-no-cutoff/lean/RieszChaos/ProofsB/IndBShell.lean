module

public import RieszChaos.ProofsB.MicTrunc
public import RieszChaos.ProofsB.MshSSC

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-!
# Step 2 of the induction (`IndBShell`): the truncation function `Λ`

The truncation `Λ` of `mic_trunc_observable` is constructed explicitly: `Λ' = φ` for the
clamped tent `φ(u) = max 0 (min 1 (2 - |u|))`, so that
* `Λ` is `C¹` (its derivative `φ` is continuous);
* `deriv Λ = 1` on `|x| ≤ 1`, and `0 ≤ deriv Λ ≤ 1` everywhere;
* `|Λ| ≤ 2` everywhere (`Λ` is constant on `|x| ≥ 2`, and `|Λ x| ≤ |x|`).
-/

/-- The clamped tent `φ(u) = max 0 (min 1 (2 - |u|))`: one on `[-1,1]`, zero off `(-2,2)`. -/
noncomputable def indb_phi (u : ℝ) : ℝ := max 0 (min 1 (2 - |u|))

/-- The truncation function `Λ(x) = ∫_0^x φ`. -/
noncomputable def indb_Lam (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, indb_phi u

lemma indb_phi_continuous : Continuous indb_phi := by
  unfold indb_phi
  fun_prop

lemma indb_phi_bounds (u : ℝ) : 0 ≤ indb_phi u ∧ indb_phi u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma indb_phi_eq_one {u : ℝ} (hu : |u| ≤ 1) : indb_phi u = 1 := by
  unfold indb_phi
  have h1 : (1 : ℝ) ≤ 2 - |u| := by linarith
  rw [min_eq_left h1]
  norm_num

lemma indb_phi_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : indb_phi u = 0 := by
  unfold indb_phi
  have h1 : 2 - |u| ≤ 0 := by linarith
  rw [max_eq_left (le_trans (min_le_right _ _) h1)]

lemma indb_Lam_hasDerivAt (x : ℝ) : HasDerivAt indb_Lam (indb_phi x) x :=
  (indb_phi_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma indb_Lam_contDiff : ContDiff ℝ 1 indb_Lam := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (indb_Lam_hasDerivAt x).differentiableAt, ?_⟩
  have hd : deriv indb_Lam = indb_phi := funext fun x => (indb_Lam_hasDerivAt x).deriv
  rw [hd]
  exact indb_phi_continuous

lemma indb_Lam_abs_le_of_le {x : ℝ} (hx : |x| ≤ 2) : |indb_Lam x| ≤ 2 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
    (f := indb_phi) (fun u _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (indb_phi_bounds u).1]
      exact (indb_phi_bounds u).2)
  unfold indb_Lam
  rw [Real.norm_eq_abs] at h
  have h2 : |x - 0| ≤ 2 := by simpa using hx
  calc |∫ u in (0 : ℝ)..x, indb_phi u| ≤ 1 * |x - 0| := h
    _ ≤ 2 := by linarith

/-- The truncation `Λ` is bounded by `2`: it is constant on `|x| ≥ 2`. -/
lemma indb_Lam_abs_le (x : ℝ) : |indb_Lam x| ≤ 2 := by
  by_cases hx : |x| ≤ 2
  · exact indb_Lam_abs_le_of_le hx
  · push_neg at hx
    rcases lt_abs.mp hx with h | h
    · -- `2 < x`: `Λ x = Λ 2`
      have hint : ∫ u in (2 : ℝ)..x, indb_phi u = 0 := by
        have hc : ∫ u in (2 : ℝ)..x, indb_phi u = ∫ u in (2 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le h.le] at hu
          exact indb_phi_eq_zero (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1])
        rw [hc]
        simp
      have hsplit : indb_Lam x = indb_Lam 2 := by
        unfold indb_Lam
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 2) (c := x)
          (indb_phi_continuous.intervalIntegrable _ _) (indb_phi_continuous.intervalIntegrable _ _),
          hint, add_zero]
      rw [hsplit]
      exact indb_Lam_abs_le_of_le (by norm_num)
    · -- `x < -2`: `Λ x = Λ (-2)`
      have hint : ∫ u in (-2 : ℝ)..x, indb_phi u = 0 := by
        have hc : ∫ u in (-2 : ℝ)..x, indb_phi u = ∫ u in (-2 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_ge (by linarith : x ≤ -2)] at hu
          exact indb_phi_eq_zero (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])
        rw [hc]
        simp
      have hsplit : indb_Lam x = indb_Lam (-2) := by
        unfold indb_Lam
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := -2) (c := x)
          (indb_phi_continuous.intervalIntegrable _ _) (indb_phi_continuous.intervalIntegrable _ _),
          hint, add_zero]
      rw [hsplit]
      exact indb_Lam_abs_le_of_le (by norm_num)

/-- **Step 2, truncation function.** There is a `C¹` function `Λ` with `Λ = id` near `0`
(`deriv Λ = 1` on `[-1,1]`), `|Λ| ≤ 2` and `0 ≤ Λ' ≤ 1`, as required by `mic_trunc_observable`
and `msh_trunc_ssc`. -/
theorem indb_exists_truncation :
    ∃ Λ : ℝ → ℝ, ContDiff ℝ 1 Λ ∧ (∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1) ∧
      (∀ x : ℝ, |Λ x| ≤ 2) ∧ (∀ x : ℝ, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1) := by
  refine ⟨indb_Lam, indb_Lam_contDiff, fun x hx => ?_, indb_Lam_abs_le, fun x => ?_⟩
  · rw [(indb_Lam_hasDerivAt x).deriv]
    exact indb_phi_eq_one hx
  · rw [(indb_Lam_hasDerivAt x).deriv]
    exact indb_phi_bounds x

end RieszChaos.ProofsB
