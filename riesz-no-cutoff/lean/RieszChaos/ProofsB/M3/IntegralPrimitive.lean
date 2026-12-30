module

public import RieszChaos.ProofsB.M3.IntegralJets

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {n : ℕ} {h : ℝ} {F : ℝ → E → G}
  (hF : ∀ u ∈ Icc 0 h, ContDiff ℝ n (F u))
  (hFm : ∀ q : E, ∀ k ≤ n, AEStronglyMeasurable (fun u => iteratedFDeriv ℝ k (F u) q)
    (volume.restrict (Ioc 0 h)))
  {B : ℕ → ℝ → E → ℝ} {A : ℕ → ℝ}
  (hB : ∀ u ∈ Icc 0 h, ∀ q : E, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (F u) q‖ ≤ B k u q)
  (hBA : ∀ u ∈ Icc 0 h, ∀ q : E, ∀ k ≤ n, B k u q ≤ A k)
  (hBi : ∀ q : E, ∀ k ≤ n, IntervalIntegrable (fun u => B k u q) volume 0 h)

include hF hFm hB hBA hBi

/-- Jet bounds for the triangular time average used by the shell primitive. -/
theorem mthree_triangular_integral_jets (hh : 0 < h) :
    ContDiff ℝ n (fun q => ∫ u in 0..h, (1 - u / h) • F u q) ∧
      ∀ q : E, ∀ k ≤ n,
        ‖iteratedFDeriv ℝ k (fun q => ∫ u in 0..h, (1 - u / h) • F u q) q‖ ≤
          ∫ u in 0..h, B k u q := by
  refine mthree_interval_integral_jet_bound hh.le (w := fun u => 1 - u / h)
    (by fun_prop) ?_ hF hFm hB hBA hBi
  intro u hu
  have h₀ := div_nonneg hu.1 hh.le
  have h₁ := (div_le_one hh).mpr hu.2
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The drift envelope is the plain average of the jet envelope plus the
envelope of the initial value. -/
theorem mthree_drift_integral_jets (hh : 0 ≤ h) :
    ContDiff ℝ n (fun q => h⁻¹ • (∫ u in 0..h, F u q) - F 0 q) ∧
      ∀ q : E, ∀ k ≤ n,
        ‖iteratedFDeriv ℝ k (fun q => h⁻¹ • (∫ u in 0..h, F u q) - F 0 q) q‖ ≤
          h⁻¹ * (∫ u in 0..h, B k u q) + B k 0 q := by
  let p := fun q => ∫ u in 0..h, F u q
  have hp : ContDiff ℝ n p ∧ ∀ q : E, ∀ k ≤ n, ‖iteratedFDeriv ℝ k p q‖ ≤
      ∫ u in 0..h, B k u q := by
    simpa only [one_smul] using
      mthree_interval_integral_jet_bound hh (w := fun _ => 1) continuous_const
        (fun _ _ => by simp) hF hFm hB hBA hBi
  have hu : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
  have hc₀ := hF 0 hu
  have hc : ContDiff ℝ n (fun q => h⁻¹ • p q) :=
    (h⁻¹ • ContinuousLinearMap.id ℝ G).contDiff.comp hp.1
  refine ⟨hc.sub hc₀, fun q k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k ((fun q => h⁻¹ • p q) - F 0) q‖ ≤ _
  rw [iteratedFDeriv_sub_apply (i := k) (hc.of_le (by exact_mod_cast hk)).contDiffAt
    (hc₀.of_le (by exact_mod_cast hk)).contDiffAt,
    iteratedFDeriv_const_smul_apply' (i := k) (hp.1.of_le (by exact_mod_cast hk)).contDiffAt]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hB 0 hu q k hk))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hh)]
  exact mul_le_mul_of_nonneg_left (hp.2 q k hk) (inv_nonneg.mpr hh)

end RieszChaos.ProofsB
