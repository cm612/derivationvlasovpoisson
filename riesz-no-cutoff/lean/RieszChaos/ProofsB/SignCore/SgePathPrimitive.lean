module

public import RieszChaos.ProofsB.SignCore.SgePathIntegral

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Interval

namespace RieszChaos.ProofsB

/-- Uniform finite-order regularity on a compact time interval. The constants
here justify differentiating the integrals and may depend on the particle number. -/
structure SgePathTimeJets {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : E → ℝ → G) (m : ℕ) (u : ℝ) (B : ℕ → ℝ) : Prop where
  smooth : ∀ r ∈ Icc 0 u, ContDiff ℝ (m : ℕ∞) (fun y => F y r)
  time : ∀ j ≤ m, ∀ y : E, ContinuousOn
    (fun r => iteratedFDeriv ℝ j (fun y' => F y' r) y) (Icc 0 u)
  bound : ∀ j ≤ m, ∀ r ∈ Icc 0 u, ∀ y : E, ‖iteratedFDeriv ℝ j (fun y' => F y' r) y‖ ≤ B j

theorem sge_path_timeJets_primitive
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → ℝ → G} {m : ℕ} {u : ℝ} {B : ℕ → ℝ}
    (hu : 0 ≤ u) (hB : ∀ j ≤ m, 0 ≤ B j) (hF : SgePathTimeJets F m u B) :
    SgePathTimeJets (fun y r => ∫ t in (0 : ℝ)..r, F y t) m u (fun j => B j * u) := by
  have hsub {r : ℝ} (hr : r ∈ Icc (0 : ℝ) u) : Icc (0 : ℝ) r ⊆ Icc 0 u :=
    Icc_subset_Icc_right hr.2
  have hconst (j : ℕ) (r : ℝ) : IntegrableOn (fun _ : ℝ => B j) (Ioc 0 r) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hformula (j : ℕ) (hj : j ≤ m) (y : E) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) u) :
      iteratedFDeriv ℝ j (fun y' => ∫ t in (0 : ℝ)..r, F y' t) y =
        ∫ t in (0 : ℝ)..r, iteratedFDeriv ℝ j (fun y' => F y' t) y := by
    rw [intervalIntegral.integral_of_le hr.1]
    exact iteratedFDeriv_intervalIntegral_eq_integral hr.1
      (fun t ht => (hF.smooth t (hsub hr ht)).of_le (by exact_mod_cast hj))
      (fun k hk z => (hF.time k (hk.trans hj) z).mono (hsub hr))
      (fun k hk t ht z => hF.bound k (hk.trans hj) t (hsub hr ht) z)
      (fun k _ => hconst k r)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    exact contDiff_intervalIntegral hr.1 (fun t ht => hF.smooth t (hsub hr ht))
      (fun k hk y => (hF.time k hk y).mono (hsub hr))
      (fun k hk t ht y => hF.bound k hk t (hsub hr ht) y)
      (fun k _ => hconst k r)
  · intro j hj y
    have hc : ContinuousOn (fun t => iteratedFDeriv ℝ j (fun y' => F y' t) y) (uIcc 0 u) := by
      rw [uIcc_of_le hu]
      exact hF.time j hj y
    have hprim := intervalIntegral.continuousOn_primitive_interval' (hc.intervalIntegrable (μ := volume))
      (left_mem_uIcc (a := (0 : ℝ)) (b := u))
    rw [uIcc_of_le hu] at hprim
    exact hprim.congr (fun r hr => hformula j hj y r hr)
  · intro j hj r hr y
    rw [hformula j hj y r hr]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B j) ?_).trans
    · rw [abs_of_nonneg (sub_nonneg.mpr hr.1), sub_zero]
      exact mul_le_mul_of_nonneg_left hr.2 (hB j hj)
    · intro t ht
      rw [uIoc_of_le hr.1] at ht
      exact hF.bound j hj t (hsub hr ⟨ht.1.le, ht.2⟩) y

#print axioms sge_path_timeJets_primitive

end RieszChaos.ProofsB
