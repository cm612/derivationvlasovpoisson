module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A bounded time weight commutes with differentiation in the phase
parameters. The uniform jet bound supplies domination on the time interval. -/
theorem mthree_interval_integral_jets {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hw₁ : ∀ u ∈ Icc 0 h, |w u| ≤ 1)
    {F : ℝ → E → G}
    (hF : ∀ u ∈ Icc 0 h, ContDiff ℝ n (F u))
    (hFm : ∀ q : E, ∀ k ≤ n, AEStronglyMeasurable (fun u => iteratedFDeriv ℝ k (F u) q)
      (volume.restrict (Ioc 0 h)))
    {A : ℕ → ℝ}
    (hA : ∀ u ∈ Icc 0 h, ∀ q : E, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (F u) q‖ ≤ A k) :
    ContDiff ℝ n (fun q => ∫ u in 0..h, w u • F u q) ∧
      ∀ q : E, ∀ k ≤ n, iteratedFDeriv ℝ k (fun q => ∫ u in 0..h, w u • F u q) q =
        ∫ u in 0..h, w u • iteratedFDeriv ℝ k (F u) q := by
  have ht : HasFTaylorSeriesUpToOn n
      (fun q => ∫ u in Ioc 0 h, w u • F u q)
      (fun q k => ∫ u in Ioc 0 h, w u • iteratedFDeriv ℝ k (F u) q) univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ
      (bound := fun k _ => A k) ?_ ?_ ?_ ?_
    · intro q _ k hk
      exact hw.aestronglyMeasurable.smul (hFm q k (by exact_mod_cast hk))
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      intro q _ k hk
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ u (Ioc_subset_Icc_self hu))).trans
        (hA u (Ioc_subset_Icc_self hu) q k (by exact_mod_cast hk))
    · intro k _
      exact integrableOn_const (measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      have hs := hF u (Ioc_subset_Icc_self hu)
      have hslice : ContDiff ℝ n (fun q => w u • F u q) :=
        (w u • ContinuousLinearMap.id ℝ G).contDiff.comp hs
      refine hslice.ftaylorSeries.hasFTaylorSeriesUpToOn univ |>.congr_series ?_
      intro k hk q _
      change iteratedFDeriv ℝ k (fun x => w u • F u x) q = w u • iteratedFDeriv ℝ k (F u) q
      exact iteratedFDeriv_const_smul_apply' (hs.of_le hk).contDiffAt
  simp only [intervalIntegral.integral_of_le hh]
  refine ⟨contDiffOn_univ.mp ht.contDiffOn, fun q k hk => ?_⟩
  have hcoef := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk)
    uniqueDiffOn_univ (mem_univ q)
  simpa only [iteratedFDerivWithin_univ] using hcoef.symm

/-- The time integral of a pointwise jet envelope controls the corresponding
jet of the primitive. The envelope may depend on the phase parameters. -/
theorem mthree_interval_integral_jet_bound {n : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {w : ℝ → ℝ} (hw : Continuous w)
    (hw₁ : ∀ u ∈ Icc 0 h, |w u| ≤ 1)
    {F : ℝ → E → G}
    (hF : ∀ u ∈ Icc 0 h, ContDiff ℝ n (F u))
    (hFm : ∀ q : E, ∀ k ≤ n, AEStronglyMeasurable (fun u => iteratedFDeriv ℝ k (F u) q)
      (volume.restrict (Ioc 0 h)))
    {B : ℕ → ℝ → E → ℝ} {A : ℕ → ℝ}
    (hB : ∀ u ∈ Icc 0 h, ∀ q : E, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (F u) q‖ ≤ B k u q)
    (hBA : ∀ u ∈ Icc 0 h, ∀ q : E, ∀ k ≤ n, B k u q ≤ A k)
    (hBi : ∀ q : E, ∀ k ≤ n, IntervalIntegrable (fun u => B k u q) volume 0 h) :
    ContDiff ℝ n (fun q => ∫ u in 0..h, w u • F u q) ∧
      ∀ q : E, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q => ∫ u in 0..h, w u • F u q) q‖ ≤
        ∫ u in 0..h, B k u q := by
  obtain ⟨hc, hj⟩ := mthree_interval_integral_jets hh hw hw₁ hF hFm
    (fun u hu q k hk => (hB u hu q k hk).trans (hBA u hu q k hk))
  refine ⟨hc, fun q k hk => ?_⟩
  rw [hj q k hk]
  refine intervalIntegral.norm_integral_le_of_norm_le hh (ae_of_all _ fun u hu => ?_) (hBi q k hk)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ u (Ioc_subset_Icc_self hu))).trans
    (hB u (Ioc_subset_Icc_self hu) q k hk)

end RieszChaos.ProofsB
