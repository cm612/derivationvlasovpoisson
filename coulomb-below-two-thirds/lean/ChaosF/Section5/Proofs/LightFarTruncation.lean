module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

/-- Restricting a bounded measurable kernel to slow sources
preserves all three absolute moment bounds, including the bound
on the vector conditional mean. -/
theorem light_slow_truncation {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set Ω) (hS : MeasurableSet S) (A : Ω→V) (hA : Measurable A)
    (b m v : ℝ) (hb : 0≤b) (hcap : ∀ z,‖A z‖≤b)
    (hmean : (∫ z,‖A z‖ ∂μ)≤m) (hvar : (∫ z,‖A z‖^2 ∂μ)≤v) :
    let A' := S.indicator A
    Measurable A' ∧ (∀ z,‖A' z‖≤b) ∧
      ‖∫ z,A' z ∂μ‖≤m ∧ (∫ z,‖A' z‖^2 ∂μ)≤v := by
  intro A'
  have hAm : Measurable A' := hA.indicator hS
  have hnorm (z : Ω) : ‖A' z‖ ≤ ‖A z‖ := by
    by_cases hz : z∈S <;> simp [A',hz]
  have hint1 : Integrable (fun z=>‖A z‖) μ :=
    (integrable_const b).mono' hA.norm.aestronglyMeasurable
      (ae_of_all _ fun z=>by simpa using hcap z)
  have hint2 : Integrable (fun z=>‖A z‖^2) μ :=
    (integrable_const (b^2)).mono' (hA.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z=>by simpa using pow_le_pow_left₀ (norm_nonneg _) (hcap z) 2)
  refine ⟨hAm,fun z=>(hnorm z).trans (hcap z),?_,?_⟩
  · exact (norm_integral_le_integral_norm A').trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) hint1
        (ae_of_all _ hnorm)).trans hmean)
  · exact (integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) hint2
      (ae_of_all _ fun z=>pow_le_pow_left₀ (norm_nonneg _) (hnorm z) 2)).trans hvar

/-- Uniform kernel error controls the difference of the two actual
centred empirical rows, without an assumption about the sample.
This includes the mean's own interpolation error. -/
theorem light_centred_grid_error {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ}
    (A B : Ω→V) (hA : Integrable A μ) (hB : Integrable B μ)
    (e : ℝ) (he : 0≤e) (h : ∀ z,‖A z-B z‖≤e) (w : Fin N→Ω) :
    ‖(∑ k : Fin N,(A (w k)-∫ z,A z ∂μ))-
      (∑ k : Fin N,(B (w k)-∫ z,B z ∂μ))‖ ≤ 2*(N:ℝ)*e := by
  have hm : ‖(∫ z,A z ∂μ)-(∫ z,B z ∂μ)‖ ≤ e := by
    rw [←integral_sub hA hB]
    calc
      _ ≤ ∫ z,‖A z-B z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω,e ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
        (integrable_const _) (ae_of_all _ h)
      _ = _ := by simp
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : Fin N,‖(A (w k)-∫ z,A z ∂μ)-(B (w k)-∫ z,B z ∂μ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin N,2*e := by
      apply Finset.sum_le_sum
      intro k _
      have heq : (A (w k)-∫ z,A z ∂μ)-(B (w k)-∫ z,B z ∂μ)=
          (A (w k)-B (w k))-((∫ z,A z ∂μ)-(∫ z,B z ∂μ)) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith [h (w k)])
    _ = _ := by simp; ring

/-- The conditional clipping error is estimated by the un-clipped
second moment; the fast-source deletion cost is a separate
absolute first moment on the fast set. -/
theorem light_clip_mean_bias {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Ω) (S : Set Ω) (hS : MeasurableSet S)
    (A clip : Ω→V) (hA : Integrable A μ) (hc : Integrable clip μ)
    (s : ℝ) (hs : 0<s) (h2 : Integrable (fun z=>‖A z‖^2) μ)
    (hclip : ∀ z,‖A z-clip z‖≤‖A z‖^2/s) :
    ‖(∫ z,A z ∂μ)-(∫ z,S.indicator clip z ∂μ)‖ ≤
      (∫ z,‖A z‖^2 ∂μ)/s+∫ z,Sᶜ.indicator (fun z=>‖A z‖) z ∂μ := by
  have hci := hc.indicator hS
  rw [←integral_sub hA hci]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z,(‖A z‖^2/s+Sᶜ.indicator (fun z=>‖A z‖) z) ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _)
        ((h2.div_const _).add (hA.norm.indicator hS.compl))
      refine ae_of_all _ fun z=>?_
      change ‖A z-S.indicator clip z‖≤‖A z‖^2/s+Sᶜ.indicator (fun z=>‖A z‖) z
      by_cases hz : z∈S
      · simpa [indicator_of_mem hz,indicator_of_notMem (show z∉Sᶜ from not_not.mpr hz)] using hclip z
      · rw [indicator_of_notMem hz,sub_zero,indicator_of_mem (show z∈Sᶜ from hz)]
        exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hs.le)
    _ = _ := by
      rw [integral_add (h2.div_const _) (hA.norm.indicator hS.compl),integral_div]

end ChaosF.Proofs
