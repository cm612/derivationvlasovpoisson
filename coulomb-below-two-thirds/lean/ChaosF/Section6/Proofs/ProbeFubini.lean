module
public import ChaosF.Section6.Proofs.ProbeDensity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Time-product bound: Tonelli turns a product of visit lengths into the
probability of a simultaneous event at independently chosen times. -/
theorem probe_fubini {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (V : ι → Ω → Set ℝ)
    (hV : ∀ i, MeasurableSet {a : Ω × ℝ | a.2 ∈ V i a.1})
    (J : ι → Set ℝ) (hJ : ∀ i, MeasurableSet (J i))
    (hsub : ∀ i a, V i a ⊆ J i) (B : ℝ≥0∞)
    (hbound : ∀ t : ι → ℝ, (∀ i, t i ∈ J i) → μ {a | ∀ i, t i ∈ V i a} ≤ B) :
    ∫⁻ a, ∏ i, volume (V i a) ∂μ ≤ B * ∏ i, volume (J i) := by
  classical
  let A : Set (Ω × (ι → ℝ)) := {a | ∀ i, a.2 i ∈ V i a.1}
  have hA : MeasurableSet A := by
    unfold A
    rw [show {a : Ω × (ι → ℝ) | ∀ i, a.2 i ∈ V i a.1} =
      ⋂ i, {a | a.2 i ∈ V i a.1} by ext a; simp]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun a : Ω × (ι → ℝ) => (a.1,a.2 i)) ⁻¹' {a : Ω × ℝ | a.2 ∈ V i a.1})
    exact (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) (hV i)
  let L : Ω × (ι → ℝ) → ℝ≥0∞ := A.indicator 1
  have hL : Measurable L := measurable_const.indicator hA
  have h1 (a : Ω) : ∏ i, volume (V i a) = ∫⁻ t : ι → ℝ, L (a,t) ∂(Measure.pi fun _ : ι => volume) := by
    have hm (i : ι) : MeasurableSet (V i a) := (measurable_const.prodMk measurable_id) (hV i)
    have he : (fun t : ι → ℝ => L (a,t)) = fun t => ∏ i, (V i a).indicator (1 : ℝ → ℝ≥0∞) (t i) := by
      funext t
      by_cases ht : ∀ i, t i ∈ V i a
      · rw [show L (a,t) = 1 by exact indicator_of_mem ht _]
        simp [ht]
      · rw [show L (a,t) = 0 by exact indicator_of_notMem ht _]
        push Not at ht
        obtain ⟨i,hi⟩ := ht
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [he,probe_lint_pi volume (fun i => (V i a).indicator 1) (fun i => measurable_const.indicator (hm i))]
    congr 1
    funext i
    exact (lintegral_indicator_one (hm i)).symm
  have h2 (t : ι → ℝ) : ∫⁻ a, L (a,t) ∂μ = μ {a | ∀ i, t i ∈ V i a} := by
    have hm : MeasurableSet {a | ∀ i, t i ∈ V i a} := (measurable_id.prodMk measurable_const) hA
    rw [←lintegral_indicator_one hm]
    apply lintegral_congr
    intro a
    by_cases ht : ∀ i, t i ∈ V i a <;> simp [L,A,ht]
  calc
    _ = ∫⁻ a, ∫⁻ t, L (a,t) ∂(Measure.pi fun _ : ι => volume) ∂μ := lintegral_congr h1
    _ = ∫⁻ p, L p ∂(μ.prod (Measure.pi fun _ : ι => volume)) := (lintegral_prod _ hL.aemeasurable).symm
    _ = ∫⁻ t, ∫⁻ a, L (a,t) ∂μ ∂(Measure.pi fun _ : ι => volume) := lintegral_prod_symm' _ hL
    _ = ∫⁻ t : ι → ℝ, μ {a | ∀ i, t i ∈ V i a} ∂(Measure.pi fun _ : ι => volume) := lintegral_congr h2
    _ ≤ ∫⁻ t : ι → ℝ, (univ.pi J).indicator (fun _ => B) t ∂(Measure.pi fun _ : ι => volume) := by
      apply lintegral_mono
      intro t
      by_cases ht : ∀ i, t i ∈ J i
      · rw [indicator_of_mem (mem_univ_pi.mpr ht)]
        exact hbound t ht
      · rw [indicator_of_notMem (fun h => ht (mem_univ_pi.mp h))]
        have he : {a | ∀ i, t i ∈ V i a} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro a ha
          exact ht fun i => hsub i a (ha i)
        change μ {a | ∀ i, t i ∈ V i a} ≤ 0
        rw [he,measure_empty]
    _ = _ := by
      rw [lintegral_indicator (MeasurableSet.univ_pi hJ),lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Measure.pi_pi]
end ChaosF.Proofs
