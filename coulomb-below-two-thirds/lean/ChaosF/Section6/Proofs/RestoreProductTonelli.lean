module
public import ChaosF.Section6.Proofs.ProbeDensity

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Tonelli across independent integration windows. Only the time
variables are independent; the spatial tests may share the same array. -/
theorem restore_product_tonelli {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (J : ι → Set ℝ) (hJ : ∀ i, MeasurableSet (J i))
    (f : ι → Ω → ℝ≥0∞) (G : ι → Ω × ℝ → ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (B : ι → ℝ≥0∞)
    (hf : ∀ (x : Ω) (i : ι), f i x ≤ ∫⁻ t in J i, G i (x,t))
    (hB : ∀ t : ι → ℝ, (∀ i, t i ∈ J i) →
      (∫⁻ x, ∏ i, G i (x,t i) ∂μ) ≤ ∏ i, B i) :
    (∫⁻ x, ∏ i, f i x ∂μ) ≤ ∏ i, B i * volume (J i) := by
  classical
  let S : Set (ι → ℝ) := Set.univ.pi J
  let ν : Measure (ι → ℝ) := Measure.pi fun i => volume.restrict (J i)
  let H (p : Ω × (ι → ℝ)) := ∏ i, G i (p.1,p.2 i)
  have hS : MeasurableSet S := MeasurableSet.univ_pi hJ
  have hH : Measurable H := Finset.measurable_prod _ fun i _ =>
    (hG i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hν : ν = (Measure.pi fun _ : ι => (volume : Measure ℝ)).restrict S :=
    (Measure.restrict_pi_pi _ J).symm
  letI : SigmaFinite ν := by unfold ν; infer_instance
  have hsplit (x : Ω) : (∫⁻ t, H (x,t) ∂ν) = ∏ i, ∫⁻ t in J i, G i (x,t) := by
    rw [hν,←lintegral_indicator hS]
    have he : S.indicator (fun t : ι → ℝ => H (x,t)) =
        fun t => ∏ i, (J i).indicator (fun y => G i (x,y)) (t i) := by
      funext t
      by_cases ht : ∀ i, t i ∈ J i
      · rw [indicator_of_mem (Set.mem_univ_pi.mpr ht)]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (ht i) (fun y => G i (x,y))).symm
      · rw [indicator_of_notMem (fun hs => ht (Set.mem_univ_pi.mp hs))]
        push Not at ht
        obtain ⟨i,hi⟩ := ht
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
    rw [he]
    have hA (i : ι) : Measurable ((J i).indicator (fun y => G i (x,y))) :=
      ((hG i).comp (measurable_const.prodMk measurable_id)).indicator (hJ i)
    rw [probe_lint_pi volume (fun i => (J i).indicator (fun y => G i (x,y))) hA]
    apply Finset.prod_congr rfl
    intro i _
    rw [lintegral_indicator (hJ i)]
  calc
    _ ≤ ∫⁻ x, (∫⁻ t, H (x,t) ∂ν) ∂μ := lintegral_mono fun x => by
      rw [hsplit]
      exact Finset.prod_le_prod fun i _ => hf x i
    _ = ∫⁻ t, (∫⁻ x, H (x,t) ∂μ) ∂ν :=
      (lintegral_prod H hH.aemeasurable).symm.trans (lintegral_prod_symm' H hH)
    _ ≤ ∫⁻ _t, (∏ i, B i) ∂ν := by
      apply lintegral_mono_ae
      rw [hν]
      apply (ae_restrict_iff' hS).mpr
      exact ae_of_all _ fun t ht => hB t (Set.mem_univ_pi.mp ht)
    _ = _ := by
      rw [lintegral_const]
      have hmass : ν univ = ∏ i, volume (J i) := by
        unfold ν
        rw [Measure.pi_univ]
        simp only [Measure.restrict_apply_univ]
      rw [hmass,Finset.prod_mul_distrib]

end ChaosF.S6
