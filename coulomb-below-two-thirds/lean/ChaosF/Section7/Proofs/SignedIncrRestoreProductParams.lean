module
public import ChaosF.Section6.Proofs.ProbeDensity
public import ChaosF.Section6.Proofs.RestoreProductChoices

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs S6
open scoped ENNReal

/-- Tonelli for the product of time-and-segment integrals, without
independence of the spatial evaluations. -/
theorem signed_restore_product_parameters {ι Ω T : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace T] (ρ : Measure T) [SigmaFinite ρ]
    (μ : Measure Ω) [SigmaFinite μ] (J : ι → Set T) (hJ : ∀ i, MeasurableSet (J i))
    (f : ι → Ω → ℝ≥0∞) (G : ι → Ω × T → ℝ≥0∞) (hG : ∀ i, Measurable (G i))
    (B : ι → ℝ≥0∞)
    (hf : ∀ (x : Ω) (i : ι), f i x ≤ ∫⁻ t in J i, G i (x,t) ∂ρ)
    (hB : ∀ t : ι → T, (∀ i, t i ∈ J i) →
      (∫⁻ x, ∏ i, G i (x,t i) ∂μ) ≤ ∏ i, B i) :
    (∫⁻ x, ∏ i, f i x ∂μ) ≤ ∏ i, B i * ρ (J i) := by
  classical
  let S : Set (ι → T) := Set.univ.pi J
  let ν : Measure (ι → T) := Measure.pi fun i => ρ.restrict (J i)
  let H (p : Ω × (ι → T)) := ∏ i, G i (p.1,p.2 i)
  have hS : MeasurableSet S := MeasurableSet.univ_pi hJ
  have hH : Measurable H := Finset.measurable_prod _ fun i _ =>
    (hG i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hν : ν = (Measure.pi fun _ : ι => ρ).restrict S :=
    (Measure.restrict_pi_pi _ J).symm
  letI : SigmaFinite ν := by unfold ν; infer_instance
  have hsplit (x : Ω) : (∫⁻ t, H (x,t) ∂ν) = ∏ i, ∫⁻ t in J i, G i (x,t) ∂ρ := by
    rw [hν,←lintegral_indicator hS]
    have he : S.indicator (fun t : ι → T => H (x,t)) =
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
    rw [probe_lint_pi ρ (fun i => (J i).indicator (fun y => G i (x,y))) hA]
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
      have hmass : ν univ = ∏ i, ρ (J i) := by
        unfold ν
        rw [Measure.pi_univ]
        simp only [Measure.restrict_apply_univ]
      rw [hmass,Finset.prod_mul_distrib]

/-- A finite test choice may be made independently in each row. -/
theorem signed_restore_product_choices {ι Ω κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (μ : Measure Ω) (G : ι → κ → Ω → ℝ≥0∞)
    (hG : ∀ i k, Measurable (G i k)) (B : ι → κ → ℝ≥0∞)
    (hB : ∀ b : ι → κ, (∫⁻ x, ∏ i, G i (b i) x ∂μ) ≤ ∏ i, B i (b i)) :
    (∫⁻ x, ∏ i, ∑ k, G i k x ∂μ) ≤ ∏ i, ∑ k, B i k := by
  classical
  have he (x : Ω) : (∏ i, ∑ k, G i k x) = ∑ b : ι → κ, ∏ i, G i (b i) x :=
    (Fintype.prod_sum (fun (i : ι) (k : κ) => G i k x))
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_prod _ fun i _ => hG i (b i))]
  exact (Finset.sum_le_sum (fun b _ => hB b)).trans_eq (Fintype.prod_sum B).symm

end ChaosF.S7
