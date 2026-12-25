module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Product occupation with separate finite clocks in the rows -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- The relative motion in different rows may use different dwell
times. The clocks may mix ordinary time with endpoint atoms. Only the
joint fixed-time bound needs the dependence between the offset rows. -/
theorem hat_tests_clock_product {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (V : ι → Ω → Set ℝ) (hV : ∀ i, MeasurableSet {a : Ω × ℝ | a.2 ∈ V i a.1})
    (J : ι → Set ℝ) (hJ : ∀ i, MeasurableSet (J i))
    (hsub : ∀ i a, V i a ⊆ J i) (B : Set Ω)
    (d : ι → ℝ≥0∞) (hd : ∀ a ∈ B, ∀ i, d i ≤ ν i (V i a))
    (K : ℝ≥0∞)
    (hK : ∀ t : ι → ℝ, (∀ i, t i ∈ J i) → μ {a | ∀ i, t i ∈ V i a} ≤ K) :
    (∏ i, d i) * μ B ≤ K * ∏ i, ν i (J i) := by
  classical
  let A : Set (Ω × (ι → ℝ)) := {a | ∀ i, a.2 i ∈ V i a.1}
  have hA : MeasurableSet A := by
    unfold A
    rw [show {a : Ω × (ι → ℝ) | ∀ i, a.2 i ∈ V i a.1} =
      ⋂ i, {a | a.2 i ∈ V i a.1} by ext a; simp]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun a : Ω × (ι → ℝ) => (a.1, a.2 i)) ⁻¹' {a : Ω × ℝ | a.2 ∈ V i a.1})
    exact (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) (hV i)
  let π := Measure.pi ν
  let m := fun a => π ((fun t => (a,t)) ⁻¹' A)
  have hm : Measurable m := measurable_measure_prodMk_left hA
  have hBm : ∀ a ∈ B, (∏ i, d i) ≤ m a := by
    intro a ha
    change _ ≤ π ((fun t => (a,t)) ⁻¹' A)
    have he : (fun t => (a,t)) ⁻¹' A = univ.pi (fun i => V i a) := by
      ext t
      simp [A, mem_univ_pi]
    rw [he, Measure.pi_pi]
    exact Finset.prod_le_prod' fun i _ => hd a ha i
  calc
    _ ≤ (∏ i, d i) * μ {a | (∏ i, d i) ≤ m a} :=
      mul_le_mul' le_rfl (measure_mono hBm)
    _ ≤ ∫⁻ a, m a ∂μ := mul_meas_ge_le_lintegral hm _
    _ = (μ.prod π) A := (Measure.prod_apply hA).symm
    _ = ∫⁻ t : ι → ℝ, μ {a | ∀ i, t i ∈ V i a} ∂π := Measure.prod_apply_symm hA
    _ ≤ ∫⁻ t : ι → ℝ, (univ.pi J).indicator (fun _ => K) t ∂π := by
      apply lintegral_mono
      intro t
      by_cases ht : ∀ i, t i ∈ J i
      · rw [indicator_of_mem (mem_univ_pi.mpr ht)]
        exact hK t ht
      · rw [indicator_of_notMem (fun h => ht (mem_univ_pi.mp h))]
        have he : {a | ∀ i, t i ∈ V i a} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun a ha => ht fun i => hsub i a (ha i)
        change μ {a | ∀ i, t i ∈ V i a} ≤ 0
        rw [he, measure_empty]
    _ = _ := by
      rw [lintegral_indicator (MeasurableSet.univ_pi hJ), lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.pi_pi]

end ChaosF.Proofs
