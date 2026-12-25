module

public import ChaosF.Level1.Proofs.ScalarBernstein
public import RepulsiveChaos.Step.Exterior.Bernstein
public import Mathlib.MeasureTheory.Integral.Pi

/-! Centred rows of a bounded pair kernel under a product law: all labels at once. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

theorem wts_all_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (U : Ω → Ω → ℝ) (hU : Measurable (Function.uncurry U)) (b V t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hcap : ∀ x z, |U x z| ≤ b) (hV : ∀ x, ∫ z, (U x z) ^ 2 ∂μ ≤ V) :
    ∃ G : Set (Fin (n+1) → Ω), MeasurableSet G ∧
      (Measure.pi fun _ : Fin (n+1) => μ) Gᶜ ≤ (n+1:ℕ) * ENNReal.ofReal (2 * Real.exp (-t)) ∧
      ∀ z ∈ G, ∀ i, |∑ j ∈ univ.erase i, (U (z i) (z j) - ∫ w, U (z i) w ∂μ)| ≤ Real.sqrt (2 * (n * V) * t) + 2 * b * t / 3 := by
  set thr := Real.sqrt (2 * (n * V) * t) + 2 * b * t / 3 with hthr
  have hm : Measurable fun x => ∫ w, U x w ∂μ := hU.stronglyMeasurable.integral_prod_right'.measurable
  let E : Set (Ω × (Fin n → Ω)) := {x | thr < |∑ j, (U x.1 (x.2 j) - ∫ w, U x.1 w ∂μ)|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ =>
    (hU.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).sub (hm.comp measurable_fst)))
  have hfib (x : Ω) : (Measure.pi fun _ : Fin n => μ) (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    have hY : Measurable (U x) := hU.comp (measurable_const.prodMk measurable_id)
    have hint : Integrable (U x) μ := Integrable.of_bound hY.aestronglyMeasurable b
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hcap x z)
    have hmean : |∫ w, U x w ∂μ| ≤ b := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := U x) (C := b)
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hcap x z)
      simpa using this
    have hvar : ∫ z, (U x z - ∫ w, U x w ∂μ) ^ 2 ∂μ ≤ V := by
      have hsq : Integrable (fun z => U x z ^ 2) μ := Integrable.of_bound (hY.pow_const 2).aestronglyMeasurable (b^2)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcap x z) 2)
      set m := ∫ w, U x w ∂μ with hm'
      have hi2 : Integrable (fun z => 2 * m * U x z) μ := hint.const_mul _
      have : ∫ z, (U x z - m) ^ 2 ∂μ = (∫ z, U x z ^ 2 ∂μ) - m ^ 2 := by
        have he : (fun z => (U x z - m) ^ 2) = fun z => (U x z ^ 2 - 2 * m * U x z) + m ^ 2 := by funext z; ring
        have h1 : ∫ z, ((U x z ^ 2 - 2 * m * U x z) + m ^ 2) ∂μ = (∫ z, (U x z ^ 2 - 2 * m * U x z) ∂μ) + ∫ _z : Ω, m ^ 2 ∂μ :=
          integral_add (hsq.sub hi2) (integrable_const _)
        have h2 : ∫ z, (U x z ^ 2 - 2 * m * U x z) ∂μ = (∫ z, U x z ^ 2 ∂μ) - ∫ z, 2 * m * U x z ∂μ := integral_sub hsq hi2
        rw [he, h1, h2, integral_const_mul, ← hm', integral_const]
        simp only [probReal_univ, one_smul]
        ring
      rw [this]
      exact (sub_le_self _ (sq_nonneg _)).trans (hV x)
    have hmain := scalar_bernstein_independent_proof μ (n := n) (fun _ => U x) (fun _ => hY) (c := 2 * b) (V := n * V) (t := t)
      (by positivity) ht (fun _ z => by
        refine (abs_sub _ _).trans ?_
        linarith [hcap x z])
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _))
    refine le_trans (measure_mono ?_) hmain
    intro ω hω
    have hω' : thr < |∑ j, (U x (ω j) - ∫ w, U x w ∂μ)| := hω
    rw [Finset.sum_sub_distrib] at hω'
    change _ < _
    exact hω'
  let A := fun i : Fin (n+1) => {z : Fin (n+1) → Ω | (z i, fun k => z (i.succAbove k)) ∈ E}
  have hA (i : Fin (n+1)) : MeasurableSet (A i) := hE.preimage ((measurable_pi_apply i).prodMk
    (measurable_pi_iff.mpr fun k => measurable_pi_apply _))
  have hprob (i : Fin (n+1)) : (Measure.pi fun _ : Fin (n+1) => μ) (A i) ≤ ENNReal.ofReal (2 * Real.exp (-t)) :=
    RepulsiveChaos.pi_fibre_le μ i E hE _ hfib
  refine ⟨(⋃ i, A i)ᶜ, (MeasurableSet.iUnion hA).compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (n+1)))) => hprob i)
    simpa using hh
  · intro z hz i
    have hi : z ∉ A i := fun ha => hz (mem_iUnion.mpr ⟨i, ha⟩)
    have hh : |∑ j : Fin n, (U (z i) (z (i.succAbove j)) - ∫ w, U (z i) w ∂μ)| ≤ thr := le_of_not_gt hi
    rw [show (univ : Finset (Fin (n+1))).erase i = univ.filter (fun j => j ≠ i) by ext j; simp, RepulsiveChaos.sum_filter_ne_eq]
    simpa using hh

end ChaosF.Proofs
