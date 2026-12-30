module

public import RieszChaos.ProofsB.SoftReverse.SdwDefs
public import RieszChaos.ProofsB.SoftReverse.SdgRow

/-! # Forward input: the algebraic clauses (prefix `sdwf_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set
open RieszChaos RieszChaos.ProofsB.SoftUniform

variable {C d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}

lemma sdwf_mem0 {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : (0 : ℝ) ∈ softTimeInterval T :=
  ⟨le_rfl, ht.1.trans ht.2⟩

lemma sdwf_A_meas (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Measurable (Function.uncurry (sdwf_A O t)) :=
  (O.P_C1 0 (sdwf_mem0 ht) t ht).continuous.neg.measurable

lemma sdwf_A_symm (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (z w : Phase) :
    sdwf_A O t z w = sdwf_A O t w z := by
  unfold sdwf_A
  rw [O.P_symm 0 (sdwf_mem0 ht) t ht z w]

lemma sdwf_A_centred (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    IsSeparatelyCentredKernel μ (sdwf_A O t) := by
  have h := O.P_centred 0 (sdwf_mem0 ht) t ht
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · simp only [sdwf_A, integral_neg, h.1 z, neg_zero]
  · simp only [sdwf_A, integral_neg, h.2 z', neg_zero]

lemma sdwf_A_zero (O : SdyOps C d T μ W) (hT : 0 ≤ T) (z w : Phase) : sdwf_A O 0 z w = 0 := by
  unfold sdwf_A
  rw [O.P_diag 0 ⟨le_rfl, hT⟩ z w, neg_zero]

lemma sdwf_A_sup (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (z w : Phase) :
    |sdwf_A O t z w| ≤ C / d := by
  unfold sdwf_A
  rw [abs_neg]
  exact O.P_sup 0 (sdwf_mem0 ht) t ht z w

lemma sdwf_A_cont (O : SdyOps C d T μ W) (hT : 0 ≤ T) (z w : Phase) :
    ContinuousOn (fun t => sdwf_A O t z w) (Icc (0:ℝ) T) := by
  unfold sdwf_A
  refine ContinuousOn.neg ?_
  have hmap : Continuous (fun t : ℝ => (((0 : ℝ), t), (z, w))) := by fun_prop
  exact O.P_cont.comp hmap.continuousOn
    (fun t ht => ⟨⟨⟨le_rfl, hT⟩, ht⟩, Set.mem_univ _⟩)

/-- Nested integral of a bounded measurable function as a product integral. -/
lemma sdwf_nested [IsProbabilityMeasure μ] (F : Phase → Phase → ℝ) (M : ℝ)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ z w, |F z w| ≤ M) :
    ∫ z, ∫ w, F z w ∂μ ∂μ = ∫ p, F p.1 p.2 ∂(μ.prod μ) := by
  have hint : Integrable (fun p : Phase × Phase => F p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hm.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact hb p.1 p.2)
  exact (integral_prod _ hint).symm

/-- The nested integral of `A_t A_u`. -/
lemma sdwf_cov_nested [IsProbabilityMeasure μ] (O : SdyOps C d T μ W) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T) :
    ∫ z, ∫ w, sdwf_A O t z w * sdwf_A O u z w ∂μ ∂μ
      = ∫ p, sdwf_A O t p.1 p.2 * sdwf_A O u p.1 p.2 ∂(μ.prod μ) := by
  refine sdwf_nested _ ((C / d) * (C / d))
    ((sdwf_A_meas O ht).mul (sdwf_A_meas O hu)) (fun z w => ?_)
  rw [abs_mul]
  exact mul_le_mul (sdwf_A_sup O ht z w) (sdwf_A_sup O hu z w) (abs_nonneg _)
    ((abs_nonneg _).trans (sdwf_A_sup O ht z w))

/-- The nested integral of the square of the composed kernel. -/
lemma sdwf_quart_nested [IsProbabilityMeasure μ] (O : SdyOps C d T μ W) {t u : ℝ}
    (ht : t ∈ Icc (0:ℝ) T) (hu : u ∈ Icc (0:ℝ) T) :
    ∫ z, ∫ w, (∫ y, sdwf_A O t z y * sdwf_A O u y w ∂μ) ^ 2 ∂μ ∂μ
      = ∫ p, (∫ y, sdwf_A O t p.1 y * sdwf_A O u y p.2 ∂μ) ^ 2 ∂(μ.prod μ) := by
  have hF : Measurable (fun q : (Phase × Phase) × Phase =>
      sdwf_A O t q.1.1 q.2 * sdwf_A O u q.2 q.1.2) := by
    have h1 : Measurable (fun q : (Phase × Phase) × Phase => sdwf_A O t q.1.1 q.2) :=
      (sdwf_A_meas O ht).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun q : (Phase × Phase) × Phase => sdwf_A O u q.2 q.1.2) :=
      (sdwf_A_meas O hu).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact h1.mul h2
  have hm : Measurable (fun p : Phase × Phase =>
      ∫ y, sdwf_A O t p.1 y * sdwf_A O u y p.2 ∂μ) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  refine sdwf_nested (fun z w => (∫ y, sdwf_A O t z y * sdwf_A O u y w ∂μ) ^ 2)
    (((C / d) * (C / d)) ^ 2) (hm.pow_const 2) (fun z w => ?_)
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have hb : ∀ y, ‖sdwf_A O t z y * sdwf_A O u y w‖ ≤ (C / d) * (C / d) := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (sdwf_A_sup O ht z y) (sdwf_A_sup O hu y w) (abs_nonneg _)
      ((abs_nonneg _).trans (sdwf_A_sup O ht z y))
  have := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hb)
  simpa [Real.norm_eq_abs] using this

/-- Row bound of `A_t`, from `sdg_row`. -/
lemma sdwf_row {C₀ CO Cr d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hrow : ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase), SdyData C₀ d T χ g Φ →
      ∀ O : SdyOps CO d T (vlasovMeasure g 0) (sdyW χ d g Φ),
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
        (∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ Cr * (t - s) * (1 + Real.log (1 / d))) ∧
        (∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ Cr * (t - s) ^ 2 / d))
    (hD : SdyData C₀ d T χ g Φ) (O : SdyOps CO d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (z : Phase) :
    ∫ w, (sdwf_A O t z w) ^ 2 ∂(vlasovMeasure g 0) ≤ Cr * t * (1 + Real.log (1 / d)) := by
  have := (hrow _ _ _ _ _ hD O 0 (sdwf_mem0 ht) t ht ht.1 z).1
  rw [sub_zero] at this
  simpa only [sdwf_A, neg_sq] using this

end RieszChaos.ProofsB
