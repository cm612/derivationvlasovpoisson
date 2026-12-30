module

public import RieszChaos.ProofsB.SoftReverse.RvsTraForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- **Pair-statistic transfer (4).** For a bounded measurable symmetric centred kernel `H` on
the phase space and a bounded measurable `e` with `∫ e = 0`, the centred pair statistic minus the
quadratic form `rvsForm h` of the image `e ∘ Z` has second moment at most `ε² / 2` under the
product law, provided `∫∫ (H - ⟪e z, h e w⟫)² ≤ ε²`. -/
theorem rvs_tra_form {m : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) (hHm : Measurable (fun p : Phase × Phase => H p.1 p.2))
    (hHb : ∃ C : ℝ, ∀ z w, |H z w| ≤ C) (hHs : ∀ z w, H z w = H w z)
    (hHc : ∀ z, ∫ w, H z w ∂μ = 0)
    (e : Phase → RvsV m) (he : Measurable e) (heb : ∃ C : ℝ, ∀ z, ‖e z‖ ≤ C)
    (he0 : ∫ z, e z ∂μ = 0)
    (h : RvsV m →L[ℝ] RvsV m) (hh : RvsSymm h) (ε : ℝ)
    (hε : ∫ z, ∫ w, (H z w - inner ℝ (e z) (h (e w))) ^ 2 ∂μ ∂μ ≤ ε ^ 2) (N : ℕ) :
    ∫ Z : Fin N → Phase,
        (pairKernelAverage H Z - rvsForm h Finset.univ (fun i => e (Z i))) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ε ^ 2 / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pairKernelAverage, rvsForm]
    positivity
  obtain ⟨CH, hCH⟩ := hHb
  obtain ⟨Ce, hCe⟩ := heb
  have hC0 : 0 ≤ max Ce 0 := le_max_right _ _
  have hCe' : ∀ z, ‖e z‖ ≤ max Ce 0 := fun z => (hCe z).trans (le_max_left _ _)
  have hinner : ∀ z w, |inner ℝ (e z) (h (e w))| ≤ max Ce 0 * (‖h‖ * max Ce 0) := by
    intro z w
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h2 : ‖h (e w)‖ ≤ ‖h‖ * max Ce 0 :=
      (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCe' w) (norm_nonneg _))
    exact mul_le_mul (hCe' z) h2 (norm_nonneg _) hC0
  have hKm : Measurable (fun p : Phase × Phase => H p.1 p.2 - inner ℝ (e p.1) (h (e p.2))) :=
    hHm.sub ((he.comp measurable_fst).inner (h.continuous.measurable.comp (he.comp measurable_snd)))
  have hKbd : ∃ B : ℝ, ∀ z w : Phase, |H z w - inner ℝ (e z) (h (e w))| ≤ B := by
    refine ⟨CH + max Ce 0 * (‖h‖ * max Ce 0), fun z w => ?_⟩
    have habs := abs_sub (H z w) (inner ℝ (e z) (h (e w)))
    linarith [hCH z w, hinner z w]
  have hKs : ∀ z w, H z w - inner ℝ (e z) (h (e w)) = H w z - inner ℝ (e w) (h (e z)) := by
    intro z w
    have hi : inner ℝ (e z) (h (e w)) = inner ℝ (e w) (h (e z)) := by
      rw [hh, real_inner_comm]
    rw [hHs z w, hi]
  have he_int : Integrable e μ :=
    Integrable.of_bound he.aestronglyMeasurable (max Ce 0) (ae_of_all _ fun z => hCe' z)
  have hHint : ∀ z, Integrable (fun w => H z w) μ := fun z =>
    Integrable.of_bound ((hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      CH (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hCH z w)
  have hhe : Integrable (fun w => h (e w)) μ :=
    Integrable.of_bound ((h.continuous.measurable.comp he).aestronglyMeasurable)
      (‖h‖ * max Ce 0)
      (ae_of_all _ fun w => (h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hCe' w) (norm_nonneg _)))
  have hinner_int : ∀ z, Integrable (fun w => inner ℝ (e z) (h (e w))) μ := fun z =>
    Integrable.of_bound ((measurable_const.inner (h.continuous.measurable.comp he)).aestronglyMeasurable)
      (max Ce 0 * (‖h‖ * max Ce 0))
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hinner z w)
  have hint0 : ∀ z, ∫ w, inner ℝ (e z) (h (e w)) ∂μ = 0 := by
    intro z
    rw [integral_inner hhe (e z)]
    have hzero : ∫ w, h (e w) ∂μ = 0 := by
      rw [ContinuousLinearMap.integral_comp_comm h he_int, he0, map_zero]
    rw [hzero, inner_zero_right]
  have hKc : ∀ z, ∫ w, (H z w - inner ℝ (e z) (h (e w))) ∂μ = 0 := by
    intro z
    rw [integral_sub (hHint z) (hinner_int z), hHc z, hint0 z, sub_zero]
  have hpair := rvs_pair_l2 (μ := μ) (N := N)
    (fun z w => H z w - inner ℝ (e z) (h (e w))) hKm hKbd hKs hKc Finset.univ
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hL2' : (1 / 2 : ℝ) * ∫ x, ∫ y, (H x y - inner ℝ (e x) (h (e y))) ^ 2 ∂μ ∂μ
      ≤ ε ^ 2 / 2 := by
    linarith [hε]
  have hpt : ∀ Z : Fin N → Phase,
      (pairKernelAverage H Z - rvsForm h Finset.univ (fun i => e (Z i))) ^ 2
        = ((1 / 2 : ℝ) * ((Finset.univ : Finset (Fin N)).card : ℝ)⁻¹ * ∑ i ∈ Finset.univ,
            ∑ j ∈ Finset.univ, (if i = j then 0 else
              H (Z i) (Z j) - inner ℝ (e (Z i)) (h (e (Z j))))) ^ 2 := by
    intro Z
    rw [rvsTra_form_identity H hHs e h hh Z, Finset.card_univ, Fintype.card_fin]
    simp only [ne_eq, ite_not, mul_assoc]
  simp only [hpt]
  exact hpair.trans hL2'

end RieszChaos.ProofsB
