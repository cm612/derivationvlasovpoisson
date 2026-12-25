module

public import ChaosF.Final.Proofs.TheSco5

/-! # `tsc_R` bounds, part 4: parametric integrals with a moving upper limit, uniform in the parameter

`trb_intU`: copy of `prc5_intC` for integrals `∫_0^t F t s z ds` where the integrand also depends on the parameter
`t ∈ T`; the derivative bounds of the integral are uniform in `t ∈ T` (if the integrand's bounds are, and `|t| ≤ L`).
This is the uniformity in `t` needed for the integral term `Θ_t` of `tsc_scoT` (R1, see `TheRbd3`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- Parametric integrals `∫_0^t F t s z ds` with `t`-uniform derivative bounds (copy of `prc5_intC`). -/
theorem trb_intU (n : ℕ) : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (T : Set ℝ) (L : ℝ) (F : ℝ → ℝ → Phase → W),
    (∀ t ∈ T, |t| ≤ L) →
    (∀ t ∈ T, ∀ s ∈ uIcc 0 t, ContDiff ℝ n (F t s)) →
    (∀ t ∈ T, ∀ j ≤ n, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (F t p.1) p.2) (uIcc 0 t ×ˢ univ)) →
    (∀ j ≤ n, ∃ B : ℝ, ∀ t ∈ T, ∀ s ∈ uIcc 0 t, ∀ z : Phase, ‖iteratedFDeriv ℝ j (F t s) z‖ ≤ B) →
    (∀ t ∈ T, ContDiff ℝ n (fun z : Phase => ∫ s in (0 : ℝ)..t, F t s z)) ∧
      ∀ j ≤ n, ∃ B : ℝ, ∀ t ∈ T, ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (fun z : Phase => ∫ s in (0 : ℝ)..t, F t s z) z‖ ≤ B := by
  induction n with
  | zero =>
    intro W _ _ _ T L F hT hC hJ hB
    obtain ⟨B0, hB0⟩ := hB 0 le_rfl
    have hsz : ∀ t ∈ T, ∀ z : Phase, ContinuousOn (fun s => F t s z) (uIcc 0 t) := fun t ht z =>
      (prc5_cont0 (F t) (hJ t ht 0 le_rfl)).comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨hs, mem_univ _⟩)
    have hcont : ∀ t ∈ T, Continuous (fun z : Phase => ∫ s in (0 : ℝ)..t, F t s z) := by
      intro t ht
      refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => B0) ?_ ?_ ?_ ?_
      · intro z
        exact ((hsz t ht z).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · intro z
        refine ae_of_all _ fun s hs => ?_
        have := hB0 t ht s (uIoc_subset_uIcc hs) z
        rwa [norm_iteratedFDeriv_zero] at this
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun s hs => ?_
        exact (hC t ht s (uIoc_subset_uIcc hs)).continuous
    refine ⟨fun t ht => contDiff_zero.2 (hcont t ht), fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    refine ⟨max B0 0 * max L 0, fun t ht z => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B0) fun s hs => ?_).trans ?_
    · have := hB0 t ht s (uIoc_subset_uIcc hs) z
      rwa [norm_iteratedFDeriv_zero] at this
    · refine mul_le_mul (le_max_left _ _) ?_ (abs_nonneg _) (le_max_right _ _)
      rw [sub_zero]
      exact (hT t ht).trans (le_max_left _ _)
  | succ n ih =>
    intro W _ _ _ T L F hT hC hJ hB
    have hF1 : ∀ t ∈ T, ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (F t p.1) p.2) (uIcc 0 t ×ˢ univ) :=
      fun t ht => prc5_cont1 (F t) (hJ t ht 1 (by omega))
    have hF1z : ∀ t ∈ T, ∀ z : Phase, ContinuousOn (fun s => fderiv ℝ (F t s) z) (uIcc 0 t) := fun t ht z =>
      (hF1 t ht).comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    have hsz : ∀ t ∈ T, ∀ z : Phase, ContinuousOn (fun s => F t s z) (uIcc 0 t) := fun t ht z =>
      (prc5_cont0 (F t) (hJ t ht 0 (by omega))).comp (continuousOn_id.prodMk continuousOn_const)
        (fun s hs => ⟨hs, mem_univ _⟩)
    obtain ⟨B1, hB1⟩ := hB 1 (by omega)
    have hdiff : ∀ t ∈ T, ∀ s ∈ uIcc 0 t, ∀ z, HasFDerivAt (F t s) (fderiv ℝ (F t s) z) z := fun t ht s hs z =>
      ((hC t ht s hs).differentiable (by simp) z).hasFDerivAt
    have hHas : ∀ t ∈ T, ∀ z : Phase, HasFDerivAt (fun z : Phase => ∫ s in (0 : ℝ)..t, F t s z)
        (∫ s in (0 : ℝ)..t, fderiv ℝ (F t s) z) z := by
      intro t ht z
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun z s => fderiv ℝ (F t s) z)
        (bound := fun _ => B1) (s := univ) Filter.univ_mem ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · exact Filter.Eventually.of_forall fun x =>
          ((hsz t ht x).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · exact (hsz t ht z).intervalIntegrable
      · exact ((hF1z t ht z).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
      · refine ae_of_all _ fun s hs x _ => ?_
        have := hB1 t ht s (uIoc_subset_uIcc hs) x
        rw [norm_iteratedFDeriv_one] at this
        exact this
      · exact ae_of_all _ fun s hs x _ => hdiff t ht s (uIoc_subset_uIcc hs) x
    have hI_eq : ∀ t ∈ T, fderiv ℝ (fun z : Phase => ∫ s in (0 : ℝ)..t, F t s z) =
        fun z => ∫ s in (0 : ℝ)..t, fderiv ℝ (F t s) z := fun t ht => funext fun z => (hHas t ht z).fderiv
    have hJ' : ∀ t ∈ T, ∀ j ≤ n, ContinuousOn
        (fun p : ℝ × Phase => iteratedFDeriv ℝ j (fun y => fderiv ℝ (F t p.1) y) p.2) (uIcc 0 t ×ˢ univ) := by
      intro t ht j hj
      have h1 := (continuousMultilinearCurryRightEquiv' ℝ j Phase W).continuous.comp_continuousOn
        (hJ t ht (j + 1) (by omega))
      refine h1.congr ?_
      intro p _
      simp only [Function.comp_apply]
      rw [prc5_fderiv_iter]
    have hB' : ∀ j ≤ n, ∃ B : ℝ, ∀ t ∈ T, ∀ s ∈ uIcc 0 t, ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (F t s) y) z‖ ≤ B := by
      intro j hj
      obtain ⟨B, hB'⟩ := hB (j + 1) (by omega)
      exact ⟨B, fun t ht s hs z => by rw [norm_iteratedFDeriv_fderiv]; exact hB' t ht s hs z⟩
    have hC' : ∀ t ∈ T, ∀ s ∈ uIcc 0 t, ContDiff ℝ n (fun y => fderiv ℝ (F t s) y) := fun t ht s hs =>
      (hC t ht s hs).fderiv_right (m := n) le_rfl
    obtain ⟨hc', hbd'⟩ := ih (Phase →L[ℝ] W) T L (fun t s y => fderiv ℝ (F t s) y) hT hC' hJ' hB'
    refine ⟨fun t ht => ?_, fun j hj => ?_⟩
    · rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun z => (hHas t ht z).differentiableAt, fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
      rw [hI_eq t ht]
      exact hc' t ht
    rcases j with _ | j
    · obtain ⟨B0, hB0⟩ := hB 0 (by omega)
      refine ⟨max B0 0 * max L 0, fun t ht z => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B0) fun s hs => ?_).trans ?_
      · have := hB0 t ht s (uIoc_subset_uIcc hs) z
        rwa [norm_iteratedFDeriv_zero] at this
      · refine mul_le_mul (le_max_left _ _) ?_ (abs_nonneg _) (le_max_right _ _)
        rw [sub_zero]
        exact (hT t ht).trans (le_max_left _ _)
    · obtain ⟨B, hBj⟩ := hbd' j (by omega)
      refine ⟨B, fun t ht z => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, hI_eq t ht]
      exact hBj t ht z

end ChaosF.Proofs
