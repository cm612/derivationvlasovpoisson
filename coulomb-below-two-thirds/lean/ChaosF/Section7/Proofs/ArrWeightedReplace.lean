module

public import ChaosF.Section7.Proofs.ArrWeightedSup

/-! # Replacement bound for the maximal centered impulse -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem arr_weighted_replace {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (J : Finset (Fin N)) (g : ℝ → α → Pos)
    (hg : Measurable (Function.uncurry g)) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hb : ∀ u ∈ Icc a b, ∀ z, ‖g u z‖ ≤ M)
    (Z Z' : Fin N → α) (k : Fin N) (heq : ∀ i, i ≠ k → Z i = Z' i) :
    let S := fun Y => sSup ((fun t => ‖arr_weighted_Z μ J g a t Y‖) '' Icc a b)
    S Z - S Z' ≤ (∫ u in a..b, ‖g u (Z k)‖) + ∫ u in a..b, ‖g u (Z' k)‖ := by
  intro S
  let D := (∫ u in a..b, ‖g u (Z k)‖) + ∫ u in a..b, ‖g u (Z' k)‖
  have hD : 0 ≤ D := add_nonneg
    (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
    (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))
  have hbound (t : ℝ) (ht : t ∈ Icc a b) (z : α) :
      ‖arr_weighted_ui g a t z‖ ≤ ∫ u in a..b, ‖g u z‖ := by
    exact (intervalIntegral.norm_integral_le_integral_norm (f := fun u => g u z) ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun u => norm_nonneg (g u z))
        (arr_weighted_ui_integrable g hg hab hb z).norm)
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) :
      ‖arr_weighted_Z μ J g a t Z - arr_weighted_Z μ J g a t Z'‖ ≤ D := by
    have hbt : ∀ u ∈ Icc a t, ∀ z, ‖g u z‖ ≤ M :=
      fun u hu => hb u ⟨hu.1,hu.2.trans ht.2⟩
    rw [arr_weighted_Z_as_sum μ J g hg ht.1 hbt Z,
      arr_weighted_Z_as_sum μ J g hg ht.1 hbt Z', ← Finset.sum_sub_distrib]
    by_cases hk : k ∈ J
    · rw [Finset.sum_eq_single_of_mem k hk (fun i _ hi => by rw [heq i hi,sub_self])]
      rw [sub_sub_sub_cancel_right]
      exact (norm_sub_le _ _).trans (add_le_add (hbound t ht (Z k)) (hbound t ht (Z' k)))
    · rw [Finset.sum_eq_zero (fun i hi => by
        have hne : i ≠ k := fun h => hk (h ▸ hi)
        rw [heq i hne,sub_self]), norm_zero]
      exact hD
  have hbounded := (arr_weighted_sup μ J g hg hab hM hb).2 Z'
  have hS : S Z ≤ S Z' + D := by
    apply csSup_le ((nonempty_Icc.mpr hab).image _)
    rintro _ ⟨t,ht,rfl⟩
    have ht' : ‖arr_weighted_Z μ J g a t Z'‖ ≤ S Z' :=
      le_csSup hbounded (mem_image_of_mem _ ht)
    have hd := (norm_sub_norm_le (arr_weighted_Z μ J g a t Z)
      (arr_weighted_Z μ J g a t Z')).trans (hdiff t ht)
    linarith
  linarith

end ChaosF.Proofs
