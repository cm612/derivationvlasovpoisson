module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs

/-!
# Helpers for `fixedCore_origGood` (node B.2.1 (a))

* `fixedCoreOrig_occ_trivial`: `eq:occ` holds with the trivial constant `C₂ = N/log 2` for every
  configuration (`N ≥ 2`), used to apply `velocityChange_exists` (ii) along a trajectory;
* `fixedCoreOrig_good_set`: three exceptional sets of measure `≤ b_k` give a good set `G` whose
  complement in `eq:occ` has measure `≤ b₁ + b₂ + b₃`.

This module realises no numbered statement of the paper.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- `eq:occ` holds with `C₂ = N / log 2` for every configuration, `N ≥ 2`. -/
theorem fixedCoreOrig_occ_trivial (β C₁ : ℝ) {N : ℕ} (hN : 2 ≤ N) (Z : Config N) :
    OccupationCondition β C₁ ((N : ℝ) / Real.log 2) Z := by
  intro x v r _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hη : 0 ≤ etaScale β N := by
    unfold etaScale; exact Real.rpow_nonneg (by unfold cutoffScale; positivity) _
  have hr : 0 ≤ r := le_trans (by unfold lScale; positivity) ‹lScale N ^ (-5 : ℝ) ≤ r›
  have hcard : ((((Finset.univ : Finset (Fin N)).filter
        (fun i => ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - v‖ < r)).card : ℕ) : ℝ) ≤ N := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin N))
      (fun i => ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - v‖ < r)
    simpa using (by exact_mod_cast this : ((_ : ℕ) : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
  refine hcard.trans ?_
  have hX : 0 ≤ (N : ℝ) * etaScale β N ^ 3 * r ^ 3 := by positivity
  have hge : Real.log 2 ≤ Real.log N + N * etaScale β N ^ 3 * r ^ 3 := by linarith
  calc (N : ℝ) = (N : ℝ) / Real.log 2 * Real.log 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hge (by positivity)

/-- Three exceptional sets `{Occ ∧ ¬ P_k}` of measure `≤ b_k` are avoided by a set `G` with
`μ({Occ} \ G) ≤ b₁ + b₂ + b₃` and `P₁ ∧ P₂ ∧ P₃` on `G ∩ {Occ}`. -/
theorem fixedCoreOrig_good_set {X : Type*} {m : MeasurableSpace X} (μ : Measure X)
    {Occ P₁ P₂ P₃ : X → Prop} {b₁ b₂ b₃ : ENNReal}
    (h₁ : μ {Z | Occ Z ∧ ¬ P₁ Z} ≤ b₁) (h₂ : μ {Z | Occ Z ∧ ¬ P₂ Z} ≤ b₂)
    (h₃ : μ {Z | Occ Z ∧ ¬ P₃ Z} ≤ b₃) :
    ∃ G : Set X, μ ({Z | Occ Z} \ G) ≤ b₁ + b₂ + b₃ ∧
      ∀ Z ∈ G, Occ Z → P₁ Z ∧ P₂ Z ∧ P₃ Z := by
  refine ⟨({Z | Occ Z ∧ ¬ P₁ Z} ∪ {Z | Occ Z ∧ ¬ P₂ Z} ∪ {Z | Occ Z ∧ ¬ P₃ Z})ᶜ, ?_, ?_⟩
  · refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃))
    intro Z hZ
    simp only [mem_sdiff, mem_ofPred_eq, mem_compl_iff, not_not] at hZ
    exact hZ.2
  · intro Z hZ hocc
    simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_and, not_not] at hZ
    exact ⟨hZ.1.1 hocc, hZ.1.2 hocc, hZ.2 hocc⟩

end CoulombCutoff
