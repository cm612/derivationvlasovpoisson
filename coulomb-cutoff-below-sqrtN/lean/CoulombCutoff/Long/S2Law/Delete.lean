module

public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.DeleteAux
public import CoulombCutoff.Short.S3Product.Omit

/-!
# Lemma 12 of rev3: omission of labels (`lem:delete`)

Realises Lemma 12 of rev3 ("Omission of labels", `lem:delete`, L876-901; node B.2.7): suppose
`0 ≤ H ≤ 1` and `N sup_z ∫ H(z,z') dμ(z') ≾ 1`. For fixed `θ > 0` and `P_* ≥ N^θ`, outside a set
of probability at most `e^{-c_θ P_* log N}` one can omit `O(P_*)` indices so that the sum over
the remaining indices is at most `N^θ` at any sampled centre. For symmetric `H` each remaining
centre also has full sum at most `N^θ`. Self-interactions are omitted. This generalises rev4
Lemma 4 (`OmitStatement`, A.S3.8: threshold `D₀ = N^{1/200}`, `P_* = p`).

Lean form (D8, Q38): the retained set is the explicit function of the configuration of Stage A,
`(omitGreedy H (N^θ) Z)ᶜ` for general `H` and `omitGood H (N^θ) Z` for symmetric `H` (the latter
also drops the retained labels of full row sum above `N^θ`); its measurability is
`measurable_omitGreedy`. `H ≤ 2` is allowed (D8). "`≾ 1`" is the hypothesis
`N sup_z ∫ H ≤ C₁ N^{σ₀}` with `σ₀ = σ₀(θ) > 0` small, chosen first; the paper's hypothesis for
every `σ > 0` implies it. The constants `c_θ`, `C` (the `O(P_*)`) depend on `θ` only; the
threshold `N₀` depends on `θ` and `C₁`; all are uniform in `μ`, `H`, `P_*`.
Differs from the paper: `omitGreedy`'s order of removal is fixed (as in Stage A); the event is
an outer measure (D3); `N ≥ N₀` ("large").

Main declarations: `delete_lemma`, `delete_lemma_symmetric`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 12 of rev3** (`lem:delete`, L876-901; B.2.7), general `H`: omit the `O(P_*)` labels
`omitGreedy H (N^θ) Z`; every remaining row sum, at every centre (omitted or not, diagonal
excluded), is at most `N^θ`. -/
theorem delete_lemma :
    ∀ θ : ℝ, 0 < θ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ c C : ℝ, 0 < c ∧ ∀ C₁ : ℝ, ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      ∀ H : Phase → Phase → ℝ, Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀) →
      ∀ Pstar : ℝ, (N : ℝ) ^ θ ≤ Pstar →
        Measure.pi (fun _ : Fin N => μ)
            {Z | ¬ (((omitGreedy H ((N : ℝ) ^ θ) Z).card : ℝ) ≤ C * Pstar ∧
              ∀ i, ∑ j ∈ (omitGreedy H ((N : ℝ) ^ θ) Z)ᶜ.erase i, H (Z i) (Z j) ≤ (N : ℝ) ^ θ)} ≤
          ENNReal.ofReal (Real.exp (-(c * Pstar * Real.log N))) := by
  intro θ hθ
  obtain ⟨σ₀, hσ, c, C', hc, hleaf⟩ := delete_greedy_card_prob θ hθ
  obtain ⟨C0, hC0⟩ := delete_rows_le_of
  refine ⟨σ₀, hσ, c, C', hc, fun C₁ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hleaf C₁
  obtain ⟨N₂, _, hN₂⟩ := delete_log_le_sqrt hθ |C0|
  refine ⟨max (max N₁ N₂) 2, fun N hN μ hμ H hm hH hI P hP => ?_⟩
  have hn1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hn3 : 2 ≤ N := le_trans (le_max_right _ _) hN
  refine le_trans (measure_mono ?_) (hN₁ N hn1 μ hμ H hm hH hI P hP)
  intro Z hZ
  show C' * P < _
  by_contra hnot
  push Not at hnot
  refine hZ ⟨hnot, fun i => ?_⟩
  exact hC0 N hn3 H hH _ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hθ.le)
    (hN₂ N hn2) Z i

/-- **Lemma 12 of rev3**, symmetric `H` (L880-881, "for symmetric `H` each remaining centre also
has full sum at most `N^θ`"; B.2.7): with the retained set `omitGood H (N^θ) Z`, at most `C P_*`
labels are omitted, the remaining row sums at every centre are `≤ N^θ`, and every retained centre
has full row sum `≤ N^θ`. -/
theorem delete_lemma_symmetric :
    ∀ θ : ℝ, 0 < θ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ c C : ℝ, 0 < c ∧ ∀ C₁ : ℝ, ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      ∀ H : Phase → Phase → ℝ, Measurable (Function.uncurry H) → (∀ z z', H z z' = H z' z) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀) →
      ∀ Pstar : ℝ, (N : ℝ) ^ θ ≤ Pstar →
        Measure.pi (fun _ : Fin N => μ)
            {Z | ¬ ((((omitGood H ((N : ℝ) ^ θ) Z)ᶜ.card : ℕ) : ℝ) ≤ C * Pstar ∧
              (∀ i, ∑ j ∈ (omitGood H ((N : ℝ) ^ θ) Z).erase i, H (Z i) (Z j) ≤ (N : ℝ) ^ θ) ∧
              (∀ i ∈ omitGood H ((N : ℝ) ^ θ) Z,
                ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j) ≤ (N : ℝ) ^ θ))} ≤
          ENNReal.ofReal (Real.exp (-(c * Pstar * Real.log N))) := by
  intro θ hθ
  obtain ⟨σ₀, hσ, c, C', hc, hleaf⟩ := delete_greedy_card_prob θ hθ
  obtain ⟨C0, hC0⟩ := delete_rows_le_of
  obtain ⟨C1, hC1⟩ := delete_good_card_le_of
  refine ⟨σ₀, hσ, c, 2 * C', hc, fun C₂ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hleaf C₂
  obtain ⟨N₂, _, hN₂⟩ := delete_log_le_sqrt hθ (2 * |C0| + 2 * |C1|)
  refine ⟨max (max N₁ N₂) 2, fun N hN μ hμ H hm hsymm hH hI P hP => ?_⟩
  have hn1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hn3 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hD1 : 1 ≤ (N : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hθ.le
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hl := hN₂ N hn2
  have hl0 : |C0| * Real.log N ≤ Real.sqrt ((N : ℝ) ^ θ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hlogN0) hl
    nlinarith [abs_nonneg C0, abs_nonneg C1]
  have hl1 : 2 * |C1| * Real.log N ≤ Real.sqrt ((N : ℝ) ^ θ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hlogN0) hl
    nlinarith [abs_nonneg C0, abs_nonneg C1]
  refine le_trans (measure_mono ?_) (hN₁ N hn1 μ hμ H hm hH hI P hP)
  intro Z hZ
  show C' * P < _
  by_contra hnot
  push Not at hnot
  have hcard := hC1 N hn3 H hsymm hH _ hD1 hl1 Z
  refine hZ ⟨by linarith, fun i => ?_, fun i hi => ?_⟩
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (hH _ _).1))
      (hC0 N hn3 H hH _ hD1 hl0 Z i)
    intro j hj
    simp only [omitGood, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  · simp only [omitGood, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.2

end CoulombCutoff
