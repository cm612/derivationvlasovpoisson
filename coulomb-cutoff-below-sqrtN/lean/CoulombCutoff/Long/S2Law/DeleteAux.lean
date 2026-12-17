module

public import CoulombCutoff.Short.S3Product.OmitRows
public import CoulombCutoff.Short.S3Product.OmitSum
public import CoulombCutoff.Setting.PhaseSpace

/-!
# Auxiliary lemmas for Lemma 12 of rev3 (`lem:delete`)

Support for `delete_lemma` and `delete_lemma_symmetric` (rev3 L876-901; node B.2.7): the
deterministic part of the proof, for the threshold `D₀ = N^θ` (the rev4 lemmas
`omit_rows_le`, `omit_good_card_le`, `omit_good_rows_le` are stated for `D₀ = N^{1/200}` only,
so their proofs are repeated with the hypothesis `2 |C| log N ≤ √D₀` kept abstract), and the
probabilistic leaf `delete_greedy_card_prob` (the greedy set has at most `C P_*` elements).

Differs from the paper: none; the leaf is the only unproved step.

Main declarations: `delete_log_le_sqrt`, `delete_rows_le_of`, `delete_good_card_le_of`,
`delete_good_rows_le_of`, `delete_greedy_card_prob`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `C log N ≤ √(N^θ)` for large `N`. -/
theorem delete_log_le_sqrt {θ : ℝ} (hθ : 0 < θ) (C : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * Real.log N ≤ Real.sqrt ((N : ℝ) ^ θ) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < θ / 2 by positivity))
  have hlo := (isLittleO_log_rpow_atTop (show (0:ℝ) < θ / 2 by positivity)).def
    (show 0 < 1 / (|C| + 1) by positivity)
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, ‖Real.log (n : ℝ)‖ ≤ 1 / (|C| + 1) * ‖(n : ℝ) ^ (θ / 2)‖ :=
    hlo.natCast_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h3
  refine ⟨max N₁ 1, le_max_right _ _, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hx := hN₁ N hN1
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN2)
  have hp : 0 ≤ (N : ℝ) ^ (θ / 2) := by positivity
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hp] at hx
  have hs : Real.sqrt ((N : ℝ) ^ θ) = (N : ℝ) ^ (θ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
  rw [hs]
  have h4 : (|C| + 1) * Real.log N ≤ (N : ℝ) ^ (θ / 2) := by
    have := mul_le_mul_of_nonneg_left hx (show 0 ≤ |C| + 1 by positivity)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  nlinarith [le_abs_self C, abs_nonneg C]

/-- Rows towards retained points: `∑_{j ∉ R, j ≠ i} H_ij ≤ D₀` once `|C| log N ≤ √D₀`. -/
theorem delete_rows_le_of : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ D : ℝ, 1 ≤ D → |C| * Real.log N ≤ Real.sqrt D →
      ∀ Z : Config N, ∀ i : Fin N, ∑ j ∈ (omitGreedy H D Z)ᶜ.erase i, H (Z i) (Z j) ≤ D := by
  obtain ⟨C, hC⟩ := omit_rows_le
  refine ⟨C, fun N hN2 H hH D hD1 hlog Z i => ?_⟩
  have hD0 : 0 < D := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hsqsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have h1 := hC N hN2 H hH D hD1 Z i
  rw [Finset.compl_eq_univ_sdiff]
  have h2 : C * Real.sqrt D * Real.log N ≤ |C| * Real.sqrt D * Real.log N := by
    apply mul_le_mul_of_nonneg_right _ hlogN0
    exact mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt0
  have h5 : Real.sqrt D * (|C| * Real.log N) ≤ Real.sqrt D * Real.sqrt D :=
    mul_le_mul_of_nonneg_left hlog hsqrt0
  nlinarith

/-- For symmetric `H`: `|𝒢ᶜ| ≤ 2 |R|` once `|C| log N ≤ √D₀ / 2` (`C` as in `delete_rows_le_of`
is replaced by that of `omit_rows_le`; the hypothesis is stated through `2 |C|`). -/
theorem delete_good_card_le_of : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ (H : Phase → Phase → ℝ),
    (∀ z z', H z z' = H z' z) → (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ D : ℝ, 1 ≤ D →
      2 * |C| * Real.log N ≤ Real.sqrt D → ∀ Z : Config N,
      (((omitGood H D Z)ᶜ.card : ℕ) : ℝ) ≤ 2 * (omitGreedy H D Z).card := by
  obtain ⟨C, hC⟩ := omit_rows_le
  refine ⟨C, fun N hN2 H hsymm hH D hD1 hlog Z => ?_⟩
  have hD0 : 0 < D := by linarith
  set R := omitGreedy H D Z with hR
  have hsqrt0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  have hsqsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrow : ∀ c : Fin N, ∑ j ∈ (Finset.univ \ R).erase c, H (Z c) (Z j) ≤ D / 2 := by
    intro c
    have h1 := hC N hN2 H hH D hD1 Z c
    have h2 : C * Real.sqrt D * Real.log N ≤ |C| * Real.sqrt D * Real.log N := by
      apply mul_le_mul_of_nonneg_right _ hlogN0
      exact mul_le_mul_of_nonneg_right (le_abs_self C) hsqrt0
    have h5 : Real.sqrt D * (2 * |C| * Real.log N) ≤ Real.sqrt D * Real.sqrt D :=
      mul_le_mul_of_nonneg_left hlog hsqrt0
    nlinarith
  set B := (Finset.univ \ R).filter (fun i => D < ∑ j ∈ Finset.univ.erase i, H (Z i) (Z j)) with hB
  have hsub : (omitGood H D Z)ᶜ ⊆ R ∪ B := by
    intro i hi
    simp only [omitGood, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and, not_le] at hi
    simp only [Finset.mem_union, hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases h : i ∈ R
    · exact Or.inl h
    · exact Or.inr ⟨h, hi h⟩
  have hBcard : B.card ≤ R.card := by
    have hbig : ∀ i ∈ B, D / 2 ≤ ∑ j ∈ R, H (Z i) (Z j) := by
      intro i hi
      simp only [hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      obtain ⟨hiR, hiD⟩ := hi
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
        (fun j => j ∈ R) (fun j => H (Z i) (Z j))
      have e1 : (Finset.univ.erase i).filter (fun j => j ∈ R) = R := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨fun hj => hiR (hj ▸ h), h⟩
      have e2 : (Finset.univ.erase i).filter (fun j => ¬ j ∈ R) = (Finset.univ \ R).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_sdiff, true_and]
      rw [e1, e2] at hsplit
      have := hrow i
      linarith
    have hsmall : ∀ j ∈ R, ∑ i ∈ B, H (Z j) (Z i) ≤ D / 2 := by
      intro j hj
      refine le_trans ?_ (hrow j)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        simp only [hB, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun h => hi.1 (h ▸ hj), hi.1⟩
      · intro i _ _; exact (hH _ _).1
    have h1 : (B.card : ℝ) * (D / 2) ≤ ∑ i ∈ B, ∑ j ∈ R, H (Z i) (Z j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hbig
    have h2 : ∑ i ∈ B, ∑ j ∈ R, H (Z i) (Z j) = ∑ j ∈ R, ∑ i ∈ B, H (Z j) (Z i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hsymm _ _
    have h3 : ∑ j ∈ R, ∑ i ∈ B, H (Z j) (Z i) ≤ (R.card : ℝ) * (D / 2) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hsmall
    have h4 : (B.card : ℝ) * (D / 2) ≤ (R.card : ℝ) * (D / 2) := by linarith
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    exact_mod_cast h5
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le R B)
  have h6 : ((omitGood H D Z)ᶜ.card : ℝ) ≤ R.card + B.card := by exact_mod_cast this
  have h7 : (B.card : ℝ) ≤ R.card := by exact_mod_cast hBcard
  linarith

/-- **Probabilistic leaf of Lemma 12** (rev3 L876-901; B.2.7), risk H.  For fixed `θ > 0`, the
greedy removal set has at most `C P_*` elements outside probability `e^{-c P_* log N}`, for
`P_* ≥ N^θ` and `N sup_z ∫ H ≤ C₁ N^{σ₀}`.

Informal proof: port of `omit_failure_prob_le` (rev4 A.S3.10-A.S3.12, `OmitSum`, `OmitUnion`,
`OmitBase`) from `D₀ = N^{1/200}`, `p = N^{7/50}` to `D₀ = N^θ`, `P_*`: if `|R| ≥ C P_*`, pick by
`exists_small_subfamily` a family of disjoint groups at levels `m_a` with total size in
`[P_*, P_* + max group size]`; `omit_union_bound` bounds the probability by
`N^{C₀ l} ∏ (e N π_a/k_a)^{k_a}` with `π_a = min(1, Λ/(N u_{m_a}))`, `Λ = C₁ N^{σ₀}`; with
`k_a ≥ √D₀ / 2 = N^{θ/2}/2` and `e N π_a / k_a ≤ N^{σ₀ + 1 - ...}` — this needs the analogue of
`omit_base_le`, `e N min(1, Λ/(N u))/k(u) ≤ D₀^{-1/3}`, valid once `σ₀ ≤ θ/12`; the product is
`≤ D₀^{-(1/3) ∑ k_a} ≤ e^{-c P_* log N}` and the number of level choices and `l ≤ P_*` is
absorbed since `N^{C₀ l} ≤ e^{C₀ P_* log N}` is beaten by choosing `C` large. -/
theorem delete_greedy_card_prob :
    ∀ θ : ℝ, 0 < θ → ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ c C : ℝ, 0 < c ∧ ∀ C₁ : ℝ, ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      ∀ H : Phase → Phase → ℝ, Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ C₁ * (N : ℝ) ^ σ₀) →
      ∀ Pstar : ℝ, (N : ℝ) ^ θ ≤ Pstar →
        Measure.pi (fun _ : Fin N => μ)
            {Z | C * Pstar < ((omitGreedy H ((N : ℝ) ^ θ) Z).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c * Pstar * Real.log N))) := by
  sorry

end CoulombCutoff
