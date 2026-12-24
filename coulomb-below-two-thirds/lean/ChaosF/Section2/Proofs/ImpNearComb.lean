module

public import ChaosF.Section2.Proofs.ImpWeight

/-! # Part F, Section 2: combinatorics of the omitted rows and dyadic sums (file ImpNearComb)

Helper prefix `in_`.  Pure finite-sum lemmas used with `RepulsiveChaos.omit_rows`: the number of rows `i` with a large
sum over the removed set is at most the size of the removed set (by symmetry), and the dyadic sums of the scales
`y_j = 2^j d / 4` are geometric. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- **Counting.** If every row `i` has `Σ_{j ∉ R₀, j ≠ i} U i j ≤ T`, then the rows `i ∉ R₀` with a large sum
over the removed set `R₀` number at most `|R₀|`. -/
lemma in_comb {N : ℕ} (U : Fin N → Fin N → ℝ) (hsym : ∀ i k, U i k = U k i) (hnn : ∀ i k, 0 ≤ U i k)
    (R₀ : Finset (Fin N)) {T : ℝ} (hT : 0 < T)
    (hom : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i ∧ j ∉ R₀), U i j ≤ T) :
    ((univ.filter (fun i => i ∉ R₀ ∧ T < ∑ k ∈ R₀, U i k)).card : ℝ) ≤ R₀.card := by
  set R₁ := univ.filter (fun i => i ∉ R₀ ∧ T < ∑ k ∈ R₀, U i k) with hR₁
  have hsub : R₁ ⊆ univ.filter (fun i => i ∉ R₀) := by
    intro i hi
    rw [hR₁, mem_filter] at hi
    rw [mem_filter]
    exact ⟨mem_univ _, hi.2.1⟩
  have h1 : (R₁.card : ℝ) * T ≤ ∑ i ∈ R₁, ∑ k ∈ R₀, U i k := by
    have := Finset.card_nsmul_le_sum R₁ (fun i => ∑ k ∈ R₀, U i k) T (fun i hi => by
      rw [hR₁, mem_filter] at hi
      exact hi.2.2.le)
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ i ∈ R₁, ∑ k ∈ R₀, U i k ≤ ∑ i ∈ univ.filter (fun i => i ∉ R₀), ∑ k ∈ R₀, U i k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Finset.sum_nonneg fun k _ => hnn i k)
  have h3 : ∑ i ∈ univ.filter (fun i => i ∉ R₀), ∑ k ∈ R₀, U i k =
      ∑ k ∈ R₀, ∑ i ∈ univ.filter (fun i => i ∉ R₀), U k i := by
    rw [Finset.sum_comm]
    simp only [hsym]
  have h4 : ∀ k ∈ R₀, ∑ i ∈ univ.filter (fun i => i ∉ R₀), U k i ≤ T := by
    intro k hk
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hnn k i)) (hom k)
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, ?_, hi.2⟩
    rintro rfl
    exact hk |> fun h => hi.2 h
  have h5 : ∑ k ∈ R₀, ∑ i ∈ univ.filter (fun i => i ∉ R₀), U k i ≤ R₀.card * T := by
    calc ∑ k ∈ R₀, ∑ i ∈ univ.filter (fun i => i ∉ R₀), U k i ≤ ∑ _k ∈ R₀, T :=
          Finset.sum_le_sum h4
      _ = R₀.card * T := by simp
  have h6 : (R₁.card : ℝ) * T ≤ R₀.card * T := by
    linarith [h1, h2, h3, h5]
  exact le_of_mul_le_mul_right h6 hT

/-- The sum of the dyadic radii: `Σ_{j ≤ J} 2^j d/4 ≤ 2^J d/2`. -/
lemma in_sum_y (d : ℝ) (hd : 0 ≤ d) (J : ℕ) :
    ∑ j ∈ range (J + 1), (2 : ℝ) ^ j * d / 4 ≤ 2 ^ J * d / 2 := by
  induction J with
  | zero => norm_num; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : (2 : ℝ) ^ (n + 1) * d / 4 = 2 ^ n * d / 2 := by ring
    rw [this, pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

/-- The geometric sum `Σ_{j ≤ J} (1/4)^j ≤ 4/3`. -/
lemma in_geom4 (J : ℕ) : ∑ j ∈ range (J + 1), ((1 : ℝ) / 4) ^ j ≤ 4 / 3 := by
  have h : ∀ J : ℕ, ∑ j ∈ range (J + 1), ((1 : ℝ) / 4) ^ j = 4 / 3 - 4 / 3 * ((1 : ℝ) / 4) ^ (J + 1) := by
    intro J
    induction J with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [h J]
  have : (0 : ℝ) ≤ 4 / 3 * ((1 : ℝ) / 4) ^ (J + 1) := by positivity
  linarith

/-- The reciprocal squared dyadic radii: `Σ_{j ≤ J} (y_j²)⁻¹ ≤ 22/d²`. -/
lemma in_sum_inv_sq (d : ℝ) (hd : 0 < d) (J : ℕ) :
    ∑ j ∈ range (J + 1), (((2 : ℝ) ^ j * d / 4) ^ 2)⁻¹ ≤ 22 / d ^ 2 := by
  have hterm : ∀ j : ℕ, (((2 : ℝ) ^ j * d / 4) ^ 2)⁻¹ = 16 / d ^ 2 * ((1 : ℝ) / 4) ^ j := by
    intro j
    have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [one_div_pow, ← h4]
    field_simp
    norm_num
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hg := in_geom4 J
  have hpos : (0 : ℝ) ≤ 16 / d ^ 2 := by positivity
  have h22 : 16 / d ^ 2 * (4 / 3) ≤ 22 / d ^ 2 := by
    have : 16 / d ^ 2 * (4 / 3) = (64 / 3) / d ^ 2 := by ring
    rw [this]
    gcongr
    norm_num
  calc 16 / d ^ 2 * ∑ j ∈ range (J + 1), ((1 : ℝ) / 4) ^ j ≤ 16 / d ^ 2 * (4 / 3) :=
        mul_le_mul_of_nonneg_left hg hpos
    _ ≤ 22 / d ^ 2 := h22

end ChaosF.Proofs
