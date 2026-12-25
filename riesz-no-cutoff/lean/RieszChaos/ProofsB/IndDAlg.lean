module

public import RieszChaos.ProofsB.IndDDefs

@[expose] public section

/-!
# Finite-sum algebra of the residual of `eq:independent` (`IndDAlg`)

Pure algebra (no probability): for a family of continuous linear forms `G i j : Pos →L ℝ` on
the velocity directions, with `Δ_i = N⁻¹ Σ_{k≠i} K(x_i - x_k) - E(x_i)`, the force sum
`N⁻¹ Σ_{i≠j} G_ij(Δ_i)` splits into
`T0 + T1 + T2in + T2out` (TeX 882-943, step (1)-(3)):
* `T0 = -N⁻² Σ_{i≠j} G_ij(E x_i)`,
* `T1 = N⁻² Σ_{i≠j} G_ij(K(x_i - x_j) - E x_i)` (the term `k = j`),
* `T2in`, `T2out`: the sums over distinct triples with the inner and outer parts of
  `κ(x_i,x_k) = K(x_i - x_k) - E(x_i)`, where `K = K^in + K^out`, `E = E^in + E^out`.

Also `indd_pair_swap`: symmetry of the pair force turns `Σ_{i<j}(G_ij Δ_i + G_ji Δ_j)` into
`Σ_{i≠j} G_ij Δ_i`.
-/

open MeasureTheory Finset

namespace RieszChaos.ProofsB

open RieszChaos

/-- Symmetrisation of the ordered pair sum: `Σ_{i<j}(G_ij Δ_i + G_ji Δ_j) = Σ_{i≠j} G_ij Δ_i`. -/
lemma indd_pair_swap {N : ℕ} (G : Fin N → Fin N → Pos →L[ℝ] ℝ) (Δ : Fin N → Pos) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then G i j (Δ i) + G j i (Δ j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then G i j (Δ i) else 0) := by
  have h1 : ∑ i : Fin N, ∑ j : Fin N, (if i < j then G j i (Δ j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if j < i then G i j (Δ i) else 0) := Finset.sum_comm
  have h2 : ∀ i j : Fin N, (if i < j then G i j (Δ i) + G j i (Δ j) else 0) =
      (if i < j then G i j (Δ i) else 0) + (if i < j then G j i (Δ j) else 0) := by
    intro i j
    split_ifs <;> simp
  have h3 : ∀ i j : Fin N, (if i ≠ j then G i j (Δ i) else 0) =
      (if i < j then G i j (Δ i) else 0) + (if j < i then G i j (Δ i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  simp only [h2, h3, Finset.sum_add_distrib]
  rw [h1]

/-- Per-particle splitting of the inner average: `N⁻¹ Σ_{k≠i} K_ik - E_i` equals
`N⁻¹ Σ_{k≠i} (K_ik - E_i) - N⁻¹ E_i`. -/
lemma indd_delta_split {N : ℕ} (K E : Pos → Pos) (y : Fin N → Pos) (i : Fin N) :
    (N : ℝ)⁻¹ • (∑ k ∈ Finset.univ.erase i, K (y i - y k)) - E (y i) =
      (N : ℝ)⁻¹ • (∑ k ∈ Finset.univ.erase i, (K (y i - y k) - E (y i))) - (N : ℝ)⁻¹ • E (y i) := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℕ) ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fin.pos i))
    exact_mod_cast this
  have hcard : ((Finset.univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Fin.pos i), Nat.cast_one]
  have hinv : (N : ℝ)⁻¹ * (N : ℝ) = 1 := inv_mul_cancel₀ (by linarith)
  simp only [Finset.sum_sub_distrib, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ, hcard]
  linear_combination (norm := module) hinv • E (y i)

/-- Expansion of the inner average over `k ≠ i` as a sum over all `k` with an indicator. -/
lemma indd_erase_sum {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    ∑ k ∈ Finset.univ.erase i, f k = ∑ k : Fin N, if k ≠ i then f k else 0 := by
  rw [← Finset.filter_ne' Finset.univ i, Finset.sum_filter]

/-- **Algebra of the residual (TeX step (1)-(3)).** For `G i j` a continuous linear form on the
velocities, `Δ_i = N⁻¹ Σ_{k≠i} K(x_i - x_k) - E(x_i)`, with `K = K^in + K^out` and
`E = E^in + E^out` pointwise, the force sum `N⁻¹ Σ_{i≠j} G_ij(Δ_i)` equals
`-N⁻² Σ_{i≠j} G_ij(E x_i) + N⁻² Σ_{i≠j} G_ij(K(x_i-x_j) - E x_i)` (T0, T1) plus the two
distinct-triple sums with the inner and outer centred kernels (T2in, T2out). -/
lemma indd_alg {N : ℕ} (G : Fin N → Fin N → Pos →L[ℝ] ℝ) (x : Fin N → Pos)
    (K Kin Kout E Ein Eout : Pos → Pos)
    (hK : ∀ v, K v = Kin v + Kout v) (hE : ∀ v, E v = Ein v + Eout v) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then G i j ((N : ℝ)⁻¹ • (∑ k ∈ Finset.univ.erase i, K (x i - x k)) - E (x i))
          else 0)
      = -((N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then G i j (E (x i)) else 0))
        + (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            (if i ≠ j then G i j (K (x i - x j) - E (x i)) else 0)
        + (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (Kin (x i - x k) - Ein (x i)) else 0)
        + (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (Kout (x i - x k) - Eout (x i)) else 0) := by
  set c : ℝ := (N : ℝ)⁻¹ with hc
  -- step 1: the inner average splits into a centred sum and a mean term
  have hΔ : ∀ i j : Fin N,
      (if i ≠ j then G i j (c • (∑ k ∈ Finset.univ.erase i, K (x i - x k)) - E (x i)) else 0) =
        c * (if i ≠ j then ∑ k : Fin N, (if k ≠ i then G i j (K (x i - x k) - E (x i)) else 0)
          else 0) - c * (if i ≠ j then G i j (E (x i)) else 0) := by
    intro i j
    by_cases hij : i ≠ j
    · have hsplit := indd_delta_split K E x i
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
      rw [hsplit, map_sub, map_smul, map_smul, map_sum, indd_erase_sum, smul_eq_mul, smul_eq_mul]
    · simp [hij]
  -- step 2: the sum over `k ≠ i` splits into `k = j` and distinct triples
  have hP : ∀ i j : Fin N,
      (if i ≠ j then ∑ k : Fin N, (if k ≠ i then G i j (K (x i - x k) - E (x i)) else 0)
          else 0) =
        (if i ≠ j then G i j (K (x i - x j) - E (x i)) else 0) +
          ∑ k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (K (x i - x k) - E (x i)) else 0) := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, true_and]
      have hk : ∀ k : Fin N, (if k ≠ i then G i j (K (x i - x k) - E (x i)) else 0) =
          (if j = k then G i j (K (x i - x k) - E (x i)) else 0) +
            (if j ≠ k ∧ i ≠ k then G i j (K (x i - x k) - E (x i)) else 0) := by
        intro k
        by_cases h1 : j = k <;> by_cases h2 : i = k <;> simp_all [Ne.symm]
      rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib, Finset.sum_ite_eq]
      simp
    · simp [hij]
  -- step 3: split `K - E` into inner and outer parts
  have hκ : ∀ i j k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (K (x i - x k) - E (x i)) else 0) =
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (Kin (x i - x k) - Ein (x i)) else 0) +
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (Kout (x i - x k) - Eout (x i)) else 0) := by
    intro i j k
    by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k
    · rw [if_pos h, if_pos h, if_pos h, ← map_add, hK (x i - x k), hE (x i)]
      congr 1
      abel
    · simp [h]
  have hXsum : (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then
        ∑ k : Fin N, (if k ≠ i then G i j (K (x i - x k) - E (x i)) else 0) else 0)) =
      (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then G i j (K (x i - x j) - E (x i)) else 0)) +
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (K (x i - x k) - E (x i)) else 0) := by
    simp only [hP, Finset.sum_add_distrib]
  have hTot : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (K (x i - x k) - E (x i)) else 0)) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (Kin (x i - x k) - Ein (x i)) else 0)) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ j ≠ k ∧ i ≠ k then G i j (Kout (x i - x k) - Eout (x i)) else 0)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    exact hκ i j k
  have hY : ∀ i j : Fin N, True := fun _ _ => trivial
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hΔ i j))]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hXsum, hTot]
  ring

end RieszChaos.ProofsB
