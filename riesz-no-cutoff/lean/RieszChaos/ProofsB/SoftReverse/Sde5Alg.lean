module

public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel
public import RieszChaos.ProofsB.SoftReverse.SdeDefs

/-! # Finite-sum algebra for the error functional (prefix `sde5_`, item P4)

Pure combinatorics: the sum of `m(z_i,z_j,z_k)` over `j ≠ i`, `k ≠ i` splits into the distinct
triple sum (`indeA`), the diagonal `k = j`, and the count `N - 2` for the pair term `q`. -/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.E4Inc

/-- Sum over `univ.erase i` as a conditional sum over all indices. -/
lemma sde5_erase_sum {N : ℕ} (i : Fin N) (f : Fin N → ℝ) :
    ∑ j ∈ univ.erase i, f j = ∑ j, if j ≠ i then f j else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- Pointwise splitting of the `k ≠ i` condition at `k = j`. -/
lemma sde5_split_pointwise {N : ℕ} (m : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N)
    (hji : j ≠ i) :
    (if k ≠ i then m i j k else 0)
      = (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m i j k else 0)
        + (if k = j then m i j k else 0) := by
  by_cases hkj : k = j
  · subst hkj
    simp [hji, Ne.symm hji]
  · by_cases hki : k = i
    · subst hki
      simp [hji, hkj]
    · rw [if_pos hki, if_pos (⟨hji.symm, fun h => hkj h.symm, fun h => hki h.symm⟩ :
        i ≠ j ∧ j ≠ k ∧ i ≠ k), if_neg hkj, add_zero]

/-- Splitting of the `(j,k)` sum over `univ.erase i` into distinct triples and the diagonal. -/
lemma sde5_split_sum {N : ℕ} (m : Fin N → Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, m i j k
      = ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m i j k else 0)
        + ∑ i, ∑ j ∈ univ.erase i, m i j j := by
  simp only [sde5_erase_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hji : j = i
  · subst hji
    simp
  · rw [if_pos hji, if_pos hji]
    rw [Finset.sum_congr rfl (fun k _ => sde5_split_pointwise m i j k hji)]
    rw [Finset.sum_add_distrib]
    simp

/-- Counting: for `j ≠ k`, the number of `i` distinct from both is `N - 2`. -/
lemma sde5_count {N : ℕ} (j k : Fin N) (hjk : j ≠ k) :
    ∑ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) = (N : ℝ) - 2 := by
  have hpt : ∀ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0)
      = 1 - (if i = j then 1 else 0) - (if i = k then 1 else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [Ne.symm hjk, hjk]
    · by_cases hik : i = k
      · subst hik
        simp [hij, hjk]
      · simp [hij, hik, hjk]
  rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp
  ring

/-- Distinct-triple sum of a pair kernel `q(z_j,z_k)`. -/
lemma sde5_distinct_pair {N : ℕ} (q : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q j k else 0)
      = ((N : ℝ) - 2) * ∑ j, ∑ k, (if j ≠ k then q j k else 0) := by
  have h1 : ∀ j k : Fin N, (∑ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q j k else 0))
      = ((N : ℝ) - 2) * (if j ≠ k then q j k else 0) := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [if_pos hjk]
      have hpt : ∀ i : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q j k else 0)
          = (if i ≠ j ∧ j ≠ k ∧ i ≠ k then (1 : ℝ) else 0) * q j k := by
        intro i
        split_ifs <;> simp
      simp_rw [hpt]
      rw [← Finset.sum_mul, sde5_count j k hjk]
  have h2 : ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q j k else 0)
      = ∑ j, ∑ k, ∑ i, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q j k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact Finset.sum_comm
  rw [h2]
  simp_rw [h1]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]

/-- The `k ≠ i` triple sum of `m(z_i,z_j,z_k)` as distinct triples, diagonal and pair terms.
This is the algebraic core of P4 (the `indeA (m₀ - q)` part, the `(N-2)/N · indeT q` part and
the diagonal `k = j` part). -/
theorem sde5_A_split {N : ℕ} (m : Phase → Phase → Phase → ℝ) (q : Phase → Phase → ℝ)
    (z : Fin N → Phase) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, m (z i) (z j) (z k)
      = indeA (fun x y w => m x y w - q y w) N z
        + (((N : ℝ) - 2) * ((N : ℝ) ^ 2)⁻¹) *
          ∑ j, ∑ k, (if j ≠ k then q (z j) (z k) else 0)
        + ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, m (z i) (z j) (z j) := by
  have hp : ∀ i j k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (z i) (z j) (z k) - q (z j) (z k) else 0)
      = (if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (z i) (z j) (z k) else 0)
        - (if i ≠ j ∧ j ≠ k ∧ i ≠ k then q (z j) (z k) else 0) := by
    intro i j k
    split_ifs <;> ring
  unfold indeA
  simp only [hp, Finset.sum_sub_distrib]
  rw [sde5_split_sum (fun i j k => m (z i) (z j) (z k)), sde5_distinct_pair (fun j k => q (z j) (z k))]
  ring

/-- Centring of the off-diagonal pair sum by a constant. -/
lemma sde5_pair_const {N : ℕ} (hN : 1 ≤ N) (f : Fin N → Fin N → ℝ) (c : ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, (f i j - c)
      = ∑ i, ∑ j ∈ univ.erase i, f i j - (N : ℝ) * ((N : ℝ) - 1) * c := by
  have hcard : ∀ i : Fin N, ((univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    intro i
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hN]
    simp
  have h1 : ∀ i : Fin N, ∑ j ∈ univ.erase i, (f i j - c)
      = ∑ j ∈ univ.erase i, f i j - ((N : ℝ) - 1) * c := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard i]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- P4, algebraic form: the error functional in terms of the distinct-triple sum, the
pair-projection term `R = pairKernelAverage(TQ)` (with `indeT q = -R`) and the mean `Mh = -D`. -/
theorem sde5_P4_alg {N : ℕ} (hN : 1 ≤ N) (m : Phase → Phase → Phase → ℝ)
    (q : Phase → Phase → ℝ) (z : Fin N → Phase) (e : Phase → Phase → ℝ) (R D Mh : ℝ)
    (hT : indeT q N z = -R) (hM : Mh = -D) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, m (z i) (z j) (z k)
      - ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, e (z i) (z j) + R + D
      = indeA (fun x y w => m x y w - q y w) N z + (2 / (N : ℝ)) * R
        + ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, (m (z i) (z j) (z j) - Mh)
        + (1 / (N : ℝ)) * D
        - ((N : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, e (z i) (z j) := by
  have hA := sde5_A_split m q z
  have hS3 : ∑ j, ∑ k, (if j ≠ k then q (z j) (z k) else 0) = (N : ℝ) * indeT q N z := by
    unfold indeT
    have hN0 : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    field_simp
  have hPc := sde5_pair_const hN (fun i j => m (z i) (z j) (z j)) Mh
  rw [hA, hPc, hS3, hT, hM]
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp
  ring

end RieszChaos.ProofsB
