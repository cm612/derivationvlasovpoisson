module

public import RieszChaos.Proofs.BeStaticSum

/-!
# Finite-sum identity for the static error (FILE 3)

Pure algebra on arrays indexed by `Fin N`: the error decomposes into the centred pieces, the
constant `M`, and the `QT` sum, as used for the pointwise identity of `𝓔`.
-/

@[expose] public section

open Finset

namespace RieszChaos.Proofs

/-- `∑_{i≠j} c = N (N-1) c`. -/
theorem bs_pair_const_sum {N : ℕ} (c : ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then c else 0) = (N : ℝ) * ((N : ℝ) - 1) * c := by
  have hrow : ∀ i : Fin N, ∑ j : Fin N, (if i ≠ j then c else 0) = ((N : ℝ) - 1) * c := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin N => i ≠ j)).card = N - 1 := by
      have : Finset.univ.filter (fun j : Fin N => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; exact i.elim0
    · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by omega))]; simp
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The distinct triple sum of a sum of two arrays splits. -/
theorem bs_triple_add {N : ℕ} (f g : Fin N → Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k + g i j k else 0)
      = (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0))
        + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then g i j k else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The pair sum of a sum of two arrays splits. -/
theorem bs_pair_add {N : ℕ} (f g : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then f i j + g i j else 0)
      = (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then f i j else 0))
        + ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then g i j else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp


/-- Negation inside the off-diagonal double sum. -/
theorem bs_pair_neg {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then -F j k else 0)
      = -∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then F j k else 0) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The main finite-sum identity: the pair and triple sums of `𝓔` decompose into the centred
pieces, the constant `M`, and the off-diagonal `QT` and `HS` sums. -/
theorem bs_identity {N : ℕ} (hN : 2 ≤ N) (mS mB : Fin N → Fin N → ℝ)
    (hS3 hB3 : Fin N → Fin N → Fin N → ℝ) (HS2 HB2 QT2 : Fin N → Fin N → ℝ)
    (Ms Mb M : ℝ) (hMM : Ms + Mb = -M) (hHS : ∀ j k, HS2 j k + HB2 j k = -QT2 j k) :
    ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mS i j + mB i j else 0))
        + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hS3 i j k + hB3 i j k else 0))
      + M + (N : ℝ)⁻¹ * (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then QT2 j k else 0))
    = ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mS i j - Ms else 0))
      + ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mB i j - Mb else 0))
      + ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hS3 i j k else 0))
      + ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hB3 i j k - HB2 j k else 0))
      - ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) - 2) * (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HS2 j k else 0))
      + 2 * ((N : ℝ) ^ 2)⁻¹ * (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then QT2 j k else 0))
      + M / N := by
  have hNpos : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    intro h; rw [h] at this; norm_num at this
  -- pair sums
  have F1 : (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mS i j + mB i j else 0))
      = (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mS i j - Ms else 0))
        + (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mB i j - Mb else 0))
        + (N : ℝ) * ((N : ℝ) - 1) * (Ms + Mb) := by
    have h1 : (∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then mS i j + mB i j else 0))
        = ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then (mS i j - Ms) + (mB i j - Mb) + (Ms + Mb) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [h1, bs_pair_add (fun i j => (mS i j - Ms) + (mB i j - Mb)) (fun _ _ => Ms + Mb),
      bs_pair_add (fun i j => mS i j - Ms) (fun i j => mB i j - Mb), bs_pair_const_sum]
  -- triple sums
  have F2 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hS3 i j k + hB3 i j k else 0))
      = (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hS3 i j k else 0))
        + (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hB3 i j k - HB2 j k else 0))
        + ((N : ℝ) - 2) * (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HB2 j k else 0)) := by
    have h1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hB3 i j k else 0))
        = (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (if i ≠ j ∧ i ≠ k ∧ j ≠ k then hB3 i j k - HB2 j k else 0))
          + ((N : ℝ) - 2) * (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HB2 j k else 0)) := by
        rw [← bs_sum_distinct_fix HB2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    rw [bs_triple_add hS3 hB3, h1]
    ring
  -- off-diagonal identity for HB
  have F3 : (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HB2 j k else 0))
      = -(∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then QT2 j k else 0))
        - (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HS2 j k else 0)) := by
    have h1 : (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HB2 j k else 0))
        = ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then -QT2 j k - HS2 j k else 0) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · have := hHS j k; linarith
      · rfl
    rw [h1]
    have h2 : (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then -QT2 j k - HS2 j k else 0))
        = (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then -QT2 j k else 0))
          - (∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then HS2 j k else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [h2, bs_pair_neg]
  rw [F1, F2, F3, hMM]
  field_simp
  ring

end RieszChaos.Proofs
