module

public import ChaosF.Section2.Proofs.ExtInst

/-! # Part F, Section 2: sum of squares of the exterior rows (nodes F-S, file ExtSquare)

Helper prefix `xt_`.  Colouring identity S1: over colourings `c : Fin N → Bool` the pair indicator
`1(c i = true) 1(c k = false)` has average `1/4` for `i ≠ k`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- Counting: `∑_c 1(c i ∧ ¬c k) = 2^(N-2)` for `i ≠ k`. -/
lemma xt_count (N : ℕ) (i k : Fin N) (hik : i ≠ k) :
    ∑ c : Fin N → Bool, (if c i = true ∧ c k = false then (1 : ℝ) else 0) = 2 ^ (N - 2) := by
  set φ : Fin N → Bool → ℝ := fun j b =>
    if j = i then (if b = true then 1 else 0)
    else if j = k then (if b = false then 1 else 0) else 1 with hφ
  have hki : k ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hik.symm, Finset.mem_univ k⟩
  have hprod : ∀ c : Fin N → Bool,
      (if c i = true ∧ c k = false then (1 : ℝ) else 0) = ∏ j, φ j (c j) := by
    intro c
    rw [← Finset.mul_prod_erase Finset.univ (fun j => φ j (c j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun j => φ j (c j)) hki]
    have hrest : ∏ j ∈ (Finset.univ.erase i).erase k, φ j (c j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      have hji : j ≠ i := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hj)).1
      simp [hφ, hji, hjk]
    rw [hrest, mul_one]
    by_cases h1 : c i = true <;> by_cases h2 : c k = false <;> simp [hφ, h1, h2, hik, hik.symm]
  have hsum : ∑ c : Fin N → Bool, ∏ j, φ j (c j) = ∏ j, ∑ b : Bool, φ j b := by
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool))
      (fun j b => φ j b)
    simp only [Fintype.piFinset_univ] at h
    exact h.symm
  have hw : ∀ j, ∑ b : Bool, φ j b = if j = i ∨ j = k then 1 else 2 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [hφ]
    · by_cases hjk : j = k
      · subst hjk
        simp [hφ, hji]
      · simp [hφ, hji, hjk]
  rw [Finset.sum_congr rfl (fun c _ => hprod c), hsum]
  simp only [hw]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hki]
  have hrest : ∏ j ∈ (Finset.univ.erase i).erase k, (if j = i ∨ j = k then (1 : ℝ) else 2) =
      2 ^ (N - 2) := by
    rw [Finset.prod_congr rfl (fun j hj => ?_)]
    · rw [Finset.prod_const]
      congr 1
      rw [Finset.card_erase_of_mem hki, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      omega
    · have hji : j ≠ i := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hj)).1
      have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
      simp [hji, hjk]
  rw [hrest]
  simp [hik, hik.symm]

/-- S1a: the row over `S.erase i` is four times the colour average of
`1(c i) ∑_{k ∈ S, c k = false} u i k`. -/
lemma xt_colour_row {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin N)) (u : Fin N → Fin N → ℝ) (i : Fin N) :
    ∑ k ∈ S.erase i, u i k =
      4 * (((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
        (if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k else 0)) := by
  have hinner : ∀ c : Fin N → Bool,
      (if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k else 0) =
        ∑ k ∈ S, (if c i = true ∧ c k = false then u i k else 0) := by
    intro c
    by_cases hc : c i = true
    · simp [hc, Finset.sum_filter]
    · simp [hc]
  have hkey : ∀ k ∈ S, ∑ c : Fin N → Bool, (if c i = true ∧ c k = false then u i k else 0) =
      (if k = i then 0 else (2 : ℝ) ^ (N - 2)) * u i k := by
    intro k _
    by_cases hki : k = i
    · subst hki
      simp
    · have hc := xt_count N i k (Ne.symm hki)
      have : ∑ c : Fin N → Bool, (if c i = true ∧ c k = false then u i k else 0) =
          (∑ c : Fin N → Bool, (if c i = true ∧ c k = false then (1 : ℝ) else 0)) * u i k := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : c i = true ∧ c k = false <;> simp [h]
      rw [this, hc, if_neg hki]
  have hpow : (2 : ℝ) ^ N = 4 * 2 ^ (N - 2) := by
    rw [← show (2 : ℝ) ^ 2 * 2 ^ (N - 2) = 2 ^ N from by
      rw [← pow_add]; congr 1; omega]
    norm_num
  have hLHS : ∑ k ∈ S.erase i, u i k = ∑ k ∈ S, (if k = i then 0 else u i k) := by
    rw [← Finset.sum_erase (a := i) S (f := fun k => if k = i then (0 : ℝ) else u i k) (by simp)]
    apply Finset.sum_congr rfl
    intro k hk
    simp [(Finset.mem_erase.1 hk).1]
  have hR2 : ∑ c : Fin N → Bool, (if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k
      else 0) = ∑ k ∈ S, ∑ c : Fin N → Bool, (if c i = true ∧ c k = false then u i k else 0) := by
    simp only [hinner]
    exact Finset.sum_comm
  rw [hLHS, hR2]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hkey k hk]
  by_cases hki : k = i
  · simp [hki]
  · simp only [hki, if_false]
    rw [hpow]
    field_simp

/-- Jensen for the uniform average over a finite type. -/
lemma xt_jensen {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    (((Fintype.card ι : ℝ))⁻¹ * ∑ c, g c) ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ c, g c ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) g (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at h
  have h' : (∑ c, g c) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ c, g c ^ 2 := by
    rw [mul_comm]
    exact h
  calc (((Fintype.card ι : ℝ))⁻¹ * ∑ c, g c) ^ 2
      = ((Fintype.card ι : ℝ))⁻¹ ^ 2 * (∑ c, g c) ^ 2 := by ring
    _ ≤ ((Fintype.card ι : ℝ))⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ c, g c ^ 2) :=
        mul_le_mul_of_nonneg_left h' (sq_nonneg _)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ c, g c ^ 2 := by
        field_simp

/-- S1b: Jensen over the colourings: `∑_i row_i² ≤ 16 · avg_c ∑_{i : c i} (∑_{k, ¬c k} u i k)²`. -/
lemma xt_colour_sq {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin N)) (u : Fin N → Fin N → ℝ) :
    ∑ i, (∑ k ∈ S.erase i, u i k) ^ 2 ≤
      16 * ((2 : ℝ) ^ N)⁻¹ * ∑ i, ∑ c : Fin N → Bool,
        (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0) := by
  have hcard : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hrow : ∀ i : Fin N, (∑ k ∈ S.erase i, u i k) ^ 2 ≤
      16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
        (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0) := by
    intro i
    rw [xt_colour_row hN S u i]
    have hj := xt_jensen (fun c : Fin N → Bool =>
      if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k else 0)
    rw [hcard] at hj
    have hsq : ∀ c : Fin N → Bool,
        (if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k else 0) ^ 2 =
          if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0 := by
      intro c
      split_ifs <;> simp
    simp only [hsq] at hj
    calc (4 * (((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          (if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k else 0))) ^ 2
        = 16 * ((((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          (if c i = true then ∑ k ∈ S.filter (fun k => c k = false), u i k else 0))) ^ 2 := by
          ring
      _ ≤ 16 * (((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0)) :=
          mul_le_mul_of_nonneg_left hj (by norm_num)
      _ = 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0) := by
          ring
  calc ∑ i, (∑ k ∈ S.erase i, u i k) ^ 2
      ≤ ∑ i : Fin N, 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
          (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ i, ∑ c : Fin N → Bool,
          (if c i = true then (∑ k ∈ S.filter (fun k => c k = false), u i k) ^ 2 else 0) := by
        rw [Finset.mul_sum]

end ChaosF.Proofs
