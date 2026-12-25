module

public import ChaosF.MathlibImports

@[expose] public section

namespace ChaosF.Proofs

/-- A cubic bound for the cumulative weight gives a linear bound for the
inverse-square sum on a dyadic ball. -/
theorem arr_weighted_shell {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) {W B d : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B) (hd : 0 < d)
    (h : ∀ y ≥ d, ∑ i ∈ Finset.univ.filter (fun i => x i ≤ y), w i ≤ W * y ^ 3 + B)
    (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i => x i ≤ 2 ^ k * d), w i / (d + x i) ^ 2 ≤
      16 * W * (2 ^ k * d) + (3 - 2 / (4 : ℝ) ^ k) * B / d ^ 2 := by
  let S := fun r : ℝ => Finset.univ.filter (fun i => x i ≤ r)
  let f := fun i => w i / (d + x i) ^ 2
  have hden (a : ℝ) (ha : 0 < a) (V : Finset (Fin n)) (hV : ∀ i ∈ V, a ≤ d + x i) :
      (∑ i ∈ V, f i) ≤ (∑ i ∈ V, w i) / a ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi =>
      div_le_div_of_nonneg_left (hw i) (pow_pos ha _) (pow_le_pow_left₀ ha.le (hV i hi) _)
  change ∑ i ∈ S (2 ^ k * d), f i ≤ _
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc
      _ ≤ (∑ i ∈ S d, w i) / d ^ 2 := hden d hd _ (fun i _ => le_add_of_nonneg_right (hx i))
      _ ≤ (W * d ^ 3 + B) / d ^ 2 := div_le_div_of_nonneg_right (h d le_rfl) (sq_nonneg d)
      _ = W * d + B / d ^ 2 := by
        field_simp [hd.ne']
      _ ≤ _ := by
        rw [show (3 : ℝ) - 2 = 1 by norm_num, one_mul]
        linarith [mul_nonneg hW hd.le]
  | succ k ih =>
    let r := (2 : ℝ) ^ k * d
    have hrge : d ≤ r := by
      have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      simpa only [r, one_mul] using mul_le_mul_of_nonneg_right hpow hd.le
    have hr : 0 < r := hd.trans_le hrge
    have hr₂ : (2 : ℝ) ^ (k + 1) * d = 2 * r := by
      dsimp [r]
      rw [pow_succ]
      ring
    have hsub : S r ⊆ S (2 * r) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'.trans (by linarith [hr.le])⟩
    have hV (i) (hi : i ∈ S (2 * r) \ S r) : r ≤ d + x i := by
      have hnot := (Finset.mem_sdiff.mp hi).2
      have hx' : r < x i := lt_of_not_ge fun hi' =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩)
      linarith
    have hAnn : (∑ i ∈ S (2 * r) \ S r, f i) ≤ 8 * W * r + B / r ^ 2 := calc
      _ ≤ (∑ i ∈ S (2 * r) \ S r, w i) / r ^ 2 := hden r hr _ hV
      _ ≤ (∑ i ∈ S (2 * r), w i) / r ^ 2 :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => hw i))
          (sq_nonneg r)
      _ ≤ (W * (2 * r) ^ 3 + B) / r ^ 2 :=
        div_le_div_of_nonneg_right (h _ (by linarith [hr.le])) (sq_nonneg r)
      _ = _ := by
        field_simp [hr.ne']
        ring
    have hrsq : r ^ 2 = (4 : ℝ) ^ k * d ^ 2 := by
      dsimp [r]
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
      norm_num
    have hgeom : (3 - 2 / (4 : ℝ) ^ (k + 1)) * B / d ^ 2 =
        (3 - 2 / (4 : ℝ) ^ k) * B / d ^ 2 + B / r ^ 2 + B / (2 * r ^ 2) := by
      rw [pow_succ, hrsq]
      field_simp [hd.ne', show (4 : ℝ) ^ k ≠ 0 by positivity]
      ring
    rw [hr₂, ← Finset.sum_sdiff (f := f) hsub, hgeom]
    have hi : ∑ i ∈ S r, f i ≤ 16 * W * r + (3 - 2 / (4 : ℝ) ^ k) * B / d ^ 2 := ih
    linarith [add_le_add hAnn hi, mul_nonneg hW hr.le, div_nonneg hB (by positivity : 0 ≤ 2 * r ^ 2)]

end ChaosF.Proofs
