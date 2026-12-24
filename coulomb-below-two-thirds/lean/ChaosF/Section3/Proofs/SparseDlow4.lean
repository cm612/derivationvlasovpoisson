module

public import ChaosF.Section3.Proofs.SparseDlow3

/-! # Part F, Section 3: auxiliary bounds for `sd_low` (budgets nonnegative, marks, sizes) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The local budget `a_c` is nonnegative. -/
lemma sd_budget_nonneg (c₀ : ℝ) (ζ : ℝ → ℝ) {ε H V : ℝ} {A : Finset (Fin N)} (c : Phase)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) {t₂ : ℝ} (hε : 0 < ε) (hH : 0 ≤ H) (hV : 0 < V)
    (ht : 0 ≤ t₂) : 0 ≤ budget c₀ ζ ε A H 0 V c γ f 0 t₂ := by
  unfold budget budgetE budgetD
  have hB := budgetB_nonneg (ζ := ζ) (H := H) (c := c) (γ := γ) (f := f) (A := A) (V := V)
    hε hV ht
  have hE : 0 ≤ ∫ t in (0 : ℝ)..t₂, ∑ i ∈ near A H 0 t (bigRadius N V) c (γ t), ‖f t i‖ / V :=
    intervalIntegral.integral_nonneg ht fun t _ =>
      Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) hV.le
  have hD : 0 ≤ ∫ t in (0 : ℝ)..t₂, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      (i ∈ near A H 0 t (bigRadius N V) c (γ t) ∨ j ∈ near A H 0 t (bigRadius N V) c (γ t))),
      pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 :=
    intervalIntegral.integral_nonneg ht fun t _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (mul_nonneg (sd_pairF_nonneg ζ _ _ _ _)
          (le_min (add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hH)) hV.le)) (sq_nonneg _)
  have hc : (0 : ℝ) ≤ ((near A H 0 0 (bigRadius N V) c (γ 0)).card : ℝ) := Nat.cast_nonneg _
  have hexp : 0 ≤ Real.exp (-c₀ * logScale N ^ 2) := (Real.exp_pos _).le
  linarith

/-- The norm of a transported mark at time `t ∈ [0, 2]` is at most `3X/H`, for `‖z‖ ≤ X`, `H ≤ 1`. -/
lemma sd_mark_norm (H t X : ℝ) (hH : 0 < H) (hH1 : H ≤ 1) (hX : 0 ≤ X) (ht0 : 0 ≤ t) (ht : t ≤ 2)
    (z : Phase) (hz : ‖z‖ ≤ X) : ‖mark H 0 t z‖ ≤ 3 * X / H := by
  have h1 : ‖z.1‖ ≤ X := (norm_fst_le z).trans hz
  have h2 : ‖z.2‖ ≤ X := (norm_snd_le z).trans hz
  have hA : ‖z.1 - (t - 0) • z.2‖ ≤ 3 * X := by
    have := norm_sub_le z.1 ((t - 0) • z.2)
    rw [norm_smul, sub_zero, Real.norm_of_nonneg ht0] at *
    nlinarith [norm_nonneg z.2]
  have hHi : ‖H⁻¹ • (z.1 - (t - 0) • z.2)‖ ≤ 3 * X / H := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hH.le), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hA (inv_nonneg.2 hH.le)
  unfold mark
  rw [Prod.norm_def]
  apply max_le hHi
  have : 3 * X / H ≥ X := by
    rw [ge_iff_le, le_div_iff₀ hH]; nlinarith
  exact h2.trans this

/-- The size `Rmax` is at most `N^{2(m+1)} W_r` once `3 C₁ ≤ N` (`k/p ≤ C₁`, `(W/W_r)² ≤ 1 + √p`). -/
lemma sd_Rmax_le (P : Params) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hN : 2 ≤ N) (hA : P.Admissible N c C₁ m)
    (hbig : 3 * C₁ ≤ (N : ℝ)) : P.Rmax N ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr := by
  obtain ⟨hp, hk, hε, hH, hWr, hW⟩ := hA.pos
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (N : ℝ) ^ P.ν * (N : ℝ) ^ (-P.ν) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  have hRmax : P.Rmax N = P.k * P.W ^ 2 / (P.p * P.Wr) := by
    rw [sn_Rmax, sn_R0 P N (by linarith) hp hWr,
      show (N : ℝ) ^ P.ν * ((N : ℝ) ^ (-P.ν) * P.k * P.W ^ 2 / (P.p * P.Wr)) =
        ((N : ℝ) ^ P.ν * (N : ℝ) ^ (-P.ν)) * (P.k * P.W ^ 2 / (P.p * P.Wr)) by ring, hN0, one_mul]
  have hkp : P.k ≤ C₁ * P.p := hA.k_p.1
  have hratio := hA.ratio
  have hsc : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith)
  have hsq : 0 ≤ Real.sqrt P.p := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt P.p ^ 2 = P.p := Real.sq_sqrt hp.le
  have hpY : P.p ≤ (N : ℝ) ^ m := by
    have := (hA.poly P.p (by simp)).2
    rwa [Real.rpow_natCast] at this
  have hY1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hNr
  have hC1 : 0 ≤ C₁ := by linarith [sn_C1_ge P N hA]
  set x := P.W / P.Wr with hx
  have hx0 : 0 ≤ x := div_nonneg hW.le hWr.le
  have hx3 : x ^ 3 ≤ Real.sqrt P.p := by
    have := mul_le_mul_of_nonneg_right hsc hsq
    nlinarith
  have hx2 : x ^ 2 ≤ 1 + Real.sqrt P.p := by
    nlinarith [mul_nonneg hx0 (sq_nonneg (x - 2 / 3)), sq_nonneg (x - 2 / 3)]
  have hsqp : Real.sqrt P.p ≤ 1 + P.p := by nlinarith [sq_nonneg (Real.sqrt P.p - 1)]
  have hx2' : x ^ 2 ≤ 3 * (N : ℝ) ^ m := by nlinarith
  have hRx : P.Rmax N = (P.k / P.p) * x ^ 2 * P.Wr := by
    rw [hRmax, hx]; field_simp
  have hkp' : P.k / P.p ≤ C₁ := by rw [div_le_iff₀ hp]; linarith
  have hkp0 : 0 ≤ P.k / P.p := by positivity
  calc P.Rmax N = (P.k / P.p) * x ^ 2 * P.Wr := hRx
    _ ≤ C₁ * (3 * (N : ℝ) ^ m) * P.Wr :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkp' hx2' (sq_nonneg x) hC1) hWr.le
    _ ≤ (N : ℝ) * (N : ℝ) ^ m * P.Wr :=
        mul_le_mul_of_nonneg_right (by nlinarith) hWr.le
    _ = (N : ℝ) ^ (m + 1) * P.Wr := by ring
    _ ≤ (N : ℝ) ^ (2 * (m + 1)) * P.Wr :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hNr (by omega)) hWr.le

end ChaosF.Proofs
