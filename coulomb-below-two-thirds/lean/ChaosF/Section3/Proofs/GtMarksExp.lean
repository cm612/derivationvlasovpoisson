module

public import ChaosF.Section3.Proofs.GtAll

/-! # Part F, Section 3: exponent bounds for the launch-mark counts (`gg_marks`, part 2)

All scales of the table are explicit powers of `N` with exponents in `[-1, 1]`, except the constant
`C₁` in `k ≤ C₁ p`. We record the polynomial bounds needed for the grid of centres: the sizes
`V = 2^l W_r` with `l ≤ C₁N²`, the height `H_V ≥ 1/((2C₁+2)N³)`, the slabs `n ≤ 3(2C₁+2)N³`,
and the radius `‖mark‖ ≤ 17 D N²` of the marks of the live labels. -/

@[expose] public section

open MeasureTheory Set Classical

namespace ChaosF.Proofs

open ChaosF S3

/-- `N^e ≤ 1` for `e ≤ 0`. -/
lemma gmk_sc_le_one (e : ℝ) (he : e ≤ 0) (N : ℕ) (hN : 1 ≤ N) : sc e N ≤ 1 := by
  unfold sc
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) he

/-- `N^e ≥ 1/N` for `e ≥ -1`. -/
lemma gmk_sc_ge (e : ℝ) (he : -1 ≤ e) (N : ℕ) (hN : 1 ≤ N) : 1 / (N : ℝ) ≤ sc e N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sc
  rw [one_div]
  calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ (N : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hN1 he

/-- The exponents of the table used here. -/
lemma gmk_exps : -1 ≤ eH ∧ eH ≤ 0 ∧ -1 ≤ eWr ∧ eWr ≤ 0 ∧ -1 ≤ eW ∧ eW ≤ 0 ∧
    0 ≤ 100315 * eta ∧ 100315 * eta ≤ 1 ∧ 0 ≤ 6 * eta ∧ 6 * eta ≤ 1 := by
  unfold eH eWr eW eta
  norm_num

/-- The basic size bounds of the scales. -/
lemma gmk_basic (N : ℕ) (hN : 2 ≤ N) :
    1 / (N : ℝ) ≤ sc eH N ∧ sc eH N ≤ 1 ∧ 1 / (N : ℝ) ≤ sc eWr N ∧ sc eWr N ≤ 1 ∧
      1 / (N : ℝ) ≤ sc eW N ∧ sc eW N ≤ 1 ∧ 1 ≤ likelihoodScale N ∧ likelihoodScale N ≤ N ∧
      1 ≤ (N : ℝ) ^ (6 * eta) ∧ (N : ℝ) ^ (6 * eta) ≤ N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := gmk_exps
  have hN1 : 1 ≤ N := by omega
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hpow1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (N : ℝ) ^ x ≤ (N : ℝ) ^ (1 : ℝ) :=
    fun x _ hx => Real.rpow_le_rpow_of_exponent_le hN1' hx
  refine ⟨gmk_sc_ge _ h1 N hN1, gmk_sc_le_one _ h2 N hN1, gmk_sc_ge _ h3 N hN1,
    gmk_sc_le_one _ h4 N hN1, gmk_sc_ge _ h5 N hN1, gmk_sc_le_one _ h6 N hN1, ?_, ?_, ?_, ?_⟩
  · exact Real.one_le_rpow hN1' h7
  · have := hpow1 _ h7 h8
    rwa [Real.rpow_one] at this
  · exact Real.one_le_rpow hN1' h9
  · have := hpow1 _ h9 h10
    rwa [Real.rpow_one] at this

/-- The squared Rmax identity: `R_max = k W² / (p W_r)`. -/
lemma gmk_Rmax (β : ℝ) (N : ℕ) (k : ℝ) (hN : 1 ≤ N) :
    (params β N k).Rmax N = k * (sc eW N) ^ 2 / (likelihoodScale N * sc eWr N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < (N : ℝ) ^ (6 * eta) := Real.rpow_pos_of_pos hN0 _
  have hp : 0 < likelihoodScale N := Real.rpow_pos_of_pos hN0 _
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hN0 _
  have hsq : Real.sqrt (likelihoodScale N) ^ 2 = likelihoodScale N := Real.sq_sqrt hp.le
  have hneg : (N : ℝ) ^ (-(6 * eta)) = ((N : ℝ) ^ (6 * eta))⁻¹ := Real.rpow_neg hN0.le _
  have hsqrt : 0 < Real.sqrt (likelihoodScale N) := Real.sqrt_pos.2 hp
  unfold Sparse.Params.Rmax Sparse.Params.R0 Sparse.Params.sup params
  simp only
  rw [hneg]
  unfold sc
  rw [div_pow, mul_pow, hsq]
  field_simp

/-- `R_max ≤ C₁ N`. -/
lemma gmk_Rmax_le (β : ℝ) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (N : ℕ) (hN : 2 ≤ N) (k : ℝ)
    (hk1 : likelihoodScale N ≤ k) (hk2 : k ≤ C₁ * likelihoodScale N) :
    (params β N k).Rmax N ≤ C₁ * N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -⟩ := gmk_basic N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < likelihoodScale N := by linarith
  have hWr : 0 < sc eWr N := lt_of_lt_of_le (by positivity) h3
  rw [gmk_Rmax β N k (by omega), div_le_iff₀ (mul_pos hp hWr)]
  have hW0 : 0 ≤ sc eW N := by
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  have hW2 : (sc eW N) ^ 2 ≤ 1 := pow_le_one₀ hW0 h6
  have hk0 : 0 ≤ k := by linarith
  have hNW : 1 ≤ (N : ℝ) * sc eWr N := by
    have := mul_le_mul_of_nonneg_left h3 hN0.le
    rwa [mul_one_div_cancel hN0.ne'] at this
  have hA : k * (sc eW N) ^ 2 ≤ k := mul_le_of_le_one_right hk0 hW2
  have hC0 : 0 ≤ C₁ * likelihoodScale N := mul_nonneg (by linarith) hp.le
  have hB : C₁ * likelihoodScale N ≤ C₁ * N * (likelihoodScale N * sc eWr N) := by
    have e : C₁ * N * (likelihoodScale N * sc eWr N) = (C₁ * likelihoodScale N) * ((N : ℝ) * sc eWr N) := by
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hNW hC0]
  linarith

/-- The sizes: `V = 2^l W_r` with `l ≤ C₁ N² + 1` and `V ≤ 2 C₁ N + 1`. -/
lemma gmk_size (β : ℝ) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (N : ℕ) (hN : 2 ≤ N) (k : ℝ)
    (hk1 : likelihoodScale N ≤ k) (hk2 : k ≤ C₁ * likelihoodScale N) (V : ℝ)
    (hV : (params β N k).IsSize N V) :
    ∃ l : ℕ, V = 2 ^ l * sc eWr N ∧ (l : ℝ) ≤ C₁ * (N : ℝ) ^ 2 + 1 ∧ V ≤ 2 * C₁ * N + 1 := by
  obtain ⟨h1, h2, h3, h4, -, -, -, -, -, -⟩ := gmk_basic N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hWr : 0 < sc eWr N := lt_of_lt_of_le (by positivity) h3
  have hRm := gmk_Rmax_le β C₁ hC₁ N hN k hk1 hk2
  obtain ⟨l, hl, hcase⟩ := hV
  have hl' : V = 2 ^ l * sc eWr N := hl
  have hC0 : 0 ≤ C₁ * (N : ℝ) ^ 2 := by positivity
  have hCN : 0 ≤ C₁ * (N : ℝ) := by positivity
  cases l with
  | zero =>
    refine ⟨0, by simpa using hl', ?_, ?_⟩
    · simp only [Nat.cast_zero]; linarith
    · simp only [pow_zero, one_mul] at hl'
      rw [hl']
      linarith
  | succ m =>
    have hm : (2 : ℝ) ^ m * sc eWr N < (params β N k).Rmax N := by
      rcases hcase with h | h
      · exact absurd h (by omega)
      · have h' := h
        simp only [Nat.add_sub_cancel] at h'
        exact h'
    have hpow : (2 : ℝ) ^ m ≤ C₁ * (N : ℝ) ^ 2 := by
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      have e1 : (2 : ℝ) ^ m * (1 / (N : ℝ)) ≤ (2 : ℝ) ^ m * sc eWr N :=
        mul_le_mul_of_nonneg_left h3 h2m.le
      have e2 : (2 : ℝ) ^ m * (1 / (N : ℝ)) * N = (2 : ℝ) ^ m := by
        field_simp
      have e3 : (2 : ℝ) ^ m * sc eWr N ≤ C₁ * N := by linarith
      have e4 := mul_le_mul_of_nonneg_right e1 hN0.le
      nlinarith
    have hmlt : (m : ℝ) < 2 ^ m := by
      exact_mod_cast Nat.lt_two_pow_self
    refine ⟨m + 1, hl', ?_, ?_⟩
    · push_cast
      linarith
    · rw [hl']
      have : (2 : ℝ) ^ (m + 1) * sc eWr N = 2 * ((2 : ℝ) ^ m * sc eWr N) := by ring
      rw [this]
      linarith

/-- `H_V ≥ 1/((2C₁+2) N³)` for `0 < V ≤ 2 C₁ N + 1`. -/
lemma gmk_HV (β : ℝ) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) (N : ℕ) (hN : 2 ≤ N) (k : ℝ) (V : ℝ)
    (hV0 : 0 < V) (hVm : V ≤ 2 * C₁ * N + 1) :
    1 / ((2 * C₁ + 2) * (N : ℝ) ^ 3) ≤ (params β N k).HV N V := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := gmk_basic N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hR1 : 1 / (N : ℝ) ≤ (params β N k).R1 N := by
    show 1 / (N : ℝ) ≤ (N : ℝ) ^ (6 * eta) * sc eW N
    calc 1 / (N : ℝ) = 1 * (1 / (N : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ (6 * eta) * sc eW N :=
          mul_le_mul h9 h5 (by positivity) (by linarith)
  have hK : 1 ≤ (2 * C₁ + 2) * (N : ℝ) ^ 2 := by nlinarith
  have hVle : V ≤ (2 * C₁ + 2) * N := by nlinarith
  have hmin : 1 / ((2 * C₁ + 2) * (N : ℝ) ^ 2) ≤ min 1 ((params β N k).R1 N / V) := by
    apply le_min
    · rw [div_le_one (by positivity)]
      exact hK
    · rw [le_div_iff₀ hV0]
      calc 1 / ((2 * C₁ + 2) * (N : ℝ) ^ 2) * V
          ≤ 1 / ((2 * C₁ + 2) * (N : ℝ) ^ 2) * ((2 * C₁ + 2) * N) :=
            mul_le_mul_of_nonneg_left hVle (by positivity)
        _ = 1 / (N : ℝ) := by field_simp
        _ ≤ (params β N k).R1 N := hR1
  have hH : (0 : ℝ) ≤ sc eH N := by
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith
  have e : 1 / ((2 * C₁ + 2) * (N : ℝ) ^ 3) = 1 / (N : ℝ) * (1 / ((2 * C₁ + 2) * (N : ℝ) ^ 2)) := by
    field_simp
  show 1 / ((2 * C₁ + 2) * (N : ℝ) ^ 3) ≤ sc eH N * min 1 ((params β N k).R1 N / V)
  rw [e]
  exact mul_le_mul h1 hmin (by positivity) hH

/-- The slab count `n ≤ 3 D` for `n x ≤ 3` with `x ≥ 1/D`. -/
lemma gmk_slab_le (n : ℕ) (x D H : ℝ) (hD : 0 < D) (hx : 1 / D ≤ x) (hH : H ≤ 1)
    (hn : (n : ℝ) * x ≤ 3 * H) : (n : ℝ) ≤ 3 * D := by
  have hxD : 1 ≤ x * D := by
    have := mul_le_mul_of_nonneg_right hx hD.le
    rwa [one_div, inv_mul_cancel₀ hD.ne'] at this
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) ≤ (n : ℝ) * x * D := by
    have := mul_le_mul_of_nonneg_left hxD hn0
    nlinarith
  have h2 : (n : ℝ) * x * D ≤ 3 * H * D := mul_le_mul_of_nonneg_right hn (by linarith)
  nlinarith

/-- The norm of the mark of a label with `‖z.1‖ ≤ R`, `‖z.2‖ ≤ S` and `n x ≤ 3`. -/
lemma gmk_mark_fst (x s : ℝ) (hx : 0 < x) (Z : Phase) (D R S : ℝ) (hD : 1 / D ≤ x)
    (hs0 : 0 ≤ s) (hs : s ≤ 3) (hZ1 : ‖Z.1‖ ≤ R) (hZ2 : ‖Z.2‖ ≤ S) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hD0 : 0 < D) :
    ‖(Sparse.mark x s 0 Z).1‖ ≤ D * (R + 3 * S) ∧ ‖(Sparse.mark x s 0 Z).2‖ ≤ S := by
  refine ⟨?_, hZ2⟩
  unfold Sparse.mark
  simp only
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le)]
  have hinv : x⁻¹ ≤ D := by
    have := one_div_le_one_div_of_le (by positivity) hD
    simpa [one_div] using this
  have hdiff : ‖Z.1 - (0 - s) • Z.2‖ ≤ R + 3 * S := by
    calc ‖Z.1 - (0 - s) • Z.2‖ ≤ ‖Z.1‖ + ‖(0 - s) • Z.2‖ := norm_sub_le _ _
      _ = ‖Z.1‖ + s * ‖Z.2‖ := by
          rw [norm_smul, Real.norm_eq_abs, show (0 : ℝ) - s = -s by ring, abs_neg, abs_of_nonneg hs0]
      _ ≤ R + 3 * S := by nlinarith
  calc x⁻¹ * ‖Z.1 - (0 - s) • Z.2‖ ≤ D * (R + 3 * S) :=
        mul_le_mul hinv hdiff (norm_nonneg _) hD0.le

end ChaosF.Proofs
