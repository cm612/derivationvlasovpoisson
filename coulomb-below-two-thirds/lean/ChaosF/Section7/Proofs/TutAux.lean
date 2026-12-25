module

public import ChaosF.Section7.RestartDefs

/-! # Job TT: elementary estimates for `tut_tuple_test` (factorials, shells, scales) -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical S6 S7

/-- `x^k / k! ≤ (1/2)^k` once `6 x ≤ k`. -/
theorem tut_pow_div_fact_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : 6 * x ≤ k) (hk1 : 1 ≤ k) :
    x ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfe := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hkpos.le k
  have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_natCast_mul]; ring_nf
  have hxk : x / k ≤ 1 / 6 := by
    rw [div_le_iff₀ hkpos]; linarith
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hq : x / k * Real.exp 1 ≤ 1 / 2 := by
    have h0 : 0 ≤ x / k := div_nonneg hx hkpos.le
    nlinarith [Real.exp_pos 1]
  have hsplit : x ^ k / (k.factorial : ℝ) = (x / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    rw [div_pow]
    field_simp
  rw [hsplit]
  have h1 : (x / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ (x / k) ^ k * Real.exp (k : ℝ) :=
    mul_le_mul_of_nonneg_left hfe (pow_nonneg (div_nonneg hx hkpos.le) _)
  rw [hexp] at h1
  calc (x / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ (x / k) ^ k * Real.exp 1 ^ k := h1
    _ = (x / k * Real.exp 1) ^ k := by rw [mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (mul_nonneg (div_nonneg hx hkpos.le) (Real.exp_pos 1).le) hq k

/-- `(1/2)^k ≤ exp (-(t log 2))` when `t ≤ k`. -/
theorem tut_half_pow_le (k : ℕ) (t : ℝ) (ht : t ≤ k) :
    (1 / 2 : ℝ) ^ k ≤ Real.exp (-(t * Real.log 2)) := by
  have hE : (1 / 2 : ℝ) ^ k = Real.exp (-((k : ℝ) * Real.log 2)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 / 2) ^ k), Real.log_pow, one_div, Real.log_inv]
    ring_nf
  rw [hE]
  apply Real.exp_le_exp.2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := mul_le_mul_of_nonneg_right ht h2.le
  linarith

/-- The scales: `log N ≤ 10 p` and `1 ≤ p`, `p = likelihoodScale N`. -/
theorem tut_log_le_p (N : ℕ) (hN : 1 ≤ N) :
    Real.log N ≤ 10 * likelihoodScale N ∧ 1 ≤ likelihoodScale N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set c : ℝ := 100315 * eta with hcdef
  have hc1 : 1 ≤ 10 * c := by rw [hcdef]; norm_num [eta]
  have hcpos : 0 < c := by linarith
  have h1 := Real.log_le_rpow_div (x := (N : ℝ)) (ε := c) hNpos.le hcpos
  have hp : likelihoodScale N = (N : ℝ) ^ c := rfl
  have hpow := Real.rpow_nonneg hNpos.le c
  constructor
  · have h2 : (N : ℝ) ^ c / c ≤ 10 * likelihoodScale N := by
      rw [div_le_iff₀ hcpos, hp]
      nlinarith [mul_nonneg hpow (sub_nonneg.2 hc1)]
    linarith
  · rw [hp]
    exact Real.one_le_rpow hN1 hcpos.le

/-- `ε ≤ ρ` and `ρ / ε ≤ N`, for `β` in the range of the core radius. -/
theorem tut_ratio_le (β : ℝ) (hβ : 7 / 10 ≤ β ∧ β ≤ 739 / 1000) (N : ℕ) (hN : 1 ≤ N) :
    0 < coreRadius β N ∧ coreRadius β N ≤ scRho N ∧ scRho N / coreRadius β N ≤ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  have hρ : scRho N = (N : ℝ) ^ ((-565751 : ℝ) * eta) := by
    simp [scRho, powScale]
  have hc : coreRadius β N = (N : ℝ) ^ (-β) := rfl
  refine ⟨hε, ?_, ?_⟩
  · rw [hc, hρ]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    norm_num [eta]
    linarith [hβ.1]
  · rw [hc, hρ, ← Real.rpow_sub hNpos]
    calc (N : ℝ) ^ ((-565751 : ℝ) * eta - -β) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          norm_num [eta]
          linarith [hβ.2]
      _ = N := Real.rpow_one _

/-- The number of shells is at most `17 p`. -/
theorem tut_shells_card_le (E : Env) (N : ℕ) (hN : 1 ≤ N) (hβ : 7 / 10 ≤ E.β ∧ E.β ≤ 739 / 1000) :
    ((shells E N).card : ℝ) ≤ 17 * likelihoodScale N := by
  obtain ⟨hε, _, hr⟩ := tut_ratio_le E.β hβ N hN
  have hεE : E.ε N = coreRadius E.β N := rfl
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrpos : 0 < scRho N / coreRadius E.β N := by
    have : 0 < scRho N := by simp [scRho, powScale]; positivity
    exact div_pos this hε
  have hcard : (shells E N).card ≤ ⌈Real.logb 2 (scRho N / E.ε N)⌉₊ + 1 := by
    unfold shells
    refine (Finset.card_image_le).trans ?_
    simp
  rw [hεE] at hcard
  set x := Real.logb 2 (scRho N / coreRadius E.β N) with hx
  have hlog : x ≤ Real.logb 2 N :=
    (Real.logb_le_logb (by norm_num) hrpos hNpos).2 hr
  have hlogN : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN1
  have hceil : ((⌈x⌉₊ : ℕ) : ℝ) ≤ Real.logb 2 N + 1 := by
    rcases le_or_gt x 0 with h | h
    · rw [Nat.ceil_eq_zero.2 h]; simp; linarith
    · have := Nat.ceil_lt_add_one h.le; linarith
  have hc : ((shells E N).card : ℝ) ≤ Real.logb 2 N + 2 := by
    have : ((shells E N).card : ℝ) ≤ ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at this
    linarith
  obtain ⟨hlN, hp1⟩ := tut_log_le_p N hN
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlb : Real.logb 2 N = Real.log N / Real.log 2 := rfl
  rw [hlb] at hc
  have hdiv : Real.log N / Real.log 2 ≤ 15 * likelihoodScale N := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith


/-- Shells lie in `[ε, ρ]` when `ε ≤ ρ`. -/
theorem tut_shell_mem (E : Env) (N : ℕ) (z : ℝ) (hz : z ∈ shells E N) (hερ : E.ε N ≤ scRho N) :
    z ∈ Icc (E.ε N) (scRho N) := by
  unfold shells at hz
  simp only [Finset.mem_image] at hz
  obtain ⟨m, _, rfl⟩ := hz
  have hρ0 : 0 ≤ scRho N := by unfold scRho powScale; positivity
  refine ⟨le_max_left _ _, max_le hερ ?_⟩
  exact div_le_self hρ0 (one_le_pow₀ (by norm_num))

/-- Every `z ∈ [ε, ρ]` has a shell in `[z, 2z]`. -/
theorem tut_shell_exists (E : Env) (N : ℕ) (hε : 0 < E.ε N) (z : ℝ) (hz : z ∈ Icc (E.ε N) (scRho N)) :
    ∃ z' ∈ shells E N, z ≤ z' ∧ z' ≤ 2 * z := by
  obtain ⟨hz1, hz2⟩ := hz
  have hz0 : 0 < z := lt_of_lt_of_le hε hz1
  set r := scRho N with hr
  have hr0 : 0 < r := lt_of_lt_of_le hz0 hz2
  have hrz : 1 ≤ r / z := (one_le_div hz0).2 hz2
  have hlog0 : 0 ≤ Real.logb 2 (r / z) := Real.logb_nonneg (by norm_num) hrz
  set m := ⌊Real.logb 2 (r / z)⌋₊ with hm
  have hfl : (m : ℝ) ≤ Real.logb 2 (r / z) := Nat.floor_le hlog0
  have hfl2 : Real.logb 2 (r / z) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : ∀ x : ℝ, 0 < x → (2 : ℝ) ^ (Real.logb 2 x) = x := fun x hx => Real.rpow_logb (by norm_num) (by norm_num) hx
  have h1 : (2 : ℝ) ^ m ≤ r / z := by
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (r / z)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
      _ = r / z := hpow _ (div_pos hr0 hz0)
  have h2 : r / z ≤ 2 ^ (m + 1) := by
    have e2 : (2 : ℝ) ^ (((m + 1 : ℕ)) : ℝ) = (2 : ℝ) ^ (m + 1) := Real.rpow_natCast _ _
    have : (2 : ℝ) ^ (Real.logb 2 (r / z)) ≤ (2 : ℝ) ^ (((m + 1 : ℕ)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hfl2.le)
    rw [hpow _ (div_pos hr0 hz0), e2] at this
    exact this
  have hpm : (0 : ℝ) < 2 ^ m := by positivity
  have hzz : z ≤ r / 2 ^ m := by
    rw [le_div_iff₀ hpm]; rw [le_div_iff₀ hz0] at h1; linarith
  have hzz2 : r / 2 ^ m ≤ 2 * z := by
    rw [div_le_iff₀ hpm]
    rw [div_le_iff₀ hz0] at h2
    rw [pow_succ] at h2
    nlinarith
  refine ⟨r / 2 ^ m, ?_, hzz, hzz2⟩
  have hmr : m < ⌈Real.logb 2 (r / E.ε N)⌉₊ + 1 := by
    have hle : Real.logb 2 (r / z) ≤ Real.logb 2 (r / E.ε N) :=
      (Real.logb_le_logb (by norm_num) (div_pos hr0 hz0) (div_pos hr0 hε)).2
        (div_le_div_of_nonneg_left hr0.le hε hz1)
    have : (m : ℝ) ≤ (⌈Real.logb 2 (r / E.ε N)⌉₊ : ℝ) :=
      hfl.trans (hle.trans (Nat.le_ceil _))
    have : m ≤ ⌈Real.logb 2 (r / E.ε N)⌉₊ := by exact_mod_cast this
    omega
  unfold shells
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨m, hmr, ?_⟩
  exact max_eq_right (hz1.trans hzz)

end ChaosF.Proofs
