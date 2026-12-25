module

public import ChaosF.Section3.Proofs.SparseNum

/-! # Part F, Section 3: real-number bounds for the sparse part, continued (prefix `sn_`)

The cell-width estimates `sn_4`, `sn_5` (Rflat-range), the polynomial bounds `sn_7` and the `H/H_V` quotient. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real

/-- `H/H_V = max 1 (V/R₁)`. -/
lemma sn_HV_div (P : Params) (N : ℕ) (hH : 0 < P.H) (hR : 0 < P.R1 N) {V : ℝ} (hV : 0 < V) :
    P.H / P.HV N V = max 1 (V / P.R1 N) := by
  unfold Params.HV
  rcases le_total V (P.R1 N) with h | h
  · have h1 : 1 ≤ P.R1 N / V := (le_div_iff₀ hV).2 (by linarith)
    have h2 : V / P.R1 N ≤ 1 := (div_le_one hR).2 h
    rw [min_eq_left h1, max_eq_left h2]
    field_simp
  · have h1 : P.R1 N / V ≤ 1 := (div_le_one hV).2 h
    have h2 : 1 ≤ V / P.R1 N := (le_div_iff₀ hR).2 (by linarith)
    rw [min_eq_right h1, max_eq_right h2]
    field_simp

/-- `s² k/(W_r R₀) ≤ N^{-ν}`. -/
lemma sn_6a (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) :
    Real.sqrt (charge N / P.ε) ^ 2 * P.k / (P.Wr * P.R0 N) ≤ (N : ℝ) ^ (-P.ν) := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hid : P.sup N ^ 2 * P.k / (P.Wr * P.R0 N) = (N : ℝ) ^ (-P.ν) := by
    have hs2 : Real.sqrt P.p * Real.sqrt P.p = P.p := Real.mul_self_sqrt hp.le
    rw [sn_sup, sn_R0 P N hN0 hp hWr]
    generalize Real.sqrt P.p = r at hs2 ⊢
    have hr : r ≠ 0 := by
      intro h; rw [h] at hs2; linarith
    field_simp
    rw [← hs2]
    all_goals ring
  have hsl := hA.s_le
  have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (charge N / P.ε) ^ 2 ≤ P.sup N ^ 2 := pow_le_pow_left₀ hs0 hsl 2
  have hR0 := sn_R0_pos P N hN hp hk hW hWr
  have hWR : 0 < P.Wr * P.R0 N := mul_pos hWr hR0
  calc Real.sqrt (charge N / P.ε) ^ 2 * P.k / (P.Wr * P.R0 N)
      ≤ P.sup N ^ 2 * P.k / (P.Wr * P.R0 N) := by gcongr
    _ = (N : ℝ) ^ (-P.ν) := hid

/-- Identity `S R₀²/(W W_r R₁) = (k/p)² ((W/W_r)³/√p) N^{-4ν}`. -/
lemma sn_Id4 (P : Params) (N : ℕ) (hN : 2 ≤ N) (hp : 0 < P.p) (hWr : 0 < P.Wr) (hW : 0 < P.W) :
    P.sup N * P.R0 N ^ 2 / (P.W * P.Wr * P.R1 N) =
      (P.k / P.p) ^ 2 * ((P.W / P.Wr) ^ 3 / Real.sqrt P.p) * ((N : ℝ) ^ (-P.ν)) ^ 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs2 : Real.sqrt P.p * Real.sqrt P.p = P.p := Real.mul_self_sqrt hp.le
  rw [sn_sup, sn_R0 P N hN0 hp hWr, sn_R1, sn_neg_nu hN]
  have hx : (N : ℝ) ^ P.ν ≠ 0 := (sn_pow_pos hN _).ne'
  generalize Real.sqrt P.p = r at hs2 ⊢
  have hr : r ≠ 0 := by
    rintro rfl; nlinarith
  field_simp
  all_goals rw [← hs2]
  all_goals ring

/-- `((W/W_r)/√p)³ ≤ C₁`. -/
lemma sn_w3 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m) :
    ((P.W / P.Wr) / Real.sqrt P.p) ^ 3 ≤ C₁ := by
  have hp := hA.pos.1
  have hWr := hA.pos.2.2.2.2.1
  have hsp : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
  have hr2 : Real.sqrt P.p * Real.sqrt P.p = P.p := Real.mul_self_sqrt hp.le
  have hcr := hA.ratio
  have hy1 : (N : ℝ) ^ (-c) ≤ 1 := sn_pow_le_one hN (by linarith)
  have hy0 : 0 ≤ (N : ℝ) ^ (-c) := (sn_pow_pos hN _).le
  have hC1p := sn_p_lower P N hA
  rw [div_pow, div_le_iff₀ (pow_pos hsp 3)]
  have h1 : (P.W / P.Wr) ^ 3 ≤ Real.sqrt P.p := by
    refine le_trans hcr ?_
    nlinarith
  have h3 : Real.sqrt P.p ^ 3 = Real.sqrt P.p * P.p := by
    calc Real.sqrt P.p ^ 3 = Real.sqrt P.p * (Real.sqrt P.p * Real.sqrt P.p) := by ring
      _ = Real.sqrt P.p * P.p := by rw [hr2]
  have h2 : Real.sqrt P.p ≤ C₁ * Real.sqrt P.p ^ 3 := by
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left hC1p hsp.le]
  linarith

/-- `(W/W_r)/√p ≤ 1 + C₁`. -/
lemma sn_w_le (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hA : P.Admissible N c C₁ m) :
    (P.W / P.Wr) / Real.sqrt P.p ≤ 1 + C₁ := by
  have hp := hA.pos.1
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have h0 : 0 ≤ (P.W / P.Wr) / Real.sqrt P.p := by
    have : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
    positivity
  have h3 := sn_w3 P N hN hc hA
  have hC1 := sn_C1_ge P N hA
  by_cases h : (P.W / P.Wr) / Real.sqrt P.p ≤ 1
  · linarith
  · have hw1 : (1 : ℝ) ≤ (P.W / P.Wr) / Real.sqrt P.p := le_of_lt (not_le.1 h)
    have hprod := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (P.W / P.Wr) / Real.sqrt P.p)
      (by linarith : (0 : ℝ) ≤ (P.W / P.Wr) / Real.sqrt P.p - 1))
      (by linarith : (0 : ℝ) ≤ (P.W / P.Wr) / Real.sqrt P.p + 1)
    nlinarith

/-- `S R₀/R₁ = (k/p) w W N^{-3ν}` with `w = (W/W_r)/√p`. -/
lemma sn_SR0R1 (P : Params) (N : ℕ) (hN : 2 ≤ N) (hp : 0 < P.p) (hWr : 0 < P.Wr) (hW : 0 < P.W) :
    P.sup N * P.R0 N / P.R1 N =
      (P.k / P.p) * ((P.W / P.Wr) / Real.sqrt P.p) * P.W * ((N : ℝ) ^ (-P.ν)) ^ 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs2 : Real.sqrt P.p * Real.sqrt P.p = P.p := Real.mul_self_sqrt hp.le
  rw [sn_sup, sn_R0 P N hN0 hp hWr, sn_R1, sn_neg_nu hN]
  have hx : (N : ℝ) ^ P.ν ≠ 0 := (sn_pow_pos hN _).ne'
  generalize Real.sqrt P.p = r at hs2 ⊢
  have hr : r ≠ 0 := by
    rintro rfl; nlinarith
  field_simp
  all_goals rw [← hs2]
  all_goals ring

/-- The bound of `s H/H_V` for `V ≤ 2 R₀`: `≤ C W` with `C = C₁ + 2C₁(1+C₁)`. -/
lemma sn_6d (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) {V : ℝ} (hV : 0 < V) (hV2 : V ≤ 2 * P.R0 N) :
    Real.sqrt (charge N / P.ε) * (P.H / P.HV N V) ≤ (C₁ + 2 * C₁ * (1 + C₁)) * P.W := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have hH := hA.pos.2.2.2.1
  have hR := sn_R1_pos P N hN hW
  have hR0 := sn_R0_pos P N hN hp hk hW hWr
  have hC1 := sn_C1_ge P N hA
  have hs1 := sn_s_W P N hN hν hA
  have hsl := hA.s_le
  have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) := Real.sqrt_nonneg _
  rw [sn_HV_div P N hH hR hV]
  have hVR0 : 0 ≤ V / P.R1 N := by positivity
  have hmax : max 1 (V / P.R1 N) ≤ 1 + V / P.R1 N := max_le (by linarith) (by linarith)
  have hVR : V / P.R1 N ≤ 2 * P.R0 N / P.R1 N := by gcongr
  have hw := sn_w_le P N hN hc hA
  have hkp : P.k / P.p ≤ C₁ := by
    rw [div_le_iff₀ hp]; exact hA.k_p.1
  have ht3 : ((N : ℝ) ^ (-P.ν)) ^ 3 ≤ 1 := pow_le_one₀ (sn_pow_pos hN _).le (sn_pow_le_one hN (by linarith))
  have hSR : P.sup N * P.R0 N / P.R1 N ≤ C₁ * (1 + C₁) * P.W := by
    rw [sn_SR0R1 P N hN hp hWr hW]
    have hkp0 : 0 ≤ P.k / P.p := by positivity
    have hw0 : 0 ≤ (P.W / P.Wr) / Real.sqrt P.p := by positivity
    have ht0 : 0 ≤ ((N : ℝ) ^ (-P.ν)) ^ 3 := by positivity
    calc (P.k / P.p) * ((P.W / P.Wr) / Real.sqrt P.p) * P.W * ((N : ℝ) ^ (-P.ν)) ^ 3
        ≤ C₁ * (1 + C₁) * P.W * 1 := by
          gcongr
      _ = C₁ * (1 + C₁) * P.W := by ring
  calc Real.sqrt (charge N / P.ε) * max 1 (V / P.R1 N)
      ≤ Real.sqrt (charge N / P.ε) * (1 + V / P.R1 N) := by gcongr
    _ = Real.sqrt (charge N / P.ε) + Real.sqrt (charge N / P.ε) * (V / P.R1 N) := by ring
    _ ≤ Real.sqrt (charge N / P.ε) + Real.sqrt (charge N / P.ε) * (2 * P.R0 N / P.R1 N) := by gcongr
    _ = Real.sqrt (charge N / P.ε) + 2 * (Real.sqrt (charge N / P.ε) * (P.R0 N / P.R1 N)) := by ring
    _ ≤ C₁ * P.W + 2 * (P.sup N * (P.R0 N / P.R1 N)) := by
        have h1 : Real.sqrt (charge N / P.ε) * (P.R0 N / P.R1 N) ≤ P.sup N * (P.R0 N / P.R1 N) := by
          gcongr
        linarith
    _ = C₁ * P.W + 2 * (P.sup N * P.R0 N / P.R1 N) := by ring
    _ ≤ C₁ * P.W + 2 * (C₁ * (1 + C₁) * P.W) := by linarith
    _ = (C₁ + 2 * C₁ * (1 + C₁)) * P.W := by ring


/-- `R₁ = N^{ν/4} R_flat`. -/
lemma sn_R1_eq_Rflat (P : Params) (N : ℕ) (hN : 2 ≤ N) :
    P.R1 N = (N : ℝ) ^ (P.ν / 4) * P.Rflat N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold Params.Rflat
  rw [← mul_assoc, ← Real.rpow_add hN0]
  rw [show P.ν / 4 + -P.ν / 4 = 0 by ring, Real.rpow_zero, one_mul]

/-- `s/S ≤ 1`, `s ≤ S`: the basic comparisons of the sparse estimate. -/
lemma sn_s_le_sup (P : Params) (N : ℕ) {c C₁ : ℝ} {m : ℕ} (hA : P.Admissible N c C₁ m) :
    Real.sqrt (charge N / P.ε) ≤ P.sup N := hA.s_le

/-- `s W R₀ n(V)/V³ ≤ 1` for `R_flat ≤ V` (the factor of the `k s` term of `sn_5`). -/
lemma sn_B (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) {V : ℝ} (hV : 0 < V) (hRf : P.Rflat N ≤ V) :
    Real.sqrt (charge N / P.ε) * P.W * P.R0 N * P.crowd N V / V ^ 3 ≤ 1 := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hS := sn_sup_pos P N hN hp hW
  have hR0 := sn_R0_pos P N hN hp hk hW hWr
  have hR := sn_R1_pos P N hN hW
  have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) := Real.sqrt_nonneg _
  have hsl := hA.s_le
  have hsS : Real.sqrt (charge N / P.ε) / P.sup N ≤ 1 := (div_le_one hS).2 hsl
  have hsS0 : 0 ≤ Real.sqrt (charge N / P.ε) / P.sup N := by positivity
  have hneg : (N : ℝ) ^ (-P.ν) ≤ 1 := sn_pow_le_one hN (by linarith)
  have hneg0 : 0 ≤ (N : ℝ) ^ (-P.ν) := (sn_pow_pos hN _).le
  have hRf0 : 0 ≤ P.Rflat N := by
    unfold Params.Rflat
    have := sn_pow_pos hN (-P.ν / 4)
    have := mul_pos (sn_pow_pos hN P.ν) hW
    positivity
  rcases le_or_gt V (P.R1 N) with hVR | hVR
  · have e : Real.sqrt (charge N / P.ε) * P.W * P.R0 N * P.crowd N V / V ^ 3 =
        (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) / P.sup N) * (P.R1 N ^ 2 / V ^ 2) := by
      unfold Params.crowd
      rw [max_eq_right hVR]
      field_simp
    rw [e]
    have hRe := sn_R1_eq_Rflat P N hN
    have hpow : ((N : ℝ) ^ (P.ν / 4)) ^ 2 = (N : ℝ) ^ (P.ν / 2) := by
      rw [← sn_pow_mul_nat hN]; congr 1; ring
    have hR1sq : P.R1 N ^ 2 ≤ (N : ℝ) ^ (P.ν / 2) * V ^ 2 := by
      have h1 : P.R1 N ^ 2 = ((N : ℝ) ^ (P.ν / 4)) ^ 2 * P.Rflat N ^ 2 := by
        rw [hRe]; ring
      rw [h1, hpow]
      have h2 : P.Rflat N ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hRf0 hRf 2
      have h3 : 0 ≤ (N : ℝ) ^ (P.ν / 2) := (sn_pow_pos hN _).le
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    have hV2 : 0 < V ^ 2 := by positivity
    have hq : P.R1 N ^ 2 / V ^ 2 ≤ (N : ℝ) ^ (P.ν / 2) := by
      rw [div_le_iff₀ hV2]; linarith
    have hhalf : (N : ℝ) ^ (P.ν / 2) ≤ (N : ℝ) ^ P.ν :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    have hq2 : P.R1 N ^ 2 / V ^ 2 ≤ (N : ℝ) ^ P.ν := le_trans hq hhalf
    have hprod : (N : ℝ) ^ (-P.ν) * (N : ℝ) ^ P.ν = 1 := by
      rw [← Real.rpow_add hN0]; simp
    calc (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) / P.sup N) * (P.R1 N ^ 2 / V ^ 2)
        ≤ (N : ℝ) ^ (-P.ν) * 1 * (N : ℝ) ^ P.ν := by gcongr
      _ = 1 := by rw [mul_one, hprod]
  · have e : Real.sqrt (charge N / P.ε) * P.W * P.R0 N * P.crowd N V / V ^ 3 =
        (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) / P.sup N) := by
      unfold Params.crowd
      rw [max_eq_left hVR.le]
      field_simp
    rw [e]
    calc (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) / P.sup N) ≤ 1 * 1 := by gcongr
      _ = 1 := by ring

/-- `s² k/(W_r R₀) · s W R₀ n/V³` is `s³ k W n/(W_r V³)`: the bound `sn_5`. -/
lemma sn_5 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) {V : ℝ} (hV : 0 < V) (hRf : P.Rflat N ≤ V) :
    Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * (P.k * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)
      ≤ (N : ℝ) ^ (-P.ν) := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have hS := sn_sup_pos P N hN hp hW
  have hR0 := sn_R0_pos P N hN hp hk hW hWr
  have hid : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * (P.k * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)
      = (Real.sqrt (charge N / P.ε) ^ 2 * P.k / (P.Wr * P.R0 N)) *
        (Real.sqrt (charge N / P.ε) * P.W * P.R0 N * P.crowd N V / V ^ 3) := by
    field_simp
  rw [hid]
  have hA1 := sn_6a P N hN hA
  have hB := sn_B P N hN hc hν hA hV hRf
  have hB0 : 0 ≤ Real.sqrt (charge N / P.ε) * P.W * P.R0 N * P.crowd N V / V ^ 3 := by
    unfold Params.crowd
    have hs0 : 0 ≤ Real.sqrt (charge N / P.ε) := Real.sqrt_nonneg _
    have h1 : 0 ≤ P.R1 N ^ 2 := sq_nonneg _
    have h2 : 0 ≤ max V (P.R1 N) ^ 2 := sq_nonneg _
    have hVS : 0 ≤ V / P.sup N := by positivity
    have hcr : 0 ≤ (N : ℝ) ^ (-P.ν) * (V / P.sup N) * (max V (P.R1 N) ^ 2 / (P.W * P.R0 N)) := by
      apply mul_nonneg (mul_nonneg (sn_pow_pos hN _).le hVS)
      positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg hs0 hW.le) hR0.le) hcr
    positivity
  calc (Real.sqrt (charge N / P.ε) ^ 2 * P.k / (P.Wr * P.R0 N)) *
        (Real.sqrt (charge N / P.ε) * P.W * P.R0 N * P.crowd N V / V ^ 3)
      ≤ (N : ℝ) ^ (-P.ν) * 1 := mul_le_mul hA1 hB hB0 (sn_pow_pos hN _).le
    _ = (N : ℝ) ^ (-P.ν) := mul_one _

/-- The bound `s² n(V)/(W_r V) · H/H_V ≤ C N^{-ν}` for `R_flat ≤ V ≤ 2 R₀`, `C = C₁⁴ + 8C₁²` (`sn_4`). -/
lemma sn_4 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) {V : ℝ} (hV : 0 < V) (hRf : P.Rflat N ≤ V) (hV2 : V ≤ 2 * P.R0 N) :
    Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * (P.H / P.HV N V)
      ≤ (C₁ ^ 4 + 8 * C₁ ^ 2) * (N : ℝ) ^ (-P.ν) := by
  have hp := hA.pos.1
  have hk : 0 < P.k := by linarith [hA.pos.2.1]
  have hWr := hA.pos.2.2.2.2.1
  have hW := hA.pos.2.2.2.2.2
  have hH := hA.pos.2.2.2.1
  have hR := sn_R1_pos P N hN hW
  have hR0 := sn_R0_pos P N hN hp hk hW hWr
  have hS := sn_sup_pos P N hN hp hW
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC1 := sn_C1_ge P N hA
  have hneg : (N : ℝ) ^ (-c) ≤ 1 := sn_pow_le_one hN (by linarith)
  have hneg0 : 0 ≤ (N : ℝ) ^ (-P.ν) := (sn_pow_pos hN _).le
  have hWrW : P.Wr ≤ P.W := by
    have := hA.Wr_W
    nlinarith
  have hWV : P.Wr ≤ V := le_trans (le_trans hWrW (sn_W_le_Rflat P N hN hν hA)) hRf
  rcases le_or_gt V (P.R1 N) with hVR | hVR
  · have h1 : V / P.R1 N ≤ 1 := (div_le_one hR).2 hVR
    rw [sn_HV_div P N hH hR hV, max_eq_left h1, mul_one]
    have h3 := sn_3 P N hN hc hν hA hV hVR
    have hC0 : 0 ≤ 8 * C₁ ^ 2 * (N : ℝ) ^ (-P.ν) := by positivity
    nlinarith
  · have hV1 : 1 ≤ V / P.R1 N := (le_div_iff₀ hR).2 (by linarith)
    rw [sn_HV_div P N hH hR hV, max_eq_right hV1]
    have hsl := hA.s_le
    have hsS : Real.sqrt (charge N / P.ε) ^ 2 / P.sup N ≤ P.sup N := by
      rw [div_le_iff₀ hS]; nlinarith [Real.sqrt_nonneg (charge N / P.ε)]
    have hV3 : V ^ 3 ≤ 8 * P.R0 N ^ 3 := by
      calc V ^ 3 ≤ (2 * P.R0 N) ^ 3 := pow_le_pow_left₀ hV.le hV2 3
        _ = 8 * P.R0 N ^ 3 := by ring
    have hDen : 0 < P.W * P.R0 N * (P.Wr * P.R1 N) := by positivity
    have e : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * (V / P.R1 N) =
        (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) ^ 2 / P.sup N) * V ^ 3 /
          (P.W * P.R0 N * (P.Wr * P.R1 N)) := by
      unfold Params.crowd
      rw [max_eq_left hVR.le]
      field_simp
    have hb3 : P.sup N * P.R0 N ^ 2 / (P.W * P.Wr * P.R1 N) ≤ C₁ ^ 2 := by
      rw [sn_Id4 P N hN hp hWr hW]
      have hkp : P.k / P.p ≤ C₁ := by rw [div_le_iff₀ hp]; exact hA.k_p.1
      have hkp0 : 0 ≤ P.k / P.p := by positivity
      have hsq : (P.k / P.p) ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ hkp0 hkp 2
      have hw : (P.W / P.Wr) ^ 3 / Real.sqrt P.p ≤ 1 := by
        have hcr := hA.ratio
        have hsp : 0 < Real.sqrt P.p := Real.sqrt_pos.2 hp
        rw [div_le_one hsp]
        have : (N : ℝ) ^ (-c) * Real.sqrt P.p ≤ Real.sqrt P.p := by
          nlinarith [Real.sqrt_nonneg P.p]
        linarith
      have hw0 : 0 ≤ (P.W / P.Wr) ^ 3 / Real.sqrt P.p := by positivity
      have ht4 : ((N : ℝ) ^ (-P.ν)) ^ 4 ≤ 1 := pow_le_one₀ hneg0 (sn_pow_le_one hN (by linarith))
      have ht40 : 0 ≤ ((N : ℝ) ^ (-P.ν)) ^ 4 := by positivity
      calc (P.k / P.p) ^ 2 * ((P.W / P.Wr) ^ 3 / Real.sqrt P.p) * ((N : ℝ) ^ (-P.ν)) ^ 4
          ≤ C₁ ^ 2 * 1 * 1 := by gcongr
        _ = C₁ ^ 2 := by ring
    have hb1 : (N : ℝ) ^ (-P.ν) * (Real.sqrt (charge N / P.ε) ^ 2 / P.sup N) * V ^ 3 /
          (P.W * P.R0 N * (P.Wr * P.R1 N)) ≤
        (N : ℝ) ^ (-P.ν) * P.sup N * (8 * P.R0 N ^ 3) / (P.W * P.R0 N * (P.Wr * P.R1 N)) := by
      gcongr
    have hb2 : (N : ℝ) ^ (-P.ν) * P.sup N * (8 * P.R0 N ^ 3) / (P.W * P.R0 N * (P.Wr * P.R1 N)) =
        8 * (N : ℝ) ^ (-P.ν) * (P.sup N * P.R0 N ^ 2 / (P.W * P.Wr * P.R1 N)) := by
      field_simp
    rw [e]
    have hb4 : 8 * (N : ℝ) ^ (-P.ν) * (P.sup N * P.R0 N ^ 2 / (P.W * P.Wr * P.R1 N)) ≤
        8 * (N : ℝ) ^ (-P.ν) * C₁ ^ 2 := by
      gcongr
    have hC4 : 0 ≤ C₁ ^ 4 * (N : ℝ) ^ (-P.ν) := by positivity
    nlinarith

end ChaosF.Proofs
