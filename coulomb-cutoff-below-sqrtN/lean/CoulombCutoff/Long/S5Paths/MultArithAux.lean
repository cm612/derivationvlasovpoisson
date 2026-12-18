module

public import CoulombCutoff.Long.S5Paths.SecondEstimateAux

/-!
# rev3 §5.5: the exponent arithmetic of the multiplicity test family (node B.5.12)

Auxiliary file for `multNet_arith` (`MultiplicityAux.lean`, rev3 L1814-1868): elementary real
inequalities used to check the exponents of the test family of `mult_net_family`.

* `multArith_choose_le`: `binom(n, m) p^m ≤ (e n p / m)^m` (`n^m/m!` and `m^m/m! ≤ e^m`);
* `multArith_one_aux`: `2 N³ x^n ≤ N^{-(D+2)} e^{-Bℳ}` for `x = L^{-1/500}`, `N = L^{42}`,
  `n ≥ ℳ`, `log L ≥ max(1, 1000 B)`, `ℳ ≥ 1000 (127 + 42 (D + 2))`;
* `multArith_W_lt`: `D_* < N` forces `W < 1/c` when `c ≤ K ε² min(U³,1)`;
* `multArith_theta`: the number of tests `(L_J/K + 1) N (2⌈R/g⌉ + 1)^{3(⌈C_c' η K/g⌉ + 1)}` is at
  most `L^{10} N L^{15(4C_c' + 2) F}`;
* `multArith_final`: `2 Θ binom(N, m) N² p^m ≤ x^m` for `m = ⌊D_*/64⌋ + 1`;
* `multArith_large`: the largeness conditions on `N`;
* `multArith_scale`: the bounds on the scales of a path scale used above.

Main declarations: `multArith_choose_le`, `multArith_one_aux`, `multArith_W_lt`,
`multArith_theta`, `multArith_final`, `multArith_large`, `multArith_large3`, `multArith_scale`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `binom(n, m) p^m ≤ (e n p / m)^m` for `m ≥ 1`, `p ≥ 0` (`binom(n, m) ≤ n^m/m!` and
`m^m/m! ≤ e^m`). -/
theorem multArith_choose_le (n m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) :
    (n.choose m : ℝ) * p ^ m ≤ (Real.exp 1 * n * p / m) ^ m := by
  have h1 : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m n
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2 : (m : ℝ) ^ m / m.factorial ≤ Real.exp m := Real.pow_div_factorial_le_exp _ hm0.le m
  have h3 : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_natCast_mul, mul_one]
  have hmm : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm0 m
  have h4 : (1 : ℝ) / m.factorial ≤ Real.exp 1 ^ m / (m : ℝ) ^ m := by
    rw [div_le_div_iff₀ hf0 hmm, one_mul]
    rw [div_le_iff₀ hf0, h3] at h2
    exact h2
  calc (n.choose m : ℝ) * p ^ m ≤ (n : ℝ) ^ m / m.factorial * p ^ m :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg hp _)
    _ = ((n : ℝ) * p) ^ m * (1 / m.factorial) := by rw [mul_pow]; ring
    _ ≤ ((n : ℝ) * p) ^ m * (Real.exp 1 ^ m / (m : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left h4 (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) _)
    _ = (Real.exp 1 * n * p / m) ^ m := by rw [div_pow, mul_pow, mul_pow]; ring

/-- The final bound of the test family (item (1) of `MultNetArithStatement`): for `N = L^{42}`,
`x = L^{-1/500}`, `n ≥ ℳ`, `log L ≥ max(1, 1000 B)` and `ℳ ≥ 1000 (127 + 42 (D + 2))`,
`2 N N² x^n ≤ N^{-(D+2)} e^{-Bℳ}`. -/
theorem multArith_one_aux {L Mc B D : ℝ} {n : ℕ} (hL : 1 < L) (hℓ1 : 1 ≤ Real.log L)
    (hℓB : 1000 * B ≤ Real.log L) (hM0 : 0 ≤ Mc) (hM : 1000 * (127 + 42 * (D + 2)) ≤ Mc)
    (hn : Mc ≤ n) :
    2 * L ^ (42 : ℝ) * (L ^ (42 : ℝ)) ^ 2 * (L ^ (-(1 / 500 : ℝ))) ^ n ≤
      (L ^ (42 : ℝ)) ^ (-(D + 2)) * Real.exp (-(B * Mc)) := by
  have hL0 : 0 < L := by linarith
  have e1 : L ^ (42 : ℝ) = Real.exp (42 * Real.log L) := by
    rw [Real.rpow_def_of_pos hL0]; ring_nf
  have e2 : (L ^ (-(1 / 500 : ℝ))) ^ n = Real.exp (-((n : ℝ) * Real.log L / 500)) := by
    rw [Real.rpow_def_of_pos hL0, ← Real.exp_natCast_mul]; ring_nf
  have e3 : (L ^ (42 : ℝ)) ^ (-(D + 2)) = Real.exp (-(42 * (D + 2) * Real.log L)) := by
    rw [← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]; ring_nf
  rw [e3, e1, e2, ← Real.exp_add]
  have hlog2 := Real.log_two_lt_d9
  have k1 : Mc * Real.log L ≤ n * Real.log L := mul_le_mul_of_nonneg_right hn (by linarith)
  have k2 : Mc * (1000 * B) ≤ Mc * Real.log L := mul_le_mul_of_nonneg_left hℓB hM0
  have k3 : 1000 * (127 + 42 * (D + 2)) * Real.log L ≤ Mc * Real.log L :=
    mul_le_mul_of_nonneg_right hM (by linarith)
  calc 2 * Real.exp (42 * Real.log L) * Real.exp (42 * Real.log L) ^ 2 *
        Real.exp (-((n : ℝ) * Real.log L / 500))
      = Real.exp (Real.log 2 + 126 * Real.log L - n * Real.log L / 500) := by
        rw [show Real.log 2 + 126 * Real.log L - n * Real.log L / 500 =
          Real.log 2 + 42 * Real.log L + (42 * Real.log L + 42 * Real.log L) +
            -((n : ℝ) * Real.log L / 500) by ring,
          Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num)]
        ring
    _ ≤ Real.exp (-(42 * (D + 2) * Real.log L) + -(B * Mc)) :=
        Real.exp_le_exp.2 (by nlinarith)

/-- The speed range of the cover (item (3) of `MultNetArithStatement`): if
`λ (F + N K W (l + h)² m) < N` with `λ ≥ 1`, `F, h ≥ 0`, `l ≥ ε ≥ 0` and
`c ≤ K ε² m`, `c > 0`, then `W < 1/c`. -/
theorem multArith_W_lt {lam N K W ε l h m3 F c : ℝ} (hN : 0 < N) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hl : ε ≤ l) (hh : 0 ≤ h) (hF : 0 ≤ F) (hK : 0 ≤ K) (hm3 : 0 ≤ m3) (hlam : 1 ≤ lam)
    (hc : 0 < c) (hlow : c ≤ K * ε ^ 2 * m3)
    (hD : lam * (F + N * K * W * (l + h) ^ 2 * m3) < N) : W < 1 / c := by
  have h1 : ε ^ 2 ≤ (l + h) ^ 2 := pow_le_pow_left₀ hε (by linarith) 2
  have hNKW : 0 ≤ N * K * W := mul_nonneg (mul_nonneg hN.le hK) hW
  have h2 : N * K * W * ε ^ 2 * m3 ≤ N * K * W * (l + h) ^ 2 * m3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hNKW) hm3
  have hX : 0 ≤ N * K * W * (l + h) ^ 2 * m3 := mul_nonneg (mul_nonneg hNKW (sq_nonneg _)) hm3
  have h3 : N * K * W * (l + h) ^ 2 * m3 ≤ lam * (F + N * K * W * (l + h) ^ 2 * m3) := by
    have := mul_le_mul_of_nonneg_right hlam (add_nonneg hF hX)
    linarith
  have h4 : N * (c * W) ≤ N * K * W * ε ^ 2 * m3 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow hW) hN.le
    calc N * (c * W) ≤ N * (K * ε ^ 2 * m3 * W) := this
      _ = N * K * W * ε ^ 2 * m3 := by ring
  have h5 : N * (c * W) < N * 1 := by linarith
  have h6 : c * W < 1 := lt_of_mul_lt_mul_left h5 hN.le
  rw [lt_div_iff₀ hc]; linarith

/-- **The number of tests** (rev3 L1847-1852): for `K ≥ L^{-9}`, `0 ≤ L_J ≤ max(T,1) H`,
`0 < H ≤ 1`, `η ≤ L^{3.6} ξ` and `L ≥ max(T,1) + 1`, `L^{1.4} ≥ 8 C_c' (1 + max(T,1)) + 3`:
`(L_J/K + 1) N (2⌈R/g⌉ + 1)^{3(⌈C_c' η K/g⌉ + 1)} ≤ L^{10} N L^{15 (4C_c' + 2) F}`, with
`R = C_c' η (H + L_J)`, `g = Hξ/4`, `F = 1 + Kη/(Hξ)`. -/
theorem multArith_theta {L LJ K N Cc' η H ξ T : ℝ} (hL : 1 < L) (hK0 : 0 < K)
    (hK : L ^ (-9 : ℝ) ≤ K) (hLJ0 : 0 ≤ LJ) (hLJ : LJ ≤ max T 1 * H) (hH0 : 0 < H)
    (hH1 : H ≤ 1) (hη0 : 0 < η) (hξ0 : 0 < ξ) (hηξ : η ≤ L ^ (3.6 : ℝ) * ξ) (hN0 : 0 ≤ N)
    (hCc' : 1 ≤ Cc') (hb1 : max T 1 + 1 ≤ L) (hb2 : 8 * Cc' * (1 + max T 1) + 3 ≤ L ^ (1.4 : ℝ)) :
    (LJ / K + 1) * N * (2 * (⌈Cc' * η * (H + LJ) / (H * ξ / 4)⌉₊ : ℝ) + 1) ^
        (3 * (⌈Cc' * η * K / (H * ξ / 4)⌉₊ + 1)) ≤
      L ^ (10 : ℝ) * N * L ^ (15 * (4 * Cc' + 2) * (1 + K * η / (H * ξ))) := by
  have hL0 : 0 < L := by linarith
  have hT1 : 1 ≤ max T 1 := le_max_right _ _
  have hHξ : 0 < H * ξ := mul_pos hH0 hξ0
  -- the intervals
  have h9 : L ^ (9 : ℝ) * L ^ (-9 : ℝ) = 1 := by rw [← Real.rpow_add hL0]; norm_num
  have h91 : 1 ≤ L ^ (9 : ℝ) := Real.one_le_rpow hL.le (by norm_num)
  have ha : LJ / K + 1 ≤ L ^ (10 : ℝ) := by
    have h1 : LJ / K ≤ max T 1 * L ^ (9 : ℝ) := by
      rw [div_le_iff₀ hK0]
      have hLK : 1 ≤ L ^ (9 : ℝ) * K := by
        have := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ L ^ (9 : ℝ))
        linarith
      have hT0 : 0 ≤ max T 1 := by linarith
      calc LJ ≤ max T 1 * H := hLJ
        _ ≤ max T 1 * 1 := mul_le_mul_of_nonneg_left hH1 hT0
        _ ≤ max T 1 * (L ^ (9 : ℝ) * K) := mul_le_mul_of_nonneg_left hLK hT0
        _ = max T 1 * L ^ (9 : ℝ) * K := by ring
    have h10 : L ^ (10 : ℝ) = L * L ^ (9 : ℝ) := by
      rw [show (10 : ℝ) = 1 + 9 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    rw [h10]
    nlinarith
  -- the base of the net count
  have hR : Cc' * η * (H + LJ) / (H * ξ / 4) ≤ 4 * Cc' * (1 + max T 1) * L ^ (3.6 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : H + LJ ≤ (1 + max T 1) * H := by nlinarith
    have h2 : η * (H + LJ) ≤ (L ^ (3.6 : ℝ) * ξ) * ((1 + max T 1) * H) :=
      mul_le_mul hηξ h1 (by linarith) (by positivity)
    calc Cc' * η * (H + LJ) = Cc' * (η * (H + LJ)) := by ring
      _ ≤ Cc' * ((L ^ (3.6 : ℝ) * ξ) * ((1 + max T 1) * H)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring
  have hL36 : 1 ≤ L ^ (3.6 : ℝ) := Real.one_le_rpow hL.le (by norm_num)
  have hB : 2 * (⌈Cc' * η * (H + LJ) / (H * ξ / 4)⌉₊ : ℝ) + 1 ≤ L ^ (5 : ℝ) := by
    have h0 : 0 ≤ Cc' * η * (H + LJ) / (H * ξ / 4) := by
      have : 0 ≤ Cc' * η * (H + LJ) := by
        have := mul_pos (by linarith : (0 : ℝ) < Cc') hη0
        have : 0 < H + LJ := by linarith
        positivity
      positivity
    have h1 := Nat.ceil_lt_add_one h0
    have h5 : L ^ (5 : ℝ) = L ^ (1.4 : ℝ) * L ^ (3.6 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hc : 0 ≤ 8 * Cc' * (1 + max T 1) := by positivity
    have h2 : 8 * Cc' * (1 + max T 1) * L ^ (3.6 : ℝ) + 3 ≤
        (8 * Cc' * (1 + max T 1) + 3) * L ^ (3.6 : ℝ) := by nlinarith
    have h3 : (8 * Cc' * (1 + max T 1) + 3) * L ^ (3.6 : ℝ) ≤ L ^ (1.4 : ℝ) * L ^ (3.6 : ℝ) :=
      mul_le_mul_of_nonneg_right hb2 (by linarith)
    rw [h5]
    linarith
  -- the exponent of the net count
  have hq0 : 0 ≤ K * η / (H * ξ) := by positivity
  have hE : ((3 * (⌈Cc' * η * K / (H * ξ / 4)⌉₊ + 1) : ℕ) : ℝ) ≤
      3 * (4 * Cc' + 2) * (1 + K * η / (H * ξ)) := by
    have he : Cc' * η * K / (H * ξ / 4) = 4 * Cc' * (K * η / (H * ξ)) := by
      field_simp
    have h0 : 0 ≤ Cc' * η * K / (H * ξ / 4) := by rw [he]; positivity
    have h1 := Nat.ceil_lt_add_one h0
    rw [he] at h1
    push_cast
    rw [he]
    nlinarith
  -- combine
  have hBpos : 0 ≤ 2 * (⌈Cc' * η * (H + LJ) / (H * ξ / 4)⌉₊ : ℝ) + 1 := by positivity
  have hpow : (2 * (⌈Cc' * η * (H + LJ) / (H * ξ / 4)⌉₊ : ℝ) + 1) ^
      (3 * (⌈Cc' * η * K / (H * ξ / 4)⌉₊ + 1)) ≤
      L ^ (15 * (4 * Cc' + 2) * (1 + K * η / (H * ξ))) := by
    refine (pow_le_pow_left₀ hBpos hB _).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    linarith
  have hA0 : 0 ≤ (LJ / K + 1) * N := mul_nonneg (by positivity) hN0
  calc (LJ / K + 1) * N * (2 * (⌈Cc' * η * (H + LJ) / (H * ξ / 4)⌉₊ : ℝ) + 1) ^
        (3 * (⌈Cc' * η * K / (H * ξ / 4)⌉₊ + 1))
      ≤ (LJ / K + 1) * N * L ^ (15 * (4 * Cc' + 2) * (1 + K * η / (H * ξ))) :=
        mul_le_mul_of_nonneg_left hpow hA0
    _ ≤ L ^ (10 : ℝ) * N * L ^ (15 * (4 * Cc' + 2) * (1 + K * η / (H * ξ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hN0)
          (Real.rpow_pos_of_pos hL0 _).le

/-- **The group bound** (item (4) of `MultNetArithStatement`): for `N = L^{42}`,
`Θ ≤ L^{10} N² L^{15(4C_c'+2)F}`, `F ≥ 1`, `P ≥ 0`, `D_* = L^{0.005}(F + N P)`,
`m = ⌊D_*/64⌋ + 1`, `p = max(C_p P, N^{-2})` and the largeness conditions
`64 e (C_p + 1) ≤ L^{0.001}`, `960000 (4C_c' + 2) ≤ L^{0.005}`, `11456000 ≤ L^{0.005}`:
`2 Θ binom(N, m) N² p^m ≤ (L^{-1/500})^m` (`e N p/m ≤ L^{-0.004}`, `179 + 15(4C_c'+2)F ≤ 0.002 m`). -/
theorem multArith_final {L Θ Fv Pv Cp Cc' : ℝ} {N : ℕ} (hL : 1 < L)
    (hNL : (N : ℝ) = L ^ (42 : ℝ)) (hΘ0 : 0 ≤ Θ)
    (hΘ : Θ ≤ L ^ (10 : ℝ) * (N : ℝ) ^ 2 * L ^ (15 * (4 * Cc' + 2) * Fv))
    (hF1 : 1 ≤ Fv) (hP0 : 0 ≤ Pv) (hCp : 0 ≤ Cp) (hCc' : 1 ≤ Cc')
    (hb1 : 64 * Real.exp 1 * (Cp + 1) ≤ L ^ (0.001 : ℝ))
    (hb2 : 960000 * (4 * Cc' + 2) ≤ L ^ (0.005 : ℝ)) (hb3 : 11456000 ≤ L ^ (0.005 : ℝ)) :
    2 * Θ * (N.choose (⌊L ^ (0.005 : ℝ) * (Fv + N * Pv) / 64⌋₊ + 1) : ℝ) *
        ((N : ℝ) ^ 2 * (max (Cp * Pv) ((N : ℝ) ^ 2)⁻¹) ^
          (⌊L ^ (0.005 : ℝ) * (Fv + N * Pv) / 64⌋₊ + 1)) ≤
      (L ^ (-(1 / 500 : ℝ))) ^ (⌊L ^ (0.005 : ℝ) * (Fv + N * Pv) / 64⌋₊ + 1) := by
  have hL0 : 0 < L := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊L ^ (0.005 : ℝ) * (Fv + N * Pv) / 64⌋₊ + 1 := ⟨_, rfl⟩
  rw [← hm]
  set A : ℝ := L ^ (0.005 : ℝ) with hA
  set Ai : ℝ := L ^ (-(0.005 : ℝ)) with hAi
  have hA0 : 0 < A := Real.rpow_pos_of_pos hL0 _
  have hAi0 : 0 < Ai := Real.rpow_pos_of_pos hL0 _
  have hAAi : A * Ai = 1 := by rw [hA, hAi, ← Real.rpow_add hL0]; norm_num
  have hN0 : (0 : ℝ) < N := by rw [hNL]; exact Real.rpow_pos_of_pos hL0 _
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hmD : A * (Fv + N * Pv) < 64 * m := by
    have h1 := Nat.lt_floor_add_one (A * (Fv + N * Pv) / 64)
    have h2 : (m : ℝ) = (⌊A * (Fv + N * Pv) / 64⌋₊ : ℝ) + 1 := by rw [hm]; push_cast; ring
    linarith
  have hNP0 : 0 ≤ (N : ℝ) * Pv := mul_nonneg hN0.le hP0
  -- `F ≤ 64 L^{-0.005} m` and `N P ≤ 64 L^{-0.005} m`
  have hdiv : ∀ X : ℝ, A * X ≤ 64 * m → X ≤ 64 * Ai * m := fun X hX => by
    have := mul_le_mul_of_nonneg_left hX hAi0.le
    calc X = (A * Ai) * X := by rw [hAAi, one_mul]
      _ = Ai * (A * X) := by ring
      _ ≤ Ai * (64 * m) := this
      _ = 64 * Ai * m := by ring
  have hFm : Fv ≤ 64 * Ai * m := hdiv _ (by nlinarith)
  have hNPm : (N : ℝ) * Pv ≤ 64 * Ai * m := hdiv _ (by nlinarith)
  -- `N p ≤ 64 (C_p + 1) L^{-0.005} m`
  set p : ℝ := max (Cp * Pv) ((N : ℝ) ^ 2)⁻¹ with hp
  have hp0 : 0 ≤ p := le_trans (by positivity) (le_max_right _ _)
  have hNinv : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ ≤ Ai := by
    have e : (N : ℝ) * ((N : ℝ) ^ 2)⁻¹ = L ^ (-(42 : ℝ)) := by
      rw [Real.rpow_neg hL0.le, ← hNL]; field_simp
    rw [e, hAi]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
  have hNp : (N : ℝ) * p ≤ 64 * (Cp + 1) * Ai * m := by
    rw [hp, mul_max_of_nonneg _ _ hN0.le]
    refine max_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left hNPm hCp
      have h64 : 0 ≤ 64 * Ai * m := by positivity
      calc (N : ℝ) * (Cp * Pv) = Cp * (N * Pv) := by ring
        _ ≤ Cp * (64 * Ai * m) := this
        _ ≤ 64 * (Cp + 1) * Ai * m := by nlinarith
    · have : Ai ≤ 64 * (Cp + 1) * Ai * m := by
        have h1 : (1 : ℝ) ≤ 64 * (Cp + 1) * m := by nlinarith
        nlinarith
      linarith
  -- `e N p / m ≤ L^{-0.004}`
  have hy : Real.exp 1 * N * p / m ≤ L ^ (-(0.004 : ℝ)) := by
    rw [div_le_iff₀ hm0]
    have he := Real.exp_pos 1
    have h1 : Real.exp 1 * N * p ≤ Real.exp 1 * (64 * (Cp + 1) * Ai * m) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hNp he.le
    have h2 : Real.exp 1 * (64 * (Cp + 1) * Ai * m) = (64 * Real.exp 1 * (Cp + 1)) * Ai * m := by
      ring
    have h3 : (64 * Real.exp 1 * (Cp + 1)) * Ai * m ≤ L ^ (0.001 : ℝ) * Ai * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb1 hAi0.le) hm0.le
    have h4 : L ^ (0.001 : ℝ) * Ai = L ^ (-(0.004 : ℝ)) := by
      rw [hAi, ← Real.rpow_add hL0]; norm_num
    rw [h4] at h3
    linarith
  have hch : (N.choose m : ℝ) * p ^ m ≤ (L ^ (-(0.004 : ℝ))) ^ m :=
    (multArith_choose_le N m hm1 hp0).trans
      (pow_le_pow_left₀ (by positivity) hy m)
  -- the exponents: `137 + 15 (4C_c' + 2) F ≤ 0.002 m`
  have hc0 : 0 < 4 * Cc' + 2 := by linarith
  have hcAi : (4 * Cc' + 2) * Ai ≤ 1 / 960000 := by
    have := mul_le_mul_of_nonneg_right hb2 hAi0.le
    rw [hAAi] at this
    linarith
  have hcF : 15 * (4 * Cc' + 2) * Fv ≤ 0.001 * m := by
    have h1 := mul_le_mul_of_nonneg_left hFm (by positivity : (0 : ℝ) ≤ 15 * (4 * Cc' + 2))
    have h2 := mul_le_mul_of_nonneg_right hcAi (by positivity : (0 : ℝ) ≤ 960 * m)
    nlinarith
  have hm137 : 179 ≤ 0.001 * (m : ℝ) := by
    have h1 : A * 1 ≤ A * (Fv + N * Pv) := mul_le_mul_of_nonneg_left (by linarith) hA0.le
    linarith
  -- assemble
  have hL2 : (2 : ℝ) ≤ L := by
    have : L ^ (0.005 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hpowm : ∀ y : ℝ, (L ^ y) ^ m = L ^ (y * m) := fun y => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hfin : 2 * (L ^ (10 : ℝ) * (N : ℝ) ^ 2 * L ^ (15 * (4 * Cc' + 2) * Fv)) * (N : ℝ) ^ 2 *
      (L ^ (-(0.004 : ℝ))) ^ m ≤ (L ^ (-(1 / 500 : ℝ))) ^ m := by
    rw [hpowm, hpowm, hNL]
    have e : (L ^ (42 : ℝ)) ^ 2 = L ^ (84 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    rw [e]
    have e2 : L ^ (10 : ℝ) * L ^ (84 : ℝ) * L ^ (15 * (4 * Cc' + 2) * Fv) * L ^ (84 : ℝ) *
        L ^ (-(0.004 : ℝ) * m) = L ^ (178 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      ring_nf
    have e3 : L ^ (-(1 / 500 : ℝ) * m) =
        L ^ (1 : ℝ) * L ^ (178 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m) *
          L ^ (-(1 / 500 : ℝ) * m - (179 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m)) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1; ring
    rw [Real.rpow_one] at e3
    have hge : 1 ≤ L ^ (-(1 / 500 : ℝ) * m - (179 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m)) :=
      Real.one_le_rpow hL.le (by nlinarith)
    have hpos : 0 < L ^ (178 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m) := Real.rpow_pos_of_pos hL0 _
    calc 2 * (L ^ (10 : ℝ) * L ^ (84 : ℝ) * L ^ (15 * (4 * Cc' + 2) * Fv)) * L ^ (84 : ℝ) *
          L ^ (-(0.004 : ℝ) * m)
        = 2 * L ^ (178 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m) := by rw [← e2]; ring
      _ ≤ L * L ^ (178 + 15 * (4 * Cc' + 2) * Fv - 0.004 * m) * 1 := by nlinarith
      _ ≤ _ := by
        rw [e3]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hch0 : 0 ≤ (N.choose m : ℝ) * p ^ m := by positivity
  calc 2 * Θ * (N.choose m : ℝ) * ((N : ℝ) ^ 2 * p ^ m)
      = 2 * Θ * (N : ℝ) ^ 2 * ((N.choose m : ℝ) * p ^ m) := by ring
    _ ≤ 2 * Θ * (N : ℝ) ^ 2 * (L ^ (-(0.004 : ℝ))) ^ m :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ ≤ 2 * (L ^ (10 : ℝ) * (N : ℝ) ^ 2 * L ^ (15 * (4 * Cc' + 2) * Fv)) * (N : ℝ) ^ 2 *
        (L ^ (-(0.004 : ℝ))) ^ m := by gcongr
    _ ≤ _ := hfin

/-- The largeness conditions on `N`: for every `C` there is `N₁` such that for `N ≥ N₁`,
`N ≥ 2`, `C ≤ L^{0.001}` (`L = N^{1/42}`) and `2 N² ≤ 2^N`. -/
theorem multArith_large (C : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    2 ≤ N ∧ C ≤ lScale N ^ (0.001 : ℝ) ∧ 2 * (N : ℝ) ^ 2 ≤ 2 ^ N := by
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, C ≤ (N : ℝ) ^ ((1 / 42 : ℝ) * 0.001) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < (1 / 42 : ℝ) * 0.001 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ 2 / 2 ^ N < 1 / 2 :=
    (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 2
      (by norm_num : (1 : ℝ) < 2))).2 _ (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((h1.and h2).and (Filter.eventually_ge_atTop 2))
  refine ⟨N₁, fun N hN => ?_⟩
  obtain ⟨⟨hC, hpow⟩, hN2⟩ := hN₁ N hN
  refine ⟨hN2, ?_, ?_⟩
  · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    unfold lScale; rw [← Real.rpow_mul hN0]; exact hC
  · have h2N : (0 : ℝ) < 2 ^ N := by positivity
    rw [div_lt_iff₀ h2N] at hpow; linarith

/-- A second largeness condition: `4 N³ ≤ 2^N` for `N` large. -/
theorem multArith_large3 : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 4 * (N : ℝ) ^ 3 ≤ 2 ^ N := by
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ 3 / 2 ^ N < 1 / 4 :=
    (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt 3
      (by norm_num : (1 : ℝ) < 2))).2 _ (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N₁, fun N hN => ?_⟩
  have hpow := hN₁ N hN
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_lt_iff₀ h2N] at hpow; linarith

/-- **The scales of a path scale** (rev3 L1579-1707): for `β ∈ [1/2, 14/25]`, `N ≥ 2` and a path
scale, with `L = N^{1/42}`: `N = L^{42}`, `0 < H ≤ 1`, `K(w) ≥ L^{-9}` (`γ_1 ≤ 9`),
`V ≥ L^{-6}`, `ε² ≥ L^{-48}`, `min(U³, 1) ≥ L^{-18}`, `ℳ ≥ L^4`, `η, ξ > 0`, `η ≤ L^{3.6} ξ`
(`θ ≤ 3.6`) and `b ≤ 1`. -/
theorem multArith_scale {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N)
    {T Δ U H a LJ : ℝ} (hs : IsPathScale (rangeOf β) N T Δ U H a LJ) :
    (N : ℝ) = lScale N ^ (42 : ℝ) ∧ 0 < H ∧ H ≤ 1 ∧
    (∀ w, lScale N ^ (-9 : ℝ) ≤ (rangeOf β).Ksc N H U w) ∧
    lScale N ^ (-6 : ℝ) ≤ (rangeOf β).Vcut N H U ∧
    lScale N ^ (-48 : ℝ) ≤ cutoffScale β N ^ 2 ∧
    lScale N ^ (-18 : ℝ) ≤ min (U ^ 3) 1 ∧
    lScale N ^ (4 : ℝ) ≤ (rangeOf β).Mcal N H U ∧
    0 < etaScale β N ∧ 0 < (rangeOf β).xi β N H U ∧
    etaScale β N ≤ lScale N ^ (3.6 : ℝ) * (rangeOf β).xi β N H U ∧
    (rangeOf β).bsc N ≤ 1 := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨hH0, hU0, h0, h1, z0, z1, -, hlog⟩ := scale_exponents hr hN hs
  obtain ⟨heV, heV', heT, heT', hzO, hzS, -, -⟩ := secAux_range_consts (β := β)
  have heP : 5 ≤ (rangeOf β).eP := by rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange]
  have heb : (rangeOf β).eb = -12.5 := by rcases hr with h | h <;> rw [h] <;> rfl
  have hθ : (rangeOf β).theta N H U =
      (rangeOf β).eTheta + hExpo N H / 2 - 3 * (rangeOf β).zStar N H U / 2 := rfl
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale; rw [← Real.rpow_mul hN0.le]; norm_num
  have hHL : H = lScale N ^ (-hExpo N H) := by
    rw [hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hH1 : H ≤ 1 := by
    rw [hHL]; exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hη0 : 0 < etaScale β N := by rw [hη]; exact Real.rpow_pos_of_pos hL0 _
  refine ⟨hNL, hH0, hH1, fun w => ?_, ?_, ?_, ?_, ?_, hη0, ?_, ?_, ?_⟩
  · unfold PathRange.Ksc PathRange.gamma1
    refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
    rw [hθ]
    linarith [le_max_right w 0]
  · unfold PathRange.Vcut
    have hHi : 1 ≤ H⁻¹ := (one_le_inv₀ hH0).2 hH1
    have h6 : lScale N ^ (-6 : ℝ) ≤ lScale N ^ (-((rangeOf β).eV + (rangeOf β).theta N H U) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hL.le (by rw [hθ]; linarith)
    have hp : 0 ≤ lScale N ^ (-((rangeOf β).eV + (rangeOf β).theta N H U) / 3) :=
      (Real.rpow_pos_of_pos hL0 _).le
    nlinarith
  · have hε : cutoffScale β N = lScale N ^ (-(42 * β)) := by
      unfold cutoffScale; rw [hNL, ← Real.rpow_mul hL0.le]; ring_nf
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by push_cast; linarith [hβ.2])
  · have hm0 : 0 < min U 1 := lt_min hU0 one_pos
    have hmU : lScale N ^ (-6 : ℝ) ≤ min U 1 := by
      rw [← Real.rpow_logb hL0 hL.ne' hm0]
      exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    have hmeq : min (U ^ 3) 1 = (min U 1) ^ 3 := by
      rcases le_total U 1 with hU | hU
      · rw [min_eq_left hU, min_eq_left (pow_le_one₀ hU0.le hU)]
      · rw [min_eq_right hU, min_eq_right (one_le_pow₀ hU), one_pow]
    rw [hmeq]
    have : lScale N ^ (-18 : ℝ) = (lScale N ^ (-6 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hL0 _).le hmU 3
  · unfold PathRange.Mcal PathRange.Pcal
    have h4 : lScale N ^ (4 : ℝ) ≤ lScale N ^ (rangeOf β).eP * lScale N ^ (-(rangeOf β).zStar N H U) := by
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)
    have hp : 0 ≤ lScale N ^ (rangeOf β).eP * lScale N ^ (-(rangeOf β).zStar N H U) := by positivity
    have hU1 : (1 : ℝ) ≤ max U 1 := le_max_right _ _
    nlinarith
  · unfold PathRange.xi; exact mul_pos hη0 (Real.rpow_pos_of_pos hL0 _)
  · unfold PathRange.xi
    have e : lScale N ^ (3.6 : ℝ) * (etaScale β N * lScale N ^ (-(rangeOf β).theta N H U)) =
        etaScale β N * lScale N ^ (3.6 - (rangeOf β).theta N H U) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0]; ring
    rw [e]
    have : 1 ≤ lScale N ^ (3.6 - (rangeOf β).theta N H U) :=
      Real.one_le_rpow hL.le (by rw [hθ]; linarith)
    nlinarith
  · unfold PathRange.bsc; rw [heb]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)

end CoulombCutoff
