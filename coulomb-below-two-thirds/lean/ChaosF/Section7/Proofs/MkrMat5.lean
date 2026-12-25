module

public import ChaosF.Section7.Proofs.MkrMat2
public import ChaosF.Section6.PredNodes
public import ChaosF.Section6.Proofs.CoarseLaw
public import ChaosF.Section6.Proofs.CoarseScales
public import ChaosF.Section7.Proofs.SignedCoverScale

/-! # Marker matchings, scalar and arithmetic helpers (J4-I, part 4) -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs Classical

variable {N : ℕ}

theorem mkr_mat_pow_le (j₁ j₂ : ℤ) (h : j₁ ≤ j₂) (N : ℕ) (hN : 1 ≤ N) :
    powScale j₁ N ≤ powScale j₂ N := by
  unfold powScale
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  apply mul_le_mul_of_nonneg_right _ (by unfold eta; norm_num)
  exact_mod_cast h

theorem mkr_ps_large : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 9 ≤ likelihoodScale N := by
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (100315 * eta)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by unfold eta; norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 9)
  exact ⟨N₁, fun N hN => hN₁ N hN⟩

theorem mkr_exp_bound (a p : ℝ) (hp : 9 ≤ p) :
    18 * Real.exp (-(a + 2) * p) ≤ Real.exp (-a * p) := by
  have h1 : Real.exp (-(a + 2) * p) = Real.exp (-a * p) * Real.exp (-(2 * p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 19 ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
  have h3 : Real.exp (-(2 * p)) * Real.exp (2 * p) = 1 := by
    rw [← Real.exp_add]; simp
  have h4 : 0 ≤ Real.exp (-(2 * p)) := (Real.exp_pos _).le
  have h5 : Real.exp (-(2 * p)) * 19 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 h4
    linarith
  have h6 : 0 ≤ Real.exp (-a * p) := (Real.exp_pos _).le
  rw [h1]
  have h7 : 18 * Real.exp (-(2 * p)) ≤ 1 := by linarith
  calc 18 * (Real.exp (-a * p) * Real.exp (-(2 * p)))
      = Real.exp (-a * p) * (18 * Real.exp (-(2 * p))) := by ring
    _ ≤ Real.exp (-a * p) * 1 := mul_le_mul_of_nonneg_left h7 h6
    _ = Real.exp (-a * p) := mul_one _

theorem mkr_case_R {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ} {t₁ t₂ a' h' α h₀ : ℝ}
    (hN : 1 ≤ N) (hcase : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) : scRf N ≤ h' := by
  have hsch : scRf N ≤ sch1 N := mkr_mat_pow_le _ _ (by norm_num) N hN
  have hH : scRf N ≤ scH N := mkr_mat_pow_le _ _ (by norm_num) N hN
  have hpow : 1 ≤ powScale 15295 N := by
    unfold powScale
    exact Real.one_le_rpow (by exact_mod_cast hN) (by unfold eta; norm_num)
  have hs0 : 0 ≤ sch1 N := by unfold sch1 powScale; positivity
  cases hcase
  · unfold hMark; nlinarith
  · unfold hMark; nlinarith
  · unfold hMark; nlinarith
  · exact hH
  · exact hH

/-- Count of the moment term: `N⁶ M_v² M_e² M_B` with the scales of the marker. -/
theorem mkr_moment_mono (N : ℕ) (Mv Me Mv' Me' MB : ℝ) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me)
    (hMB : 0 ≤ MB) (h1 : Mv ≤ Mv') (h2 : Me ≤ Me') :
    (N : ℝ) ^ 6 * Mv ^ 2 * Me ^ 2 * MB ≤ (N : ℝ) ^ 6 * Mv' ^ 2 * Me' ^ 2 * MB := by
  have hm : Mv ^ 2 ≤ Mv' ^ 2 := pow_le_pow_left₀ hMv h1 2
  have he : Me ^ 2 ≤ Me' ^ 2 := pow_le_pow_left₀ hMe h2 2
  have hN : (0 : ℝ) ≤ (N : ℝ) ^ 6 := by positivity
  calc (N : ℝ) ^ 6 * Mv ^ 2 * Me ^ 2 * MB = (N : ℝ) ^ 6 * (Mv ^ 2 * Me ^ 2 * MB) := by ring
    _ ≤ (N : ℝ) ^ 6 * (Mv' ^ 2 * Me' ^ 2 * MB) := by
      apply mul_le_mul_of_nonneg_left _ hN
      apply mul_le_mul_of_nonneg_right _ hMB
      exact mul_le_mul hm he (sq_nonneg _) (sq_nonneg _)
    _ = (N : ℝ) ^ 6 * Mv' ^ 2 * Me' ^ 2 * MB := by ring

/-- The arithmetic of the count: `N ff f'` terms and the marker scales. -/
theorem mkr_arith_card (Cn C1 L p X Λ' Cout : ℝ) (m mc : ℕ) (hL : 1 ≤ L) (hCn : 0 ≤ Cn)
    (hC1 : 0 ≤ C1) (hX : 0 ≤ X) (hp : 0 ≤ p) (hΛ0 : 0 ≤ Λ') (hΛ : Λ' ≤ C1 * L ^ mc)
    (hm : 8 + 3 * mc ≤ m) (hCout : Cn * (1 + C1 ^ 3) ≤ Cout) :
    Cn * L ^ 8 * (X + p * Λ' ^ 3) ≤ Cout * L ^ m * (X + p) := by
  have hL0 : 0 ≤ L := by linarith
  have hΛ3 : Λ' ^ 3 ≤ C1 ^ 3 * L ^ (3 * mc) := by
    calc Λ' ^ 3 ≤ (C1 * L ^ mc) ^ 3 := pow_le_pow_left₀ hΛ0 hΛ 3
      _ = C1 ^ 3 * L ^ (3 * mc) := by ring
  have hL8 : L ^ 8 ≤ L ^ m := pow_le_pow_right₀ hL (by omega)
  have hL83 : L ^ 8 * L ^ (3 * mc) ≤ L ^ m := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL (by omega)
  have hLm : 0 ≤ L ^ m := pow_nonneg hL0 m
  have hC : 0 ≤ Cn * C1 ^ 3 := mul_nonneg hCn (pow_nonneg hC1 3)
  have hCnC : Cn * (1 + C1 ^ 3) = Cn + Cn * C1 ^ 3 := by ring
  have hCn_out : Cn ≤ Cout := by nlinarith [mul_nonneg hCn (pow_nonneg hC1 3)]
  have hC'_out : Cn * C1 ^ 3 ≤ Cout := by nlinarith [mul_nonneg hCn (pow_nonneg hC1 3)]
  calc Cn * L ^ 8 * (X + p * Λ' ^ 3) ≤ Cn * L ^ 8 * (X + p * (C1 ^ 3 * L ^ (3 * mc))) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCn (pow_nonneg hL0 8))
        have := mul_le_mul_of_nonneg_left hΛ3 hp
        linarith
    _ = Cn * L ^ 8 * X + (Cn * C1 ^ 3) * p * (L ^ 8 * L ^ (3 * mc)) := by ring
    _ ≤ Cn * L ^ m * X + (Cn * C1 ^ 3) * p * L ^ m := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL8 hCn) hX
        · apply mul_le_mul_of_nonneg_left hL83
          exact mul_nonneg hC hp
    _ ≤ Cout * L ^ m * X + Cout * L ^ m * p := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn_out hLm) hX
        · have h1 : (Cn * C1 ^ 3) * p * L ^ m ≤ Cout * p * L ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC'_out hp) hLm
          linarith [h1]
    _ = Cout * L ^ m * (X + p) := by ring

theorem mkr_arith_sum (C6 K7 C1 L p X2 Cout Ms nR Λ' a3 : ℝ) (m mc : ℕ) (hL : 1 ≤ L)
    (hC6 : 0 ≤ C6) (hK7 : 0 ≤ K7) (hC1 : 0 ≤ C1) (hX2 : 0 ≤ X2) (hp : 1 ≤ p)
    (hΛ0 : 0 ≤ Λ') (hΛ : Λ' ≤ C1 * L ^ mc) (ha3 : 0 ≤ a3) (hn : nR ≤ a3 * p)
    (hn0 : 0 ≤ nR) (hm : 17 ≤ m ∧ 6 * mc ≤ m) (hCout : C6 * (K7 + a3 * C1 ^ 6) ≤ Cout)
    (hMs : Ms ≤ K7 * L ^ 17 * X2) (S : ℝ) (hS : S ≤ C6 * (Ms + nR * Λ' ^ 6)) :
    S ≤ Cout * L ^ m * (X2 + p) := by
  have hL0 : 0 ≤ L := by linarith
  have hLm17 : L ^ 17 ≤ L ^ m := pow_le_pow_right₀ hL hm.1
  have hL6 : L ^ (6 * mc) ≤ L ^ m := pow_le_pow_right₀ hL hm.2
  have hL6' : L ^ 6 ≥ 0 := by positivity
  have hΛ6 : Λ' ^ 6 ≤ C1 ^ 6 * L ^ (6 * mc) := by
    calc Λ' ^ 6 ≤ (C1 * L ^ mc) ^ 6 := pow_le_pow_left₀ hΛ0 hΛ 6
      _ = C1 ^ 6 * L ^ (6 * mc) := by ring
  have hnΛ : nR * Λ' ^ 6 ≤ a3 * p * (C1 ^ 6 * L ^ (6 * mc)) :=
    mul_le_mul hn hΛ6 (pow_nonneg hΛ0 6) (mul_nonneg ha3 (by linarith))
  have hm1 : Ms + nR * Λ' ^ 6 ≤ K7 * L ^ m * X2 + a3 * C1 ^ 6 * L ^ m * p := by
    have e1 : K7 * L ^ 17 * X2 ≤ K7 * L ^ m * X2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLm17 hK7) hX2
    have e2 : a3 * p * (C1 ^ 6 * L ^ (6 * mc)) ≤ a3 * C1 ^ 6 * L ^ m * p := by
      have : a3 * p * (C1 ^ 6 * L ^ (6 * mc)) = (a3 * C1 ^ 6) * p * L ^ (6 * mc) := by ring
      rw [this]
      have h' : (a3 * C1 ^ 6) * p * L ^ (6 * mc) ≤ (a3 * C1 ^ 6) * p * L ^ m :=
        mul_le_mul_of_nonneg_left hL6 (mul_nonneg (mul_nonneg ha3 (pow_nonneg hC1 6))
          (by linarith))
      linarith [h']
    linarith
  have hsum : K7 * L ^ m * X2 + a3 * C1 ^ 6 * L ^ m * p
      ≤ (K7 + a3 * C1 ^ 6) * L ^ m * (X2 + p) := by
    have hLm : 0 ≤ L ^ m := pow_nonneg hL0 m
    have hpos : 0 ≤ K7 * L ^ m * p + a3 * C1 ^ 6 * L ^ m * X2 := by
      have h1 : 0 ≤ K7 * L ^ m * p := mul_nonneg (mul_nonneg hK7 hLm) (by linarith)
      have h2 : 0 ≤ a3 * C1 ^ 6 * L ^ m * X2 :=
        mul_nonneg (mul_nonneg (mul_nonneg ha3 (pow_nonneg hC1 6)) hLm) hX2
      linarith
    have heq : (K7 + a3 * C1 ^ 6) * L ^ m * (X2 + p) = K7 * L ^ m * X2 + a3 * C1 ^ 6 * L ^ m * p
        + (K7 * L ^ m * p + a3 * C1 ^ 6 * L ^ m * X2) := by ring
    linarith
  have hfin : C6 * ((K7 + a3 * C1 ^ 6) * L ^ m * (X2 + p)) ≤ Cout * L ^ m * (X2 + p) := by
    have hX : 0 ≤ L ^ m * (X2 + p) := mul_nonneg (pow_nonneg hL0 m) (by linarith)
    have := mul_le_mul_of_nonneg_right hCout hX
    have e : C6 * ((K7 + a3 * C1 ^ 6) * L ^ m * (X2 + p)) = C6 * (K7 + a3 * C1 ^ 6) * (L ^ m * (X2 + p)) := by ring
    have e2 : Cout * L ^ m * (X2 + p) = Cout * (L ^ m * (X2 + p)) := by ring
    rw [e, e2]
    exact this
  calc S ≤ C6 * (Ms + nR * Λ' ^ 6) := hS
    _ ≤ C6 * (K7 * L ^ m * X2 + a3 * C1 ^ 6 * L ^ m * p) := mul_le_mul_of_nonneg_left hm1 hC6
    _ ≤ C6 * ((K7 + a3 * C1 ^ 6) * L ^ m * (X2 + p)) := mul_le_mul_of_nonneg_left hsum hC6
    _ ≤ Cout * L ^ m * (X2 + p) := hfin

theorem mkr_moment_final (N : ℕ) (L R τ h' q Ck Cb KA : ℝ) (hq : (N : ℝ) * q = 1)
    (Mv Me MB : ℝ) (hMv0 : 0 ≤ Mv) (hMe0 : 0 ≤ Me) (hMB : MB = Cb * q * τ ^ 2 * L)
    (hMB0 : 0 ≤ MB) (hMv : Mv ≤ Ck * L ^ 4 * (KA * R ^ 2 * τ))
    (hMe : Me ≤ Ck * L ^ 4 * (735 * R ^ 2 * h')) :
    (N : ℝ) ^ 6 * Mv ^ 2 * Me ^ 2 * MB ≤
      Ck ^ 4 * KA ^ 2 * 735 ^ 2 * Cb * L ^ 17 * ((N : ℝ) ^ 5 * τ ^ 4 * R ^ 8 * h' ^ 2) := by
  have hmono := mkr_moment_mono N Mv Me (Ck * L ^ 4 * (KA * R ^ 2 * τ))
    (Ck * L ^ 4 * (735 * R ^ 2 * h')) MB hMv0 hMe0 hMB0 hMv hMe
  have hN6 : (N : ℝ) ^ 6 * q = (N : ℝ) ^ 5 := by
    calc (N : ℝ) ^ 6 * q = (N : ℝ) ^ 5 * ((N : ℝ) * q) := by ring
      _ = (N : ℝ) ^ 5 := by rw [hq, mul_one]
  have key : (N : ℝ) ^ 6 * (Ck * L ^ 4 * (KA * R ^ 2 * τ)) ^ 2 *
      (Ck * L ^ 4 * (735 * R ^ 2 * h')) ^ 2 * MB =
      Ck ^ 4 * KA ^ 2 * 735 ^ 2 * Cb * L ^ 17 * ((N : ℝ) ^ 5 * τ ^ 4 * R ^ 8 * h' ^ 2) := by
    rw [hMB]
    calc (N : ℝ) ^ 6 * (Ck * L ^ 4 * (KA * R ^ 2 * τ)) ^ 2 *
          (Ck * L ^ 4 * (735 * R ^ 2 * h')) ^ 2 * (Cb * q * τ ^ 2 * L)
        = ((N : ℝ) ^ 6 * q) * (Ck ^ 4 * KA ^ 2 * 735 ^ 2 * Cb * L ^ 17 *
            (τ ^ 4 * R ^ 8 * h' ^ 2)) := by ring
      _ = Ck ^ 4 * KA ^ 2 * 735 ^ 2 * Cb * L ^ 17 * ((N : ℝ) ^ 5 * τ ^ 4 * R ^ 8 * h' ^ 2) := by
        rw [hN6]; ring
  linarith [hmono, key]

/-- The time interval of every case of `MarkCase` lies in `[α, θ]`. -/
theorem mkr_case_interval' {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ}
    {t₁ t₂ a' h' α h₀ : ℝ} (h : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀)
    (hs : s ∈ Icc α₀ θ) : Icc t₁ t₂ ⊆ Icc α₀ θ := by
  have key : α₀ ≤ t₁ ∧ t₂ ≤ θ := by
    cases h with
    | outerSuffix b₁ h1 h2 _ => exact ⟨hs.1.trans h1, le_rfl⟩
    | outerStep b₁ h1 h2 _ => exact ⟨hs.1, h2⟩
    | outerStart => exact ⟨hs.1, le_rfl⟩
    | innerSuffix a₁ b₁ T' Ea e1 e2 e3 e4 e5 e6 e7 e8 => exact ⟨(hs.1).trans e3, e6⟩
    | innerStep a₁ b₁ Ea f1 f2 f3 f4 f5 f6 => exact ⟨hs.1, f4⟩
  intro x hx
  exact ⟨key.1.trans hx.1, hx.2.trans key.2⟩

end ChaosF.S7
