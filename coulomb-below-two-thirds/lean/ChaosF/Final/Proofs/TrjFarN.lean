module

public import ChaosF.Final.Proofs.TrjFarA
public import ChaosF.Setting.Basic

/-! # Part F, `trj_far`: exponent arithmetic (prefix `tri_`)

Powers `N^e` of the scales of `trj_far`: `D = N^{-1/3}`, `r_c = N^{-31/50}`, `p = N^{100315 η}`,
`q = N^{-1}`, `δ = N^{-10}`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology

lemma tri_rp_small (A e : ℝ) (he : e < 0) : ∀ᶠ N : ℕ in atTop, A * (N : ℝ) ^ e ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => x ^ e) atTop (𝓝 0) := by
    have := tendsto_rpow_neg_atTop (show 0 < -e by linarith)
    simpa using this
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h4 : Tendsto (fun N : ℕ => A * (N : ℝ) ^ e) atTop (𝓝 (A * 0)) := h2.const_mul A
  rw [mul_zero] at h4
  exact (h4.eventually (Iio_mem_nhds (by norm_num))).mono fun N hN => le_of_lt hN

/-- `A N^{e₁} ≤ N^{e₂}` for large `N` when `e₁ < e₂`. -/
lemma tri_bound_pow (A e₁ e₂ : ℝ) (he : e₁ < e₂) :
    ∀ᶠ N : ℕ in atTop, A * (N : ℝ) ^ e₁ ≤ (N : ℝ) ^ e₂ := by
  filter_upwards [tri_rp_small A (e₁ - e₂) (by linarith), eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have e : (N : ℝ) ^ e₁ = (N : ℝ) ^ (e₁ - e₂) * (N : ℝ) ^ e₂ := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [e, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hN0.le _) hN

/-- `p² q / c²` with `c = r_c/2`, `p = N^{100315 η}`, `q = N^{-1}`: equals `4 N^{2 e_p + 31/25 - 1}`. -/
lemma tri_pq_identity {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ (100315 * ChaosF.eta)) ^ 2 * ((N : ℝ)⁻¹ / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2) =
      4 * (N : ℝ) ^ (2 * (100315 * ChaosF.eta) + 31 / 25 - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : ((N : ℝ) ^ (100315 * ChaosF.eta)) ^ 2 = (N : ℝ) ^ (2 * (100315 * ChaosF.eta)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
  have h3 : ((N : ℝ) ^ (-(31 / 50 : ℝ))) ^ 2 = ((N : ℝ) ^ (31 / 25 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
    congr 1
    norm_num
  have h4 : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
  have e : (N : ℝ) ^ (2 * (100315 * ChaosF.eta) + 31 / 25 - 1) =
      (N : ℝ) ^ (2 * (100315 * ChaosF.eta)) * (N : ℝ) ^ (31 / 25 : ℝ) * (N : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
  have hp : (N : ℝ) ^ (31 / 25 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  rw [h2, e, h4, div_pow, h3]
  field_simp
  ring

lemma tri_mul_pow {N : ℝ} (hN : 0 < N) (a b : ℝ) : N ^ a * N ^ b = N ^ (a + b) :=
  (Real.rpow_add hN a b).symm

/-- The scales are ordered: `r_c ≤ D` and `ε = N^{-β} ≤ r_c` for `β ≥ 7/10`. -/
lemma tri_rc_le_D {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

lemma tri_eps_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 7 / 10 ≤ β) :
    (N : ℝ) ^ (-β) ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)

lemma tri_p_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ (N : ℝ) ^ (100315 * ChaosF.eta) :=
  Real.one_le_rpow (by exact_mod_cast hN) (by unfold ChaosF.eta; norm_num)

/-- Eventually: `2N²δ ≤ 1`, `8 C₁ p δ ≤ r_c`, and `N^{-739/1000} ≤ r_c/2`, with `δ = N^{-10}`. -/
lemma tri_num_eventual (C₁ : ℝ) : ∀ᶠ N : ℕ in atTop,
    2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(10 : ℝ)) ≤ 1 ∧
    8 * (C₁ * (N : ℝ) ^ (100315 * ChaosF.eta)) * (N : ℝ) ^ (-(10 : ℝ)) ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) ∧
    (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) / 2 := by
  have hA : ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(10 : ℝ)) ≤ 1 := by
    filter_upwards [tri_rp_small 2 (-8) (by norm_num), eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have e : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(10 : ℝ)) = (N : ℝ) ^ (-8 : ℝ) := by
      rw [tri_mul_pow hN0]; norm_num
    rw [Real.rpow_two] at e
    calc 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-(10 : ℝ)) = 2 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(10 : ℝ))) := by ring
      _ = 2 * (N : ℝ) ^ (-8 : ℝ) := by rw [e]
      _ ≤ 1 := hN
  have hB : ∀ᶠ N : ℕ in atTop, 8 * (C₁ * (N : ℝ) ^ (100315 * ChaosF.eta)) * (N : ℝ) ^ (-(10 : ℝ)) ≤
      (N : ℝ) ^ (-(31 / 50 : ℝ)) := by
    filter_upwards [tri_bound_pow (8 * C₁) (100315 * ChaosF.eta + -10) (-(31 / 50 : ℝ))
      (by unfold ChaosF.eta; norm_num), eventually_ge_atTop 1] with N hN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have e : 8 * (C₁ * (N : ℝ) ^ (100315 * ChaosF.eta)) * (N : ℝ) ^ (-(10 : ℝ)) =
        (8 * C₁) * (N : ℝ) ^ (100315 * ChaosF.eta + -10) := by
      rw [← tri_mul_pow hN0]; ring
    rw [e]; exact hN
  have hC : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) / 2 := by
    filter_upwards [tri_bound_pow 2 (-(739 / 1000 : ℝ)) (-(31 / 50 : ℝ)) (by norm_num),
      eventually_ge_atTop 1] with N hN hN1
    linarith
  filter_upwards [hA, hB, hC] with N h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The budget: `p² q / c² ≤ 4 N^{2/3}`. -/
lemma tri_pq_le {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ (100315 * ChaosF.eta)) ^ 2 * ((N : ℝ)⁻¹ / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2) ≤
      4 * (N : ℝ) ^ (2 / 3 : ℝ) := by
  rw [tri_pq_identity hN]
  have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ N by exact_mod_cast hN)
    (show 2 * (100315 * ChaosF.eta) + 31 / 25 - 1 ≤ (2 / 3 : ℝ) by unfold ChaosF.eta; norm_num)
  linarith

/-- The mesh budget: `N²·q·(L₀N)·2Bδ + N(C_f Bδ + C_t δ) ≤ (2 L₀ C₁ + C_f C₁ + C_t) N^{2/3}`
for `B = C₁ p`, `δ = N^{-10}`. -/
lemma tri_budget {N : ℕ} (hN : 1 ≤ N) {L₀ C₁ Cf Ct B δ : ℝ} (hL₀ : 0 ≤ L₀) (hC₁ : 0 ≤ C₁)
    (hCf : 0 ≤ Cf) (hCt : 0 ≤ Ct) (hB : B = C₁ * (N : ℝ) ^ (100315 * ChaosF.eta))
    (hδ : δ = (N : ℝ) ^ (-(10 : ℝ))) :
    (N : ℝ) * (N : ℝ) * (ChaosF.charge N * (L₀ * N) * (2 * (B * δ))) +
      (N : ℝ) * (Cf * (B * δ) + Ct * δ) ≤ (2 * L₀ * C₁ + Cf * C₁ + Ct) * (N : ℝ) ^ (2 / 3 : ℝ) := by
  subst hB hδ
  unfold ChaosF.charge
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e2 : (N : ℝ) ^ (100315 * ChaosF.eta + -10 + 2) =
      (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ (-(10 : ℝ)) * (N : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_add hN0, Real.rpow_add hN0]
  have e3 : (N : ℝ) ^ (100315 * ChaosF.eta + -9) =
      (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ (-(10 : ℝ)) * (N : ℝ) := by
    rw [show 100315 * ChaosF.eta + -9 = (100315 * ChaosF.eta + -10) + 1 by ring,
      Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
  have e4 : (N : ℝ) ^ (-9 : ℝ) = (N : ℝ) ^ (-(10 : ℝ)) * (N : ℝ) := by
    rw [show (-9 : ℝ) = -10 + 1 by ring, Real.rpow_add hN0, Real.rpow_one]
  have hpd : (N : ℝ) * (N : ℝ) * ((N : ℝ)⁻¹ * (L₀ * N) * (2 * (C₁ * (N : ℝ) ^ (100315 * ChaosF.eta) *
      (N : ℝ) ^ (-(10 : ℝ))))) =
      2 * L₀ * C₁ * (N : ℝ) ^ (100315 * ChaosF.eta + -10 + 2) := by
    rw [e2, Real.rpow_two]
    field_simp
  have h1 : (N : ℝ) ^ (100315 * ChaosF.eta + -10 + 2) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by unfold ChaosF.eta; norm_num)
  have h2 : (N : ℝ) ^ (100315 * ChaosF.eta + -9) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by unfold ChaosF.eta; norm_num)
  have h3 : (N : ℝ) ^ (-9 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hq : (N : ℝ) * (Cf * (C₁ * (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ (-(10 : ℝ))) +
      Ct * (N : ℝ) ^ (-(10 : ℝ))) =
      Cf * C₁ * (N : ℝ) ^ (100315 * ChaosF.eta + -9) + Ct * (N : ℝ) ^ (-9 : ℝ) := by
    rw [e3, e4]; ring
  rw [hpd, hq]
  have hK : 0 ≤ Cf * C₁ := mul_nonneg hCf hC₁
  have hA := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L₀ * C₁ by positivity)
  have hB := mul_le_mul_of_nonneg_left h2 hK
  have hC := mul_le_mul_of_nonneg_left h3 hCt
  nlinarith [hA, hB, hC]

end ChaosF.Proofs
