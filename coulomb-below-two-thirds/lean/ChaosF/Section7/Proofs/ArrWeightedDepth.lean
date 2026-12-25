module

public import ChaosF.Section7.Proofs.ArrWeightedExpected
public import ChaosF.Section2.Proofs.ImpDet

/-! # A logarithmic dyadic depth for the expected impulse estimate -/

@[expose] public section

namespace ChaosF.Proofs

lemma arr_weighted_depth (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, ∀ d h l : ℝ,
      charge N ≤ d → d ≤ 1 → charge N ≤ h → h ≤ 1 → 0 ≤ l → l ≤ h →
      (k+1 : ℝ) * Real.sqrt (((N:ℝ) * C * (charge N)^2 * (1+|Real.log d|)^3) * l) +
        (2 * N * (charge N * (16 / d^2))) * (l/2^k) ≤
        K * logScale N ^ 3 * Real.sqrt (charge N * h) := by
  refine ⟨31 * Real.sqrt (8*C) + 32, by positivity, ?_⟩
  intro N hN
  have hN₀ : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let q := charge N
  let L := logScale N
  let k := iu_n N
  have hq : 0 < q := inv_pos.mpr hN₀
  have hNq : (N:ℝ)*q = 1 := mul_inv_cancel₀ hN₀.ne'
  have hL : 1 ≤ L := eib_L_ge_one hN
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hk : (k:ℝ)+1 ≤ 31*L := by
    have hk' : (k:ℝ) ≤ 30*L := eib_iu_n_le hN
    linarith
  have hpow : (N:ℝ)^3 ≤ (2:ℝ)^k :=
    (pow_le_pow_right₀ hN₁ (by norm_num : (3:ℕ) ≤ 20)).trans
      (iu_pow_bounds (by omega : 1 ≤ N)).1
  refine ⟨k,?_⟩
  intro d h l hqd hd₁ hqh hh₁ hl₀ hlh
  have hd : 0 < d := hq.trans_le hqd
  have hh : 0 < h := hq.trans_le hqh
  have hlog : |Real.log d| ≤ L := by
    have hlogq := Real.log_le_log hq hqd
    change Real.log ((N:ℝ)⁻¹) ≤ Real.log d at hlogq
    rw [Real.log_inv] at hlogq
    rw [abs_of_nonpos (Real.log_nonpos hd.le hd₁)]
    refine (neg_le.mp hlogq).trans ?_
    exact Real.log_le_log hN₀ (by linarith)
  have hcub : (1+|Real.log d|)^3 ≤ 8*L^4 := calc
    _ ≤ (2*L)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = 8*L^3 := by ring
    _ ≤ 8*L^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by norm_num)) (by norm_num)
  have hvariance :
      ((N:ℝ)*C*q^2*(1+|Real.log d|)^3)*l ≤ (8*C)*(L^2)^2*(q*h) := calc
    _ = (C*q*l) * (1+|Real.log d|)^3 := by
      calc
        _ = ((N:ℝ)*q)*((C*q*l)*(1+|Real.log d|)^3) := by ring
        _ = _ := by rw [hNq, one_mul]
    _ ≤ (C*q*h) * (8*L^4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlh (by positivity)) hcub
        (by positivity) (by positivity)
    _ = _ := by ring
  have hsqrt : Real.sqrt (((N:ℝ)*C*q^2*(1+|Real.log d|)^3)*l) ≤
      Real.sqrt (8*C) * L^2 * Real.sqrt (q*h) := by
    refine (Real.sqrt_le_sqrt hvariance).trans_eq ?_
    rw [Real.sqrt_mul (show 0 ≤ (8*C)*(L^2)^2 by positivity),
      Real.sqrt_mul (show 0 ≤ 8*C by positivity), Real.sqrt_sq (sq_nonneg L)]
  have hfirst :
      ((k:ℝ)+1) * Real.sqrt (((N:ℝ)*C*q^2*(1+|Real.log d|)^3)*l) ≤
        31 * Real.sqrt (8*C) * L^3 * Real.sqrt (q*h) :=
    (mul_le_mul hk hsqrt (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hsmall : l/(2:ℝ)^k ≤ q^3 := calc
    _ ≤ 1/(2:ℝ)^k := div_le_div_of_nonneg_right (hlh.trans hh₁) (by positivity)
    _ ≤ 1/(N:ℝ)^3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    _ = _ := by dsimp [q, charge]; rw [inv_pow, one_div]
  have hrem :
      (2*N*(q*(16/d^2)))*(l/2^k) ≤ 32*q := calc
    _ = (32/d^2)*(l/2^k) := by
      calc
        _ = ((N:ℝ)*q)*((32/d^2)*(l/2^k)) := by ring
        _ = _ := by rw [hNq, one_mul]
    _ ≤ (32/d^2)*q^3 := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (32*q)*(q^2/d^2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (sq_pos_of_pos hd)).mpr (pow_le_pow_left₀ hq.le hqd 2))
  have hqroot : q ≤ Real.sqrt (q*h) := calc
    _ = Real.sqrt (q^2) := (Real.sqrt_sq hq.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hqh hq.le)
  have hrem' : 32*q ≤ 32*L^3*Real.sqrt (q*h) := calc
    _ ≤ 32*Real.sqrt (q*h) := mul_le_mul_of_nonneg_left hqroot (by norm_num)
    _ ≤ _ := by
      have hL₁ : 1 ≤ L^3 := one_le_pow₀ hL
      have hh' := mul_le_mul_of_nonneg_right hL₁ (Real.sqrt_nonneg (q*h))
      nlinarith
  exact (add_le_add hfirst (hrem.trans hrem')).trans_eq (by ring)

end ChaosF.Proofs
