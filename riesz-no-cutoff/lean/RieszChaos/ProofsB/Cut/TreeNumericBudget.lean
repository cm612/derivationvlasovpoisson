module

public import RieszChaos.ProofsB.Cut.TreeGlobalBudget
public import RieszChaos.ProofsB.Cut.TreeShellBudget

@[expose] public section
namespace RieszChaos.ProofsB
open scoped ENNReal

/-- Convert the exact allocated mass to the (N^{-1.92}) ordinary
64-factor rate after the sampled-label count. -/
theorem cut_tree_numeric_budget (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N v c s p w e : ℕ} (hN : 1 ≤ N) (hpred : 2*c ≤ p)
    (hv : v = c+s+p+s+w) (hocc : p+2*s+e = 64) (hw : w ≤ 64)
    {η L C B : ℝ} (hη : 0 < η) (hL : 1 ≤ L) (hC : 1 ≤ C) (hB : 0 ≤ B)
    {ν : ℝ} (hν₀ : 0 ≤ ν) (hν : ν ≤ L*(N:ℝ)^(η/256)) :
    let d : ℝ := row.d
    let h := signH row N
    let R := signRstar row N
    B * (C*(N:ℝ)^(η/256))^(p+2*s+w+e) * ν^(2*s) * ((N:ℝ)⁻¹)^64 *
      (h*R^(1+d))^p * (h*R^(2*d))^s * signM row N^w * signA row N^((-1+d)*(e:ℝ)) ≤
      (B*C^128*L^64)*(N:ℝ)^(η-192/100-(v:ℝ)) := by
  intro d h R
  let ρ := (N:ℝ)^(-3/100:ℝ)
  let A := h*R^(1+d)
  let T := h*R^(2*d)
  let K := signA row N^(-1+d)
  let M := signM row N
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hX : 1 ≤ (N:ℝ)^(η/256) := Real.one_le_rpow hn (by positivity)
  have hbase : 1 ≤ C*(N:ℝ)^(η/256) := one_le_mul_of_one_le_of_one_le hC hX
  have hlogbase : 1 ≤ L*(N:ℝ)^(η/256) := one_le_mul_of_one_le_of_one_le hL hX
  have hR : 0 < R := signRstar_pos row hN
  have hh : 0 < h := signH_pos row hN
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hK : 0 ≤ K := by dsimp [K]; exact Real.rpow_nonneg (signA_pos row hN).le _
  have hM : 0 ≤ M := by unfold M signM signm signB lengthScale; positivity
  have hscale := cut_tree_moment_scales row hrow hN
  have hρ : (N:ℝ)^(-6/100:ℝ) = ρ^2 := by
    dsimp [ρ]
    rw [← Real.rpow_mul_natCast hn'.le]
    congr 1
    norm_num
  have H := cut_tree_global_budget hn' hA hT hK hM (show 0 ≤ ρ by positivity)
    (hscale.1.trans_eq hρ) (hscale.2.1.trans_eq hρ) hscale.2.2.1 hscale.2.2.2.1
    hscale.2.2.2.2 hpred hv hocc.symm
  have hcore : ((N:ℝ)⁻¹)^64 * A^p * T^s * M^w * K^e ≤ ρ^64/(N:ℝ)^v := by
    apply (le_div_iff₀ (pow_pos hn' _)).2
    refine le_trans ?_ H
    apply le_of_eq
    rw [div_eq_mul_inv,inv_pow]
    ring
  have hconst : (C*(N:ℝ)^(η/256))^(p+2*s+w+e) * ν^(2*s) ≤
      C^128 * L^64 * (N:ℝ)^η := by
    have h₁ := pow_le_pow_right₀ hbase (show p+2*s+w+e ≤ 128 by omega)
    have h₂ := (pow_le_pow_left₀ hν₀ hν _).trans
      (pow_le_pow_right₀ hlogbase (show 2*s ≤ 64 by omega))
    refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
    rw [mul_pow,mul_pow]
    have heq : C^128*((N:ℝ)^(η/256))^128 * (L^64*((N:ℝ)^(η/256))^64) =
        C^128*L^64*(N:ℝ)^(η*192/256) := by
      rw [← Real.rpow_mul_natCast hn'.le,← Real.rpow_mul_natCast hn'.le,mul_mul_mul_comm,
        ← Real.rpow_add hn']
      congr 2
      norm_num
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)
  rw [Real.rpow_mul (signA_pos row hN).le,Real.rpow_natCast]
  change B * (C * (N:ℝ)^(η/256))^(p+2*s+w+e) * ν^(2*s) *
    ((N:ℝ)⁻¹)^64 * A^p*T^s*M^w*K^e ≤ _
  calc
    _ = B * ((C*(N:ℝ)^(η/256))^(p+2*s+w+e) * ν^(2*s)) *
       (((N:ℝ)⁻¹)^64*A^p*T^s*M^w*K^e) := by ring
    _ ≤ B * (C^128*L^64*(N:ℝ)^η) * (ρ^64/(N:ℝ)^v) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hconst hB) hcore (by positivity) (by positivity)
    _ = (B*C^128*L^64)*((N:ℝ)^η*(ρ^64/(N:ℝ)^v)) := by ring
    _ = _ := by
      dsimp [ρ]
      rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_natCast (N:ℝ) v,
        ← Real.rpow_sub hn',← Real.rpow_add hn']
      congr 2
      norm_num
      ring

end RieszChaos.ProofsB
