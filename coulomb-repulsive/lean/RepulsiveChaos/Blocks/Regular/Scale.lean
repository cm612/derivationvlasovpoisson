module
public import RepulsiveChaos.Blocks.Defs

/-! Scale facts for the regular blocks (RG2). Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- (RG2) Scales: `H² = D = N^{-1/3}`, `gR = L D`, so `C₀ H² < gR/10` for `N ≥ N₀(C₀)`; also `C₀ H < W/8`, `s²/W ≤ H`, `k q/d² → 0` for `k = ⌈Cstar p⌉`, `d = c₀ D`. -/
theorem block_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (C₀ Cstar c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C₀*(blockH N)^2 < groupRadius N/10 ∧ 8*C₀*blockH N < bumpW δ N ∧
      Cstar*likelihoodScale δ N*charge N/(c₀*spacingD N)^2 ≤ 1 := by
  -- eventual conditions in terms of N
  have hT : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT2 : Tendsto (fun N : ℕ => 2 * (N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  -- (i) logScale grows
  have hev1 : ∀ᶠ N : ℕ in atTop, |10*C₀| + 1 < logScale N := by
    have h : Tendsto (fun N : ℕ => logScale N) atTop atTop :=
      Real.tendsto_log_atTop.comp hT2
    exact h.eventually_gt_atTop _
  -- (ii) N^{1/12 - δ/100} grows
  have hev2 : ∀ᶠ N : ℕ in atTop, |8*C₀| + 1 < (N:ℝ)^((1:ℝ)/12 - δ/100) := by
    have he : (0:ℝ) < (1:ℝ)/12 - δ/100 := by linarith
    have h : Tendsto (fun N : ℕ => (N:ℝ)^((1:ℝ)/12 - δ/100)) atTop atTop :=
      (tendsto_rpow_atTop he).comp hT
    exact h.eventually_gt_atTop _
  -- (iii) N^{-(1/6 + δ/8)} tends to zero
  have hev3 : ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^(-((1:ℝ)/6 + δ/8)) < c₀^2/(|Cstar|+1) := by
    have he : (0:ℝ) < (1:ℝ)/6 + δ/8 := by linarith
    have h : Tendsto (fun N : ℕ => (N:ℝ)^(-((1:ℝ)/6 + δ/8))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop he).comp hT
    have hpos : (0:ℝ) < c₀^2/(|Cstar|+1) := by positivity
    exact (tendsto_order.1 h).2 _ hpos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev1.and (hev2.and (hev3.and (eventually_ge_atTop 2))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, hN2⟩ := hN₀ N hN
  have hN2' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0:ℝ) < N := by linarith
  -- basic identities
  have hsp_pos : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos hN0 _
  have hH : blockH N = (N:ℝ)^(-(1:ℝ)/6) := by
    unfold blockH spacingD
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le]
    norm_num
  have hHsq : (blockH N)^2 = spacingD N := by
    unfold blockH
    exact Real.sq_sqrt hsp_pos.le
  have hH_pos : 0 < blockH N := by rw [hH]; exact Real.rpow_pos_of_pos hN0 _
  refine ⟨?_, ?_, ?_⟩
  · -- C₀ H² < gR/10
    rw [hHsq]
    unfold groupRadius
    have key : 0 < spacingD N * (logScale N - 10*C₀) := mul_pos hsp_pos (by
      have := le_abs_self (10*C₀); have := abs_nonneg (8*C₀)
      have h0 := le_abs_self (10*C₀)
      nlinarith [abs_nonneg (10*C₀)])
    nlinarith [key]
  · -- 8 C₀ H < W
    have hb : bumpW δ N = (N:ℝ)^((1:ℝ)/12 - δ/100) * (N:ℝ)^(-(1:ℝ)/6) := by
      unfold bumpW
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    rw [hb, hH]
    have hpow_pos : (0:ℝ) < (N:ℝ)^(-(1:ℝ)/6) := Real.rpow_pos_of_pos hN0 _
    have h8 : 8*C₀ < (N:ℝ)^((1:ℝ)/12 - δ/100) := by
      have := le_abs_self (8*C₀); linarith
    nlinarith [mul_lt_mul_of_pos_right h8 hpow_pos]
  · -- Cstar p charge / (c₀ D)^2 ≤ 1
    have hpow : ((N:ℝ)^(-(1:ℝ)/3))^2 = (N:ℝ)^(-(2:ℝ)/3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    have hden : (c₀*spacingD N)^2 = c₀^2 * (N:ℝ)^(-(2:ℝ)/3) := by
      unfold spacingD
      rw [mul_pow, hpow]
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (N:ℝ)^(-((1:ℝ)/6 + δ/8)) := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu_def]; exact Real.rpow_pos_of_pos hN0 _
    have hu1 : (|Cstar|+1)*u < c₀^2 := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < |Cstar|+1)).1 (hu_def ▸ h3)
      linarith
    have hkey : (N:ℝ)^((1:ℝ)/6 - δ/8) * (N:ℝ)^(-1:ℝ) * ((N:ℝ)^(-(2:ℝ)/3))⁻¹ = u := by
      rw [hu_def, ← Real.rpow_neg hN0.le, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    rw [show Cstar*likelihoodScale δ N*charge N/(c₀*spacingD N)^2 =
        (Cstar/c₀^2) * ((N:ℝ)^((1:ℝ)/6 - δ/8) * (N:ℝ)^(-1:ℝ) * ((N:ℝ)^(-(2:ℝ)/3))⁻¹) by
      rw [hden]
      unfold likelihoodScale charge
      rw [show ((N:ℝ))⁻¹ = (N:ℝ)^(-1:ℝ) from (Real.rpow_neg_one _).symm]
      ring]
    rw [hkey, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Cstar) hu0.le]

end RepulsiveChaos
