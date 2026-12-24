module
public import RepulsiveChaos.Restart.Shell.Defs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Power of the natural-number scale: `x^(-5:ℝ) = (x^5)⁻¹`. -/
theorem shell_rpow_neg_five {x : ℝ} (hx : 0 < x) : x^(-5:ℝ) = (x^5)⁻¹ := by
  rw [show (-5:ℝ) = -((5:ℕ):ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Multiplying a real power by `x^5`. -/
theorem shell_rpow_mul_pow_five {x : ℝ} (hx : 0 < x) (e : ℝ) : x^e * x^5 = x^(e+5) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hx]
  norm_num

/-- Dyadic parameters (RD1). -/
theorem restart_dyadic_params (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∃ (M m : ℕ) (ε : ℝ),
      DyadicData δ N M m ε ∧ (M:ℝ) ≤ 9*logScale N := by
  refine ⟨32, by norm_num, fun N hN => ?_⟩
  set x : ℝ := (N:ℝ) with hx_def
  have hx2 : (32:ℝ) ≤ x := by rw [hx_def]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set R := radiusR δ N with hR_def
  set c := coreRadius δ N with hc_def
  have hR' : R = x^(-1/6-δ/4) := rfl
  have hc' : c = x^(-2/3+δ) := rfl
  have hR0 : 0 < R := by rw [hR']; positivity
  have hR1 : R ≤ 1 := by
    rw [hR']; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hRN : 1 ≤ R * x^5 := by
    rw [hR', shell_rpow_mul_pow_five hx0]
    exact Real.one_le_rpow hx1 (by linarith)
  have hc0 : 0 < c := by rw [hc']; positivity
  have hcR : 2*c ≤ R := by
    have h1 : R = c * x^((1:ℝ)/2 - 5*δ/4) := by
      rw [hR', hc', ← Real.rpow_add hx0]; congr 1; ring
    rw [h1]
    have h2 : (2:ℝ) ≤ x^((1:ℝ)/2 - 5*δ/4) := by
      have : (2:ℝ) ≤ x^((2:ℝ)/5) := by
        have h32 : (32:ℝ)^((2:ℝ)/5) = 4 := by
          rw [show (32:ℝ) = 2^(5:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        calc (2:ℝ) ≤ 4 := by norm_num
          _ = (32:ℝ)^((2:ℝ)/5) := h32.symm
          _ ≤ x^((2:ℝ)/5) := Real.rpow_le_rpow (by norm_num) hx2 (by norm_num)
      refine le_trans this (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
      linarith
    nlinarith
  have hc4 : 4*x^(-5:ℝ) ≤ c := by
    have e : x^(-2/3+δ) = x^(13/3+δ) * (x^5)⁻¹ := by
      rw [← shell_rpow_neg_five hx0, ← Real.rpow_add hx0]; congr 1; ring
    have hpow : (4:ℝ) ≤ x^(13/3+δ) := by
      have h4 : (4:ℝ) ≤ x^(4:ℝ) := by
        rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        calc (4:ℝ) ≤ x := by linarith
          _ ≤ x^4 := le_self_pow₀ hx1 (by norm_num)
      exact le_trans h4 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    rw [shell_rpow_neg_five hx0, hc', e]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near (x := 2*R*x^5) (y := (2:ℝ)) (by linarith) (by norm_num)
  have hpM : (0:ℝ) < (2:ℝ)^M := by positivity
  set ε : ℝ := 2*R/(2:ℝ)^M with hε_def
  have hε0 : 0 < ε := by rw [hε_def]; positivity
  have hε_low : x^(-5:ℝ) ≤ ε := by
    rw [shell_rpow_neg_five hx0, hε_def, show (x^5)⁻¹ = 1/x^5 by ring,
      div_le_div_iff₀ (by positivity) hpM]
    linarith
  have hε_high : ε < 2*x^(-5:ℝ) := by
    rw [shell_rpow_neg_five hx0, hε_def, show 2*(x^5)⁻¹ = 2/x^5 by ring,
      div_lt_div_iff₀ hpM (by positivity)]
    have e2 : (2:ℝ)^(M+1) = 2*2^M := by ring
    rw [e2] at hM2
    linarith
  have htop : (2:ℝ)^M * ε = 2*R := by
    rw [hε_def]; field_simp
  have hεc : 2*ε ≤ c := by linarith
  have hq : (1:ℝ) ≤ c/ε := by
    rw [le_div_iff₀ hε0]; linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hq (by norm_num : (1:ℝ) < 2)
  have hmlow : (2:ℝ)^m * ε ≤ c := (le_div_iff₀ hε0).1 hm1
  have hmhigh : c < (2:ℝ)^(m+1) * ε := (div_lt_iff₀ hε0).1 hm2
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; norm_num at hmhigh; linarith
    · exact h
  have hgap : m + 2 ≤ M := by
    have h1 : (2:ℝ)^(m+2) * ε ≤ 2*R := by
      have e4 : (2:ℝ)^(m+2) * ε = 4*(2^m*ε) := by ring
      rw [e4]; linarith
    rw [← htop] at h1
    have h2 : (2:ℝ)^(m+2) ≤ (2:ℝ)^M := le_of_mul_le_mul_right h1 hε0
    exact (pow_le_pow_iff_right₀ (by norm_num)).1 h2
  refine ⟨M, m, ε, ⟨hm_pos, hgap, hε0, hε_low, hε_high, htop, hmlow, hmhigh⟩, ?_⟩
  have hM3 : (2:ℝ)^M ≤ 2*x^5 := by
    have := mul_le_mul_of_nonneg_right hR1 (by positivity : (0:ℝ) ≤ x^5)
    linarith
  have hlog := Real.log_le_log (by positivity) hM3
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  have hlogN : logScale N = Real.log 2 + Real.log x := by
    unfold logScale
    rw [Real.log_mul (by norm_num) (by linarith : (0:ℝ) < x).ne']
  rw [hlogN]
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl2 := Real.log_two_gt_d9
  have h1 : (M:ℝ) * 0.6931471803 ≤ (M:ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (Nat.cast_nonneg M)
  linarith

/-- Rewriting `x^(-2:ℝ)` as an inverse power. -/
theorem shell_rpow_neg_two {ε : ℝ} (hε : 0 < ε) : ε^(-2:ℝ) = (ε^2)⁻¹ := by
  rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast]

/-- Homogeneity of the unit-scale Coulomb branch (RD3). -/
theorem coreForce_scaling (ε σ : ℝ) (hε : 0 < ε) (x : Pos) :
    coreForce ε σ x = (ε^(-2:ℝ)) • coreForce 1 σ (ε⁻¹ • x) := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  have hn : ‖ε⁻¹ • x‖ = ε⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hy : ε⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hε.ne') hx
  have e3 : ε^(-3:ℝ) = ε^(-2:ℝ) * ε⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hε]; norm_num
  unfold coreForce
  rw [if_neg hx, if_neg hy]
  by_cases h : ε ≤ ‖x‖
  · have h' : 1 ≤ ‖ε⁻¹ • x‖ := by
      rw [hn, inv_mul_eq_div, le_div_iff₀ hε]; linarith
    rw [if_pos h, if_pos h']
    unfold CoulombCutoff.coulombKernel
    rw [smul_smul, smul_smul, shell_rpow_neg_two hε, hn]
    congr 1
    field_simp
  · push_neg at h
    have h' : ‖ε⁻¹ • x‖ < 1 := by
      rw [hn, inv_mul_eq_div, div_lt_one hε]; exact h
    rw [if_neg (not_le.2 h), if_neg (not_le.2 h')]
    have hrw : ε⁻¹ * ‖x‖ = ‖x‖/ε := by ring
    rw [smul_smul, smul_smul]
    congr 1
    rw [hn, Real.one_rpow, div_one, hrw, e3]
    ring

/-- Exponent arithmetic of the tiny-ball pair bound (TB2). -/
theorem tiny_ball_arith (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N:ℝ)^2*(charge N*(coreRadius δ N)^(-2:ℝ)*(N:ℝ)^(-5:ℝ)) ≤
        likelihoodScale δ N*spacingD N*(N:ℝ)^(-1:ℝ) := by
  refine ⟨1, fun N hN => ?_⟩
  have hx1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have e1 : (N:ℝ)^2 = (N:ℝ)^(2:ℝ) := (Real.rpow_two _).symm
  have e2 : charge N = (N:ℝ)^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg_one]
  have e3 : (coreRadius δ N)^(-2:ℝ) = (N:ℝ)^((-2/3+δ)*(-2)) := by
    unfold coreRadius; rw [← Real.rpow_mul hx0.le]
  have e4 : likelihoodScale δ N = (N:ℝ)^(1/6-δ/8) := rfl
  have e5 : spacingD N = (N:ℝ)^(-1/3:ℝ) := rfl
  have hL : (N:ℝ)^2*(charge N*(coreRadius δ N)^(-2:ℝ)*(N:ℝ)^(-5:ℝ)) =
      (N:ℝ)^((2:ℝ) + (-1) + (-2/3+δ)*(-2) + (-5)) := by
    rw [e1, e2, e3, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hR : likelihoodScale δ N*spacingD N*(N:ℝ)^(-1:ℝ) =
      (N:ℝ)^((1/6-δ/8) + (-1/3) + (-1:ℝ)) := by
    rw [e4, e5, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
  rw [hL, hR]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  linarith

/-- Order of the scales (SC1). -/
theorem shell_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ late : Bool,
      spacingD N ≤ radiusR δ N ∧ radiusR δ N ≤ avgTau δ N ∧ coreRadius δ N ≤ radiusR δ N ∧
      avgTau δ N ≤ 1 ∧ (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N ∧
      lagStart δ N late ≤ lagEnd δ N late ∧ radiusR δ N ≤ lagEnd δ N late ∧
      lagEnd δ N late ≤ avgTau δ N ∧ spacingD N ≤ lagEnd δ N late := by
  refine ⟨1, fun N hN late => ?_⟩
  have hx1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hR0 : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos (by linarith) _
  have hRA : radiusR δ N ≤ avgTau δ N := by
    unfold radiusR avgTau; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hSR : spacingD N ≤ radiusR δ N := by
    unfold spacingD radiusR; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hCR : coreRadius δ N ≤ radiusR δ N := by
    unfold coreRadius radiusR; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hA1 : avgTau δ N ≤ 1 := by
    unfold avgTau; exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have h5 : (N:ℝ)^(-5:ℝ) ≤ coreRadius δ N := by
    unfold coreRadius; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  refine ⟨hSR, hRA, hCR, hA1, h5, ?_, ?_, ?_, ?_⟩ <;> cases late <;>
    simp [lagStart, lagEnd] <;> linarith

/-- Range of the ratio `ell` and the mass identity for valid shells (SC2). -/
theorem shell_ell_range (δ σ Csh : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (late : Bool) (sh : RestartShell), sh.Valid δ σ N Csh →
      (N:ℝ)^(-6:ℝ) ≤ shellEll δ N late sh.r ∧ shellEll δ N late sh.r ≤ 1 ∧
      shellMass δ N late sh.r/N = lagEnd δ N late*sh.r^2 := by
  obtain ⟨N₀, hN₀⟩ := shell_scale_facts δ hδ hδ'
  refine ⟨max N₀ 1, fun N hN late sh hv => ?_⟩
  obtain ⟨hN1, hN2, hN3, hN4, hN5, hN6, hN7, hN8, hN9⟩ := hN₀ N (le_trans (le_max_left _ _) hN) late
  have hx1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hN)
  have hx0 : (0:ℝ) < (N:ℝ) := by linarith
  have hAvg : 0 < avgTau δ N := by unfold avgTau; exact Real.rpow_pos_of_pos hx0 _
  have hRpos : 0 < radiusR δ N := by unfold radiusR; exact Real.rpow_pos_of_pos hx0 _
  have hLpos : 0 < lagEnd δ N late := by cases late <;> simp [lagEnd, hRpos, hAvg]
  have hLa : lagEnd δ N late ≤ 1 := by cases late <;> simp [lagEnd] <;> linarith
  have hvR : sh.r ≤ radiusR δ N := hv.2.1
  have hvN : (N:ℝ)^(-5:ℝ) ≤ sh.r := hv.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · unfold shellEll
    rw [le_div_iff₀ hLpos]
    have h6 : (N:ℝ)^(-6:ℝ) ≤ (N:ℝ)^(-5:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h6' : 0 ≤ (N:ℝ)^(-6:ℝ) := Real.rpow_nonneg hx0.le _
    calc (N:ℝ)^(-6:ℝ) * lagEnd δ N late ≤ (N:ℝ)^(-6:ℝ) := mul_le_of_le_one_right h6' hLa
      _ ≤ (N:ℝ)^(-5:ℝ) := h6
      _ ≤ sh.r := hvN
  · unfold shellEll
    rw [div_le_one hLpos]
    exact le_trans hvR hN7
  · unfold shellMass
    field_simp

end RepulsiveChaos
