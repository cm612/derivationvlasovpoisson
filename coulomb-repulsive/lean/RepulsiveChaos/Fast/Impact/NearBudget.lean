module
public import RepulsiveChaos.Fast.Impact.GoodRanks
public import RepulsiveChaos.Fast.Impact.TripleCube
public import RepulsiveChaos.Stress.Correction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

theorem crossNorm_le_product (x y : Pos) : crossNorm x y ≤ ‖x‖*‖y‖ := by
  unfold crossNorm
  exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (by rw [← mul_pow,Real.sqrt_sq (by positivity)])

theorem fast_normalized_norm_le_one (x : Pos) : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
  by_cases h : x=0
  · simp [h]
  · have hn := norm_pos_iff.mpr h
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']

theorem fastDirection_norm_le_one {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    ‖fastDirection a H τ i j‖ ≤ 1 := fast_normalized_norm_le_one _

theorem scaledN_norm_le_one {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    ‖scaledN a H τ i j‖ ≤ 1 := fast_normalized_norm_le_one _

theorem fast_cross_direction_le_one {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j l : Fin n) :
    crossNorm (fastDirection a H τ i j) (scaledN a H τ i l) ≤ 1 :=
  by
    refine (crossNorm_le_product _ _).trans ?_
    simpa using mul_le_mul (fastDirection_norm_le_one a H τ i j) (scaledN_norm_le_one a H τ i l) (norm_nonneg _) zero_le_one

theorem near_scaledForce_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (H τ : ℝ) (i l : Fin n) (hr : scaledR a H τ i l < (p.N:ℝ)⁻¹) :
    scaledForce p a H τ i l ≤ ProfileFamily.Cg*(ell p H*(p.N:ℝ)^(-1/2:ℝ)) := by
  have hN : (2:ℝ) ≤ p.N := by exact_mod_cast ha.valid.1
  have hNp : 0 < (p.N:ℝ) := by linarith
  have hN1 : 1 ≤ (p.N:ℝ) := by linarith
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  let r := scaledR a H τ i l
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := hr.le.trans (inv_le_one_of_one_le₀ hN1)
  have hpow : r^(1-p.sigma) ≤ (p.N:ℝ)^(-1/2:ℝ) := by
    calc
      _ ≤ r^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 (by linarith) (by linarith)
      _ ≤ ((p.N:ℝ)⁻¹)^(1/2:ℝ) := Real.rpow_le_rpow hr0 hr.le (by norm_num)
      _ = _ := by rw [Real.inv_rpow hNp.le,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hNp.le]
  have hF0 : dimForce p r ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma)) := by
    rcases hr0.eq_or_lt with h0 | h0
    · have h00 : r = 0 := h0.symm
      rw [h00]
      have hz : dimForce p 0 = 0 := by
        unfold dimForce; rw [ProfileFamily.zero _ _ (by linarith [ha.valid.2.2.2.2.2.2.1])]; ring
      rw [hz, Real.zero_rpow (by linarith [ha.valid.2.2.2.2.2.2.1])]
      simp
    · exact dimForce_le_pow ha.valid.2.2.2.2.2.1 ha.valid.2.2.2.2.2.2.1 hlam.le h0
  calc
    _ ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma))/H^2 := div_le_div_of_nonneg_right hF0 (sq_nonneg _)
    _ = ProfileFamily.Cg*(ell p H*r^(1-p.sigma)) := by unfold ell; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hell) (zero_le_one.trans ProfileFamily.one_le)

theorem near_forceDir_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (H s rho c τ C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i : Fin n, ENNReal.ofReal (ell p H)*∑ j,activeGoodDurationENN p a H s rho c τ i j ≤
      ENNReal.ofReal (C*Real.sqrt (ell p H*p.k))) :
    forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N:ℝ)⁻¹) τ ≤
      ENNReal.ofReal (ProfileFamily.Cg*C*Real.sqrt (ell p H*p.k)*ell p H*(p.N:ℝ)^(-1/2:ℝ)*(p.k:ℝ)^2) := by
  classical
  have hell : 0 ≤ ell p H := by unfold ell; have hl := ha.valid.2.2.2.2.2.2.2.1; positivity
  let K := ENNReal.ofReal (ProfileFamily.Cg*(ell p H*(p.N:ℝ)^(-1/2:ℝ)))
  let B := ENNReal.ofReal (C*Real.sqrt (ell p H*p.k))
  have hsource (i j : Fin n) :
      (∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ scaledR a H τ i l < (p.N:ℝ)⁻¹),
        ENNReal.ofReal (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l))) ≤
        (p.k:ℝ≥0∞)*K := by
    calc
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin n => l ≠ i ∧ scaledR a H τ i l < (p.N:ℝ)⁻¹), K := by
        apply Finset.sum_le_sum
        intro l hl
        apply ENNReal.ofReal_le_ofReal
        have hf := scaledStress_nonneg ha.valid.2.2.2.2.2.2.2.1.le a H τ i l
        have hF : 0 ≤ scaledForce p a H τ i l := div_nonneg (dimForce_nonneg ha.valid.2.2.2.2.2.2.2.1.le (norm_nonneg _)) (sq_nonneg _)
        exact (mul_le_of_le_one_right hF (fast_cross_direction_le_one a H τ i j l)).trans
          (near_scaledForce_bound p a ha hσ H τ i l (Finset.mem_filter.mp hl).2.2)
      _ = _ * K := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact (Finset.card_le_univ _).trans (by simpa using ha.count)
  unfold forceDirPart
  calc
    _ ≤ ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        activeGoodDurationENN p a H s rho c τ i j*((p.k:ℝ≥0∞)*K) := by
      gcongr
      exact hsource _ _
    _ ≤ ENNReal.ofReal (ell p H) * ∑ i, ∑ j,activeGoodDurationENN p a H s rho c τ i j*((p.k:ℝ≥0∞)*K) := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
    _ = ∑ i,(ENNReal.ofReal (ell p H)*∑ j,activeGoodDurationENN p a H s rho c τ i j)*((p.k:ℝ≥0∞)*K) := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum]
      ac_rfl
    _ ≤ ∑ i : Fin n,B*((p.k:ℝ≥0∞)*K) := Finset.sum_le_sum (fun i _ => mul_le_mul_left (hrow i) _)
    _ ≤ (p.k:ℝ≥0∞)*B*((p.k:ℝ≥0∞)*K) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      gcongr
      exact_mod_cast ha.count
    _ = _ := by
      unfold B K
      simp only [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- P6.5: sources within 1/N have negligible weighted rotation cost. -/
theorem omega_near_budget_half (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma)
    (hσ' : sigma ≤ 1 / 2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → p.T ≤ (p.N : ℝ) ^ (1 / 2 : ℝ) →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
        (∫⁻ τ in Icc 0 (H * s),
          forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N : ℝ)⁻¹) τ) ≤
          ENNReal.ofReal (C * ell p H * (p.k : ℝ) ^ 2) := by
  obtain ⟨C,hC,hrow⟩ := good_duration_row_bound
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  refine ⟨ProfileFamily.Cg*C,by positivity,2,?_⟩
  intro n p a hfixed hN ha hT H s rho c hH hs hrho hc hc1
  have hHp := StressChord.speedScale_pos hH
  have hlam := ha.valid.2.2.2.2.2.2.2.1
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  have hNp : 0 < (p.N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
  have hN2 : (2:ℝ) ≤ p.N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ p.N := by linarith
  have hσp : p.sigma ≤ 1/2 := by
    unfold fixedStressParams at hfixed
    rcases hfixed with ⟨_,_,h,_⟩
    linarith
  let K := ProfileFamily.Cg*C*Real.sqrt (ell p H*p.k)*ell p H*(p.N:ℝ)^(-1/2:ℝ)*(p.k:ℝ)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h1 : H*Real.sqrt (ell p H*p.k) ≤ 1 := by
    have hmul : (p.k:ℝ)*p.lam ≤ 1 := ha.valid.2.2.2.2.2.2.2.2.2.2.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr ha.valid.2.2.2.2.1.le))
    apply (sq_le_sq₀ (by positivity) zero_le_one).1
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    unfold ell
    calc
      _ = (p.k:ℝ)*p.lam := by field_simp <;> ring
      _ ≤ _ := by simpa using hmul
  have h2 : s*(p.N:ℝ)^(-1/2:ℝ) ≤ 1 := by
    calc
      _ ≤ (p.N:ℝ)^(1/2:ℝ)*(p.N:ℝ)^(-1/2:ℝ) :=
        mul_le_mul_of_nonneg_right (hs.2.trans hT) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hNp]; norm_num
  have hKbound : K*(H*s) ≤ ProfileFamily.Cg*C*ell p H*(p.k:ℝ)^2 := by
    dsimp [K]
    calc
      _ = ProfileFamily.Cg*C*ell p H*(p.k:ℝ)^2*((H*Real.sqrt (ell p H*p.k))*(s*(p.N:ℝ)^(-1/2:ℝ))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity : 0 ≤ ProfileFamily.Cg*C*ell p H*(p.k:ℝ)^2)
        (by simpa using mul_le_mul h1 h2 (mul_nonneg hs.1 (Real.rpow_nonneg hNp.le _)) zero_le_one)
  calc
    _ ≤ ∫⁻ τ in Icc 0 (H*s), ENNReal.ofReal K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ ht
      exact near_forceDir_pointwise p a ha hσp H s rho c τ C hC.le (hrow p a ha H s rho c hH hs hrho hc hc1 τ ht)
    _ = ENNReal.ofReal (K*(H*s)) := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul hK]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hKbound

theorem omega_near_budget (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma)
    (hσ' : sigma ≤ 1 / 2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → p.T ≤ (p.N : ℝ) ^ (5 / 12 : ℝ) →
      ∀ (H s rho c : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1 / 2 : ℝ) 1 → 0 < c → c ≤ 1 →
        (∫⁻ τ in Icc 0 (H * s),
          forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N : ℝ)⁻¹) τ) ≤
          ENNReal.ofReal (C * ell p H * (p.k : ℝ) ^ 2) := by
  obtain ⟨C,hC,N₀,h⟩ := omega_near_budget_half D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨C,hC,N₀,?_⟩
  intro n p a hp hN ha hT
  have hn : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) ha.valid.1)
  exact h p a hp hN ha (hT.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)))

end RepulsiveChaos
