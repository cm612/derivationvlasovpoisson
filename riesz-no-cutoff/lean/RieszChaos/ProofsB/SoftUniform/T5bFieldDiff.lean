module
public import RieszChaos.ProofsB.SoftUniform.T5bKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
theorem sun_field_diff_bounds (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}, SoftSetup σ T0 χ B f fd → ∀ (N : ℕ), 1 ≤ N → ∀ {t : ℝ}, t ∈ softTimeInterval T0 → ∀ {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ → (∀ z : Phase, japaneseBracket z ^ 12 * |fd N t z - f t z| ≤ M₀) → (∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N t) z - fderiv ℝ (f t) z‖ ≤ M₁) → (∀ x : Pos, ‖kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x - kernelRieszField (rieszKernel 2) f t x‖ ≤ C * (softCutoffScale σ N + M₀)) ∧ (∀ x : Pos, ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x - rieszFieldDeriv 2 f t x‖ ≤ C * (softCutoffScale σ N + M₁)) := by
  let I : ℝ := sun_velMass; have hI0 : 0 ≤ I := sun_velMass_nonneg
  let Knear : ℝ := ∫ z : Pos, ‖rkNear 2 z‖; let Bfar : ℝ := Classical.choose (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))
  let CKdiff : ℝ := ∫ u : Pos in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖; have hKnear0 : 0 ≤ Knear := integral_nonneg fun z => norm_nonneg _
  have hBfar0 : 0 ≤ Bfar := (Classical.choose_spec (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).1
  have hCKdiff0 : 0 ≤ CKdiff := integral_nonneg fun z => norm_nonneg _; let C0 : ℝ := Knear * I + Bfar * I ^ 2
  have hC00 : 0 ≤ C0 := by dsimp [C0]; positivity
  let Mρf : ℝ := B.decay 0 8 * I; let MDf : ℝ := B.decay 1 12 * I
  have hMρf0 : 0 ≤ Mρf := mul_nonneg (B.decay_nonneg 0 8) hI0; have hMDf0 : 0 ≤ MDf := mul_nonneg (B.decay_nonneg 1 12) hI0
  have hCfield_nonneg : 0 ≤ C0 + Mρf * CKdiff + (C0 + MDf * CKdiff) := by positivity
  refine ⟨C0 + Mρf * CKdiff + (C0 + MDf * CKdiff), hCfield_nonneg, ?_⟩; intro f fd h N hN t ht M₀ M₁ hM₀ hM₁ h0 h1
  let d : ℝ := softCutoffScale σ N; have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N
  have hdpos : 0 < d := softCutoffScale_pos (by omega)
  let K : Pos → Pos := regularisedKernel 2 χ d; have hKmeas : Measurable K := pr_regKernel_measurable h.cutoff hdpos
  have hKle : ∀ z : Pos, ‖K z‖ ≤ ‖rieszKernel 2 z‖ := fun z => sun_regularisedKernel_norm_le h.cutoff hd0 z; let g : ℝ → Phase → ℝ := fun s z => fd N s z - f s z
  let ρ : Pos → ℝ := spatialDensity f t; let Dρ : Pos → (Pos →L[ℝ] ℝ) := spatialDensityDeriv f t
  have hρ_int : Integrable ρ (volume : Measure Pos) := (h.limiting.classical.integrable t ht).integral_prod_left; have hρd_int : Integrable (spatialDensity (fd N) t) (volume : Measure Pos) := (h.regularised.classical N).integrable t ht |>.integral_prod_left
  have hreg_fd : SoftRegularity T0 (fd N) := sun_softRegularity_fd h N; have hreg_f : SoftRegularity T0 f := h.limiting.regularity
  have hfd_val8 : ∀ z : Phase, japaneseBracket z ^ 8 * ‖fd N t z‖ ≤ B.decay 0 8 := by
    intro z; have hb := h.regularised.decay_bound 0 (by norm_num) 8 N t ht z
    simpa [norm_iteratedFDeriv_zero] using hb
  have hf_val8 : ∀ z : Phase, japaneseBracket z ^ 8 * ‖f t z‖ ≤ B.decay 0 8 := by
    intro z; have hb := h.limiting.decay_bound 0 (by norm_num) 8 t ht z
    simpa [norm_iteratedFDeriv_zero] using hb
  have hfd_der12 : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (fd N t) z‖ ≤ B.decay 1 12 := by
    intro z; have hb := h.regularised.decay_bound 1 (by norm_num) 12 N t ht z
    simpa [norm_iteratedFDeriv_one] using hb
  have hf_der12 : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (f t) z‖ ≤ B.decay 1 12 := by
    intro z; have hb := h.limiting.decay_bound 1 (by norm_num) 12 t ht z
    simpa [norm_iteratedFDeriv_one] using hb
  have hρ_sup : ∀ y : Pos, ‖ρ y‖ ≤ B.decay 0 8 * I := by
    intro y; have hb := sun_spatialDensity_bound_of_weight8 (B.decay_nonneg 0 8) hf_val8 y
    have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc ‖ρ y‖ ≤ B.decay 0 8 * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hb
      _ ≤ B.decay 0 8 * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (B.decay_nonneg 0 8) hI0)
      _ = B.decay 0 8 * I := mul_one _
  have hDρ_int : Integrable Dρ (volume : Measure Pos) := sun_integrable_spatialDensityDeriv hreg_f ht (B.decay_nonneg 1 12) hf_der12; have hDρ_sup : ∀ y : Pos, ‖Dρ y‖ ≤ B.decay 1 12 * I := by
    intro y; have hb := sun_spatialDensityDeriv_norm_le_weight12 hreg_f ht (B.decay_nonneg 1 12) hf_der12 y
    have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc ‖Dρ y‖ ≤ B.decay 1 12 * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hb
      _ ≤ B.decay 1 12 * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (B.decay_nonneg 1 12) hI0)
      _ = B.decay 1 12 * I := mul_one _
  have hρ_has : ∀ y : Pos, HasFDerivAt ρ (Dρ y) y := fun y => soft_spatialDensity_hasFDerivAt h.limiting.toSoftProfileCoulomb ht y; have hDρd_int : Integrable (spatialDensityDeriv (fd N) t) (volume : Measure Pos) := sun_integrable_spatialDensityDeriv hreg_fd ht (B.decay_nonneg 1 12) hfd_der12
  have hρd_has : ∀ y : Pos, HasFDerivAt (fun x : Pos => spatialDensity (fd N) t x) (spatialDensityDeriv (fd N) t y) y := fun y => sun_spatialDensity_hasFDerivAt hreg_fd ht (B.decay_nonneg 1 12) hfd_der12 y; have hδρ_eq : ∀ y : Pos, spatialDensity (fd N) t y - spatialDensity f t y = spatialDensity g t y := by
    intro y; unfold spatialDensity
    rw [← integral_sub ((h.regularised.classical N).spatialDensity_integrable t ht y) (h.limiting.classical.spatialDensity_integrable t ht y)]
  have hδρ_bound : ∀ y : Pos, ‖spatialDensity (fd N) t y - spatialDensity f t y‖ ≤ M₀ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
    intro y; rw [hδρ_eq y]
    exact sun_spatialDensity_norm_le_weight12 hM₀ h0 y
  have hδρ_sup : ∀ y : Pos, ‖spatialDensity (fd N) t y - spatialDensity f t y‖ ≤ M₀ * I := by
    intro y; have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc ‖spatialDensity (fd N) t y - spatialDensity f t y‖ ≤ M₀ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hδρ_bound y
      _ ≤ M₀ * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hM₀ hI0)
      _ = M₀ * I := mul_one _
  have hδρ_int : Integrable (fun y : Pos => spatialDensity (fd N) t y - spatialDensity f t y) (volume : Measure Pos) := by
    have hcont_fd : Continuous (fun y : Pos => spatialDensity (fd N) t y) := sun_spatialDensity_continuous hreg_fd ht; have hcont_f : Continuous (fun y : Pos => spatialDensity f t y) := soft_spatialDensity_continuous h.limiting.toSoftProfileCoulomb ht
    have hmaj : Integrable (fun y : Pos => (M₀ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul (M₀ * I)
    refine hmaj.mono' (f := fun y : Pos => spatialDensity (fd N) t y - spatialDensity f t y) (hcont_fd.sub hcont_f).aestronglyMeasurable ?_; exact Filter.Eventually.of_forall fun y => by { simpa [mul_assoc] using hδρ_bound y }
  have hδρ_L1 : ∫ y : Pos, ‖spatialDensity (fd N) t y - spatialDensity f t y‖ ≤ M₀ * I ^ 2 := by
    have hmaj : Integrable (fun y : Pos => (M₀ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul (M₀ * I)
    have hstep := integral_mono_of_nonneg (f := fun y : Pos => ‖spatialDensity (fd N) t y - spatialDensity f t y‖) (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj (Filter.Eventually.of_forall fun y => by simpa [mul_assoc] using hδρ_bound y)
    have hcalc : (∫ y : Pos, (M₀ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) = M₀ * I ^ 2 := by
      rw [integral_const_mul]; change M₀ * I * sun_velMass = M₀ * I ^ 2
      dsimp [I]; ring
    exact hstep.trans_eq hcalc
  have hδD_eq : ∀ y : Pos, spatialDensityDeriv (fd N) t y - spatialDensityDeriv f t y = ∫ v : Pos, ((fderiv ℝ (fd N t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) - (fderiv ℝ (f t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) ∂(volume : Measure Pos) := by
    intro y; have hc_fd : Continuous (fun z : Phase => fderiv ℝ (fd N t) z) := (hreg_fd.slice_contDiff t ht).continuous_fderiv (by simp)
    have hc_f : Continuous (fun z : Phase => fderiv ℝ (f t) z) := (hreg_f.slice_contDiff t ht).continuous_fderiv (by simp)
    have hi1 := sun_integrable_fderiv_inl (g := fd N t) (y := y) (B.decay_nonneg 1 12) hc_fd hfd_der12; have hi2 := sun_integrable_fderiv_inl (g := f t) (y := y) (B.decay_nonneg 1 12) hc_f hf_der12
    unfold spatialDensityDeriv; rw [← integral_sub hi1 hi2]
  have hδD_bound : ∀ y : Pos, ‖spatialDensityDeriv (fd N) t y - spatialDensityDeriv f t y‖ ≤ M₁ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
    intro y; rw [hδD_eq y]
    have hmaj : Integrable (fun v : Pos => M₁ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
      have := sun_velMass_integrable.const_mul (M₁ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)); simpa [mul_assoc] using this
    have hstep : ‖∫ v : Pos, ((fderiv ℝ (fd N t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) - (fderiv ℝ (f t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) ∂(volume : Measure Pos)‖ ≤ ∫ v : Pos, M₁ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos) := by
      refine (norm_integral_le_integral_norm _).trans ?_; refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _) hmaj ?_
      refine Filter.Eventually.of_forall fun v => ?_; have hcomp : ‖(fderiv ℝ (fd N t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) - (fderiv ℝ (f t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ ‖fderiv ℝ (fd N t) (y, v) - fderiv ℝ (f t) (y, v)‖ := by
        have heq : (fderiv ℝ (fd N t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) - (fderiv ℝ (f t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) = (fderiv ℝ (fd N t) (y, v) - fderiv ℝ (f t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) := by
          ext ξ; simp
        rw [heq]
        calc _ ≤ ‖fderiv ℝ (fd N t) (y, v) - fderiv ℝ (f t) (y, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos)
      have h2 := sun_weight12_norm_le_factor (z := ((y, v) : Phase)) (v := ‖fderiv ℝ (fd N t) (y, v) - fderiv ℝ (f t) (y, v)‖) (M := M₁) hM₁ (by simpa using h1 (y, v))
      have h2' : ‖fderiv ℝ (fd N t) (y, v) - fderiv ℝ (f t) (y, v)‖ ≤ M₁ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by { simpa using h2 }
      exact hcomp.trans h2'
    calc ‖∫ v : Pos, _ ∂(volume : Measure Pos)‖ ≤ ∫ v : Pos, M₁ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos) := hstep
      _ = M₁ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by
          rw [integral_const_mul]; change M₁ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * sun_velMass = M₁ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)
          dsimp [I]; ring
  have hδD_sup : ∀ y : Pos, ‖spatialDensityDeriv (fd N) t y - spatialDensityDeriv f t y‖ ≤ M₁ * I := by
    intro y; have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc _ ≤ M₁ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hδD_bound y
      _ ≤ M₁ * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hM₁ hI0)
      _ = M₁ * I := mul_one _
  have hδD_int : Integrable (fun y : Pos => spatialDensityDeriv (fd N) t y - spatialDensityDeriv f t y) (volume : Measure Pos) := by
    have hmeas : AEStronglyMeasurable (fun y : Pos => spatialDensityDeriv (fd N) t y - spatialDensityDeriv f t y) volume := by
      have hfun1 : spatialDensityDeriv (fd N) t = fderiv ℝ (fun x : Pos => spatialDensity (fd N) t x) := by
        funext y; exact (hρd_has y).fderiv.symm
      have hfun2 : spatialDensityDeriv f t = fderiv ℝ (fun x : Pos => spatialDensity f t x) := by
        funext y; exact (hρ_has y).fderiv.symm
      rw [hfun1, hfun2]; exact (((measurable_fderiv ℝ (fun x : Pos => spatialDensity (fd N) t x)).sub (measurable_fderiv ℝ (fun x : Pos => spatialDensity f t x)))).aestronglyMeasurable
    have hmaj : Integrable (fun y : Pos => (M₁ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul (M₁ * I)
    refine hmaj.mono' hmeas ?_; exact Filter.Eventually.of_forall fun y => by { simpa [mul_assoc] using hδD_bound y }
  have hδD_L1 : ∫ y : Pos, ‖spatialDensityDeriv (fd N) t y - spatialDensityDeriv f t y‖ ≤ M₁ * I ^ 2 := by
    have hmaj : Integrable (fun y : Pos => (M₁ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul (M₁ * I)
    have hstep := integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj (Filter.Eventually.of_forall fun y => by simpa [mul_assoc] using hδD_bound y)
    have hcalc : (∫ y : Pos, (M₁ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) = M₁ * I ^ 2 := by
      rw [integral_const_mul]; change M₁ * I * sun_velMass = M₁ * I ^ 2
      dsimp [I]; ring
    exact hstep.trans_eq hcalc
  have hKdiff_int : Integrable (fun z : Pos => ‖K z - rieszKernel 2 z‖) (volume : Measure Pos) := by
    have hbase := integrable_rieszKernel_two_ball_indicator (2 * d); have hmeas : AEStronglyMeasurable (fun z : Pos => ‖K z - rieszKernel 2 z‖) (volume : Measure Pos) := ((hKmeas.sub (pr_rieszKernel_measurable 2)).norm).aestronglyMeasurable
    refine hbase.mono' hmeas ?_; exact Filter.Eventually.of_forall fun z => by { simpa [K, Real.norm_eq_abs] using norm_regularisedKernel_two_sub_le h.cutoff hdpos z }
  have hρd_sup : ∀ y : Pos, ‖spatialDensity (fd N) t y‖ ≤ Mρf := by
    intro y; have hb := sun_spatialDensity_bound_of_weight8 (B.decay_nonneg 0 8) hfd_val8 y
    have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc _ ≤ B.decay 0 8 * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hb
      _ ≤ B.decay 0 8 * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (B.decay_nonneg 0 8) hI0)
      _ = Mρf := by simp [Mρf, mul_one]
  have hDρd_sup : ∀ y : Pos, ‖spatialDensityDeriv (fd N) t y‖ ≤ MDf := by
    intro y; have hb := sun_spatialDensityDeriv_norm_le_weight12 hreg_fd ht (B.decay_nonneg 1 12) hfd_der12 y
    have hle : (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc _ ≤ B.decay 1 12 * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hb
      _ ≤ B.decay 1 12 * I * 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg (B.decay_nonneg 1 12) hI0)
      _ = MDf := by simp [MDf, mul_one]
  have hval_bound : ∀ x : Pos, ‖kernelRieszField K (fd N) t x - kernelRieszField (rieszKernel 2) f t x‖ ≤ (C0 + Mρf * CKdiff) * (d + M₀) := by
    intro x; let ρd : Pos → ℝ := spatialDensity (fd N) t
    let δρ : Pos → ℝ := fun y => ρd y - ρ y; have hI1 : Integrable (fun y : Pos => ρd y • K (x - y)) (volume : Measure Pos) := (h.regularised.classical N).field_integrable t ht x
    have hI2 : Integrable (fun y : Pos => ρ y • rieszKernel 2 (x - y)) (volume : Measure Pos) := (h.limiting.classical.field_integrable t ht x); have hI3 : Integrable (fun y : Pos => ρ y • K (x - y)) (volume : Measure Pos) := sun_integrable_smul_kernel_shift hKle hKmeas hρ_int hMρf0 hρ_sup x
    have hdec : kernelRieszField K (fd N) t x - kernelRieszField (rieszKernel 2) f t x = (∫ y : Pos, δρ y • K (x - y)) + ∫ y : Pos, ρ y • (K (x - y) - rieszKernel 2 (x - y)) := by
      change (∫ y : Pos, ρd y • K (x - y)) - (∫ y : Pos, ρ y • rieszKernel 2 (x - y)) = _; have ha : (∫ y : Pos, ρd y • K (x - y)) - (∫ y : Pos, ρ y • K (x - y)) = ∫ y : Pos, δρ y • K (x - y) := by
        rw [← integral_sub hI1 hI3]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
          simp [δρ, ρd, sub_smul])
      have hb : (∫ y : Pos, ρ y • K (x - y)) - (∫ y : Pos, ρ y • rieszKernel 2 (x - y)) = ∫ y : Pos, ρ y • (K (x - y) - rieszKernel 2 (x - y)) := by
        rw [← integral_sub hI3 hI2]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [smul_sub])
      calc _ = ((∫ y : Pos, ρd y • K (x - y)) - (∫ y : Pos, ρ y • K (x - y))) + ((∫ y : Pos, ρ y • K (x - y)) - (∫ y : Pos, ρ y • rieszKernel 2 (x - y))) := by abel
        _ = _ := by rw [ha, hb]
    have hterm1 := sun_conv_kernel_bound hKle hKmeas hδρ_int (mul_nonneg hM₀ hI0) (mul_nonneg hM₀ (sq_nonneg I)) hδρ_sup hδρ_L1 x; have hterm2 : ‖∫ y : Pos, ρ y • (K (x - y) - rieszKernel 2 (x - y))‖ ≤ Mρf * (d * CKdiff) := by
      have hmaj0 : Integrable (fun z : Pos => Mρf * ‖K z - rieszKernel 2 z‖) (volume : Measure Pos) := hKdiff_int.const_mul Mρf; have hmaj_shift : Integrable (fun y : Pos => Mρf * ‖K (x - y) - rieszKernel 2 (x - y)‖) (volume : Measure Pos) := by
        have := hmaj0.comp_sub_left x; refine this.congr (Filter.Eventually.of_forall fun y => ?_)
        simp
      have hstep := (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (f := fun y : Pos => ‖ρ y • (K (x - y) - rieszKernel 2 (x - y))‖) (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj_shift (Filter.Eventually.of_forall fun y => by
            change ‖ρ y • (K (x - y) - rieszKernel 2 (x - y))‖ ≤ _; rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hρ_sup y) (norm_nonneg _)))
      have heq : (∫ y : Pos, Mρf * ‖K (x - y) - rieszKernel 2 (x - y)‖) = Mρf * ∫ z : Pos, ‖K z - rieszKernel 2 z‖ := by
        rw [integral_const_mul]; congr 1
        exact integral_sub_left_eq_self (fun z : Pos => ‖K z - rieszKernel 2 z‖) (volume : Measure Pos) x
      rw [heq] at hstep; exact hstep.trans (mul_le_mul_of_nonneg_left (sun_kernel_diff_L1_le h.cutoff hdpos) hMρf0)
    have ht1 : ‖∫ y : Pos, δρ y • K (x - y)‖ ≤ C0 * M₀ := by
      have h := hterm1; have hEq : Knear * (M₀ * I) + Bfar * (M₀ * I ^ 2) = C0 * M₀ := by { simp [C0, Knear, Bfar]; ring }
      rw [hEq] at h; simpa [δρ, ρd] using h
    have ht2 : ‖∫ y : Pos, ρ y • (K (x - y) - rieszKernel 2 (x - y))‖ ≤ (Mρf * CKdiff) * d := by { simpa [mul_assoc, mul_left_comm, mul_comm] using hterm2 }
    rw [hdec]; refine (norm_add_le _ _).trans ?_
    have hsum : C0 * M₀ + (Mρf * CKdiff) * d ≤ (C0 + Mρf * CKdiff) * (d + M₀) := by
      have h1 := mul_nonneg hC00 hd0; have h2 := mul_nonneg (mul_nonneg hMρf0 hCKdiff0) hM₀
      nlinarith
    exact (add_le_add ht1 ht2).trans hsum
  have hderiv_unit : ∀ x : Pos, ∀ v : Pos, ‖v‖ ≤ 1 → ‖(rkFieldDeriv 2 χ d (fd N) t x - rieszFieldDeriv 2 f t x) v‖ ≤ (C0 + MDf * CKdiff) * (d + M₁) := by
    intro x v hv1; let Dρd : Pos → (Pos →L[ℝ] ℝ) := spatialDensityDeriv (fd N) t
    let δD : Pos → (Pos →L[ℝ] ℝ) := fun y => Dρd y - Dρ y; have hw_d : (rkFieldDeriv 2 χ d (fd N) t x) v = ∫ z : Pos, (Dρd (x - z) v) • K z ∂(volume : Measure Pos) := sun_rkFieldDeriv_eq_weak h.cutoff hdpos (mul_nonneg (B.decay_nonneg 0 8) hI0) (mul_nonneg (B.decay_nonneg 1 12) hI0) hρd_has hρd_int hDρd_int hρd_sup hDρd_sup x v
    have hw_f : (rieszFieldDeriv 2 f t x) v = ∫ z : Pos, (Dρ (x - z) v) • rieszKernel 2 z ∂(volume : Measure Pos) := sun_rieszFieldDeriv_eq_weak h.limiting.toSoftProfileCoulomb ht (mul_nonneg (B.decay_nonneg 0 8) hI0) (mul_nonneg (B.decay_nonneg 1 12) hI0) hρ_int hDρ_int hρ_sup hDρ_sup x v; have hδDv_int : Integrable (fun y : Pos => δD y v) (volume : Measure Pos) := by
      have hcontEval : Continuous fun A : Pos →L[ℝ] ℝ => A v := continuous_eval_const v; have hmaj := hδD_int.norm.mul_const ‖v‖
      refine hmaj.mono' (f := fun y : Pos => δD y v) (hcontEval.comp_aestronglyMeasurable hδD_int.aestronglyMeasurable) ?_; exact Filter.Eventually.of_forall fun y => by { simpa using ContinuousLinearMap.le_opNorm (δD y) v }
    have hDρd_eval_int : Integrable (fun y : Pos => Dρd y v) (volume : Measure Pos) := by
      have hcontEval : Continuous fun A : Pos →L[ℝ] ℝ => A v := continuous_eval_const v; have hmaj := hDρd_int.norm.mul_const ‖v‖
      refine hmaj.mono' (f := fun y : Pos => Dρd y v) (hcontEval.comp_aestronglyMeasurable hDρd_int.aestronglyMeasurable) ?_; exact Filter.Eventually.of_forall fun y => by { simpa using ContinuousLinearMap.le_opNorm (Dρd y) v }
    have hDρ_eval_int : Integrable (fun y : Pos => Dρ y v) (volume : Measure Pos) := by
      have hcontEval : Continuous fun A : Pos →L[ℝ] ℝ => A v := continuous_eval_const v; have hmaj := hDρ_int.norm.mul_const ‖v‖
      refine hmaj.mono' (f := fun y : Pos => Dρ y v) (hcontEval.comp_aestronglyMeasurable hDρ_int.aestronglyMeasurable) ?_; exact Filter.Eventually.of_forall fun y => by { simpa using ContinuousLinearMap.le_opNorm (Dρ y) v }
    have hshift_d : (∫ z : Pos, (Dρd (x - z) v) • K z) = ∫ y : Pos, (Dρd y v) • K (x - y) := by { simpa using integral_sub_left_eq_self (fun y : Pos => (Dρd y v) • K (x - y)) (volume : Measure Pos) x }
    have hshift_f : (∫ z : Pos, (Dρ (x - z) v) • rieszKernel 2 z) = ∫ y : Pos, (Dρ y v) • rieszKernel 2 (x - y) := by { simpa using integral_sub_left_eq_self (fun y : Pos => (Dρ y v) • rieszKernel 2 (x - y)) (volume : Measure Pos) x }
    have hDρd_v : ∀ y : Pos, ‖Dρd y v‖ ≤ MDf := fun y => by
      have h1 : ‖Dρd y v‖ ≤ MDf * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hDρd_sup y) (norm_nonneg v))
      calc ‖Dρd y v‖ ≤ MDf * ‖v‖ := h1
        _ ≤ MDf * 1 := mul_le_mul_of_nonneg_left hv1 hMDf0
        _ = MDf := mul_one _
    have hDρ_v : ∀ y : Pos, ‖Dρ y v‖ ≤ MDf := fun y => by
      have h1 : ‖Dρ y v‖ ≤ MDf * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hDρ_sup y) (norm_nonneg v))
      calc ‖Dρ y v‖ ≤ MDf * ‖v‖ := h1
        _ ≤ MDf * 1 := mul_le_mul_of_nonneg_left hv1 hMDf0
        _ = MDf := mul_one _
    have hdiff : (rkFieldDeriv 2 χ d (fd N) t x) v - (rieszFieldDeriv 2 f t x) v = (∫ y : Pos, (δD y v) • K (x - y)) + ∫ y : Pos, (Dρ y v) • (K (x - y) - rieszKernel 2 (x - y)) := by
      rw [hw_d, hw_f, hshift_d, hshift_f]; have him1 : Integrable (fun y : Pos => (Dρd y v) • K (x - y)) (volume : Measure Pos) := sun_integrable_smul_kernel_shift hKle hKmeas hDρd_eval_int hMDf0 hDρd_v x
      have him2 : Integrable (fun y : Pos => (Dρ y v) • K (x - y)) (volume : Measure Pos) := sun_integrable_smul_kernel_shift hKle hKmeas hDρ_eval_int hMDf0 hDρ_v x; have him3 : Integrable (fun y : Pos => (Dρ y v) • rieszKernel 2 (x - y)) (volume : Measure Pos) := sun_integrable_smul_kernel_shift (K := rieszKernel 2) (fun z => le_rfl) (pr_rieszKernel_measurable 2) hDρ_eval_int hMDf0 hDρ_v x
      have ha : (∫ y : Pos, (Dρd y v) • K (x - y)) - (∫ y : Pos, (Dρ y v) • K (x - y)) = ∫ y : Pos, (δD y v) • K (x - y) := by
        rw [← integral_sub him1 him2]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp [δD, sub_smul]
      have hb : (∫ y : Pos, (Dρ y v) • K (x - y)) - (∫ y : Pos, (Dρ y v) • rieszKernel 2 (x - y)) = ∫ y : Pos, (Dρ y v) • (K (x - y) - rieszKernel 2 (x - y)) := by
        rw [← integral_sub him2 him3]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp [smul_sub]
      calc _ = ((∫ y : Pos, (Dρd y v) • K (x - y)) - (∫ y : Pos, (Dρ y v) • K (x - y))) + ((∫ y : Pos, (Dρ y v) • K (x - y)) - (∫ y : Pos, (Dρ y v) • rieszKernel 2 (x - y))) := by abel
        _ = _ := by rw [ha, hb]
    have hsupv : ∀ y : Pos, ‖δD y v‖ ≤ M₁ * I := fun y => by
      have h1 : ‖δD y v‖ ≤ (M₁ * I) * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hδD_sup y) (norm_nonneg v))
      calc ‖δD y v‖ ≤ (M₁ * I) * ‖v‖ := h1
        _ ≤ (M₁ * I) * 1 := mul_le_mul_of_nonneg_left hv1 (mul_nonneg hM₁ hI0)
        _ = M₁ * I := mul_one _
    have hL1v : ∫ y : Pos, ‖δD y v‖ ≤ M₁ * I ^ 2 := by
      have hmaj : Integrable (fun y : Pos => (M₁ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul (M₁ * I)
      have hstep := integral_mono_of_nonneg (f := fun y : Pos => ‖δD y v‖) (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj (Filter.Eventually.of_forall fun y => by
          have h1 : ‖δD y v‖ ≤ ‖δD y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
          calc ‖δD y v‖ ≤ ‖δD y‖ * ‖v‖ := h1
            _ ≤ ‖δD y‖ * 1 := mul_le_mul_of_nonneg_left hv1 (norm_nonneg _)
            _ = ‖δD y‖ := mul_one _
            _ ≤ M₁ * I * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := hδD_bound y)
      have hcalc : (∫ y : Pos, (M₁ * I) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) = M₁ * I ^ 2 := by
        rw [integral_const_mul]; change M₁ * I * sun_velMass = M₁ * I ^ 2
        dsimp [I]; ring
      exact hstep.trans_eq hcalc
    have htermA := sun_conv_kernel_bound hKle hKmeas hδDv_int (mul_nonneg hM₁ hI0) (mul_nonneg hM₁ (sq_nonneg I)) hsupv hL1v x; have htermB : ‖∫ y : Pos, (Dρ y v) • (K (x - y) - rieszKernel 2 (x - y))‖ ≤ MDf * (d * CKdiff) := by
      have hmaj0 : Integrable (fun z : Pos => MDf * ‖K z - rieszKernel 2 z‖) (volume : Measure Pos) := hKdiff_int.const_mul MDf; have hmaj_shift : Integrable (fun y : Pos => MDf * ‖K (x - y) - rieszKernel 2 (x - y)‖) (volume : Measure Pos) := by
        have := hmaj0.comp_sub_left x; refine this.congr (Filter.Eventually.of_forall fun y => ?_)
        simp
      have hstep := (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (f := fun y : Pos => ‖(Dρ y v) • (K (x - y) - rieszKernel 2 (x - y))‖) (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj_shift (Filter.Eventually.of_forall fun y => by
            change ‖(Dρ y v) • (K (x - y) - rieszKernel 2 (x - y))‖ ≤ _; rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hDρ_v y) (norm_nonneg _)))
      have heq : (∫ y : Pos, MDf * ‖K (x - y) - rieszKernel 2 (x - y)‖) = MDf * ∫ z : Pos, ‖K z - rieszKernel 2 z‖ := by
        rw [integral_const_mul]; congr 1
        exact integral_sub_left_eq_self (fun z : Pos => ‖K z - rieszKernel 2 z‖) (volume : Measure Pos) x
      rw [heq] at hstep; exact hstep.trans (mul_le_mul_of_nonneg_left (sun_kernel_diff_L1_le h.cutoff hdpos) hMDf0)
    have htA : ‖∫ y : Pos, (δD y v) • K (x - y)‖ ≤ C0 * M₁ := by
      have h := htermA; have hEq : Knear * (M₁ * I) + Bfar * (M₁ * I ^ 2) = C0 * M₁ := by { simp [C0, Knear, Bfar]; ring }
      rw [hEq] at h; exact h
    have htB : ‖∫ y : Pos, (Dρ y v) • (K (x - y) - rieszKernel 2 (x - y))‖ ≤ (MDf * CKdiff) * d := by { simpa [CKdiff, mul_assoc, mul_left_comm, mul_comm] using htermB }
    change ‖(rkFieldDeriv 2 χ d (fd N) t x) v - (rieszFieldDeriv 2 f t x) v‖ ≤ _; rw [hdiff]
    refine (norm_add_le _ _).trans ?_; have hsum : C0 * M₁ + (MDf * CKdiff) * d ≤ (C0 + MDf * CKdiff) * (d + M₁) := by
      have h1 : 0 ≤ C0 * d := mul_nonneg hC00 hd0; have h2 : 0 ≤ MDf * CKdiff * M₁ := mul_nonneg (mul_nonneg hMDf0 hCKdiff0) hM₁
      nlinarith
    exact (add_le_add htA htB).trans hsum
  constructor
  · intro x
    have := hval_bound x; have hle : (C0 + Mρf * CKdiff) * (d + M₀) ≤ (C0 + Mρf * CKdiff + (C0 + MDf * CKdiff)) * (d + M₀) := by
      have hpos : 0 ≤ d + M₀ := by linarith
      have hc : C0 + Mρf * CKdiff ≤ C0 + Mρf * CKdiff + (C0 + MDf * CKdiff) := by
        have h2 : 0 ≤ C0 + MDf * CKdiff := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right hc hpos
    have hfin : (C0 + Mρf * CKdiff + (C0 + MDf * CKdiff)) * (d + M₀) = (C0 + Mρf * CKdiff + (C0 + MDf * CKdiff)) * (softCutoffScale σ N + M₀) := rfl; exact this.trans (hle.trans_eq hfin)
  · intro x
    let C : ℝ := C0 + Mρf * CKdiff + (C0 + MDf * CKdiff); have hCnonneg : 0 ≤ C := by dsimp [C]; positivity
    have hCd : 0 ≤ (C0 + MDf * CKdiff) * (d + M₁) := mul_nonneg (by positivity) (by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCnonneg (by linarith)) (fun v => ?_)
    by_cases hv0 : v = 0
    · subst v; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : Pos := (‖v‖)⁻¹ • v; have hw1 : ‖w‖ ≤ 1 := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn)]
        have hmul : ‖v‖⁻¹ * ‖v‖ = 1 := inv_mul_cancel₀ hvn.ne'; rw [hmul]
      have hLw := hderiv_unit x w hw1; have hvveq : ‖v‖ • w = v := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
      let L := rkFieldDeriv 2 χ d (fd N) t x - rieszFieldDeriv 2 f t x; have hval : ‖L v‖ = ‖v‖ * ‖L w‖ := by
        calc ‖L v‖ = ‖L (‖v‖ • w)‖ := by rw [hvveq]
          _ = ‖‖v‖ • L w‖ := by rw [map_smul]
          _ = ‖v‖ * ‖L w‖ := by { rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)] }
      rw [hval]; have hCge : C0 + MDf * CKdiff ≤ C := by
        dsimp [C]; have : 0 ≤ C0 + Mρf * CKdiff := by positivity
        linarith
      have hLwC : ‖L w‖ ≤ C * (d + M₁) := hLw.trans (mul_le_mul_of_nonneg_right hCge (by linarith))
      calc ‖v‖ * ‖L w‖ ≤ ‖v‖ * (C * (d + M₁)) := mul_le_mul_of_nonneg_left hLwC (norm_nonneg v)
        _ = C * (d + M₁) * ‖v‖ := by ring
end RieszChaos.ProofsB.SoftUniform
