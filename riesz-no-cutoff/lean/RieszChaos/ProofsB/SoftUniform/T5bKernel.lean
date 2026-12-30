module
public import RieszChaos.ProofsB.SoftUniform.T1aTaylor
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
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
lemma sun_weight12_norm_le {z : Phase} {v M : ℝ} (h : japaneseBracket z ^ 12 * ‖v‖ ≤ M) : ‖v‖ ≤ M * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  have hq : 0 < 1 + phaseNormSq z := by
    have := phaseNormSq_nonneg z; linarith
  have hpow : japaneseBracket z ^ 12 = (1 + phaseNormSq z) ^ (6 : ℕ) := by
    have h2 := japaneseBracket_sq z
    calc japaneseBracket z ^ 12 = (japaneseBracket z ^ 2) ^ 6 := by ring
      _ = (1 + phaseNormSq z) ^ 6 := by rw [h2]
  rw [hpow] at h; have h46 : (1 + phaseNormSq z) ^ (4 : ℕ) ≤ (1 + phaseNormSq z) ^ (6 : ℕ) := by
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + phaseNormSq z by
      have := phaseNormSq_nonneg z; linarith) (by norm_num)
  have hmul : (1 + phaseNormSq z) ^ (4 : ℕ) * ‖v‖ ≤ M := by { exact (mul_le_mul_of_nonneg_right h46 (norm_nonneg v)).trans h }
  have hpos4 : 0 < (1 + phaseNormSq z) ^ (4 : ℕ) := by positivity
  have hdiv : ‖v‖ ≤ M / (1 + phaseNormSq z) ^ (4 : ℕ) := by
    rw [le_div_iff₀ hpos4]; simpa [mul_comm] using hmul
  rw [div_eq_mul_inv] at hdiv; refine hdiv.trans_eq ?_
  congr 1; rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le, Real.rpow_natCast]
lemma sun_weight12_abs_le {z : Phase} {v M : ℝ} (h : japaneseBracket z ^ 12 * |v| ≤ M) : |v| ≤ M * (1 + phaseNormSq z) ^ (-4 : ℝ) := by { simpa [Real.norm_eq_abs] using sun_weight12_norm_le (z := z) (v := v) (M := M) h }
lemma sun_weight8_norm_le_factor {z : Phase} {v M : ℝ} (hM : 0 ≤ M) (h : japaneseBracket z ^ 8 * ‖v‖ ≤ M) : ‖v‖ ≤ M * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := by
  have hq : 0 < 1 + phaseNormSq z := by { have := phaseNormSq_nonneg z; linarith }
  have hpow : japaneseBracket z ^ 8 = (1 + phaseNormSq z) ^ (4 : ℕ) := by
    have h2 := japaneseBracket_sq z
    calc japaneseBracket z ^ 8 = (japaneseBracket z ^ 2) ^ 4 := by ring
      _ = (1 + phaseNormSq z) ^ 4 := by rw [h2]
  rw [hpow] at h; have hpos4 : 0 < (1 + phaseNormSq z) ^ (4 : ℕ) := by positivity
  have hdiv : ‖v‖ ≤ M / (1 + phaseNormSq z) ^ (4 : ℕ) := by
    rw [le_div_iff₀ hpos4]; simpa [mul_comm] using h
  have hrpow : ‖v‖ ≤ M * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
    rw [div_eq_mul_inv] at hdiv; refine hdiv.trans_eq ?_
    congr 1; rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq.le, Real.rpow_natCast]
  have hfac := one_add_phaseNormSq_rpow_neg_four_le z.1 z.2
  calc ‖v‖ ≤ M * (1 + phaseNormSq z) ^ (-4 : ℝ) := hrpow
    _ ≤ M * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hfac hM
    _ = M * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := by ring
lemma sun_weight12_norm_le_factor {z : Phase} {v M : ℝ} (hM : 0 ≤ M) (h : japaneseBracket z ^ 12 * ‖v‖ ≤ M) : ‖v‖ ≤ M * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := by
  have h1 := sun_weight12_norm_le h; have h2 := one_add_phaseNormSq_rpow_neg_four_le z.1 z.2
  calc ‖v‖ ≤ M * (1 + phaseNormSq z) ^ (-4 : ℝ) := h1
    _ ≤ M * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hM
    _ = M * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := by ring
lemma sun_integrable_phase_product : Integrable (fun z : Phase => (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Phase) := by
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hprod : Integrable (fun z : Pos × Pos => (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) ((volume : Measure Pos).prod (volume : Measure Pos)) := h2.mul_prod h2; simpa [Measure.volume_eq_prod] using hprod
noncomputable def sun_velMass : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)
lemma sun_velMass_nonneg : 0 ≤ sun_velMass := integral_nonneg fun v => by positivity
lemma sun_velMass_integrable : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
lemma sun_regularisedKernel_norm_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 ≤ d) (z : Pos) : ‖regularisedKernel 2 χ d z‖ ≤ ‖rieszKernel 2 z‖ := by
  by_cases hdpos : 0 < d
  · rw [regularisedKernel_of_pos hdpos, norm_smul, Real.norm_eq_abs]
    have hmem : |1 - χ (‖z‖ / d)| ≤ 1 := by
      have h0 : 0 ≤ ‖z‖ / d := div_nonneg (norm_nonneg z) hdpos.le; have h := hχ.mem_Icc h0
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    exact mul_le_of_le_one_left (norm_nonneg _) hmem
  · have hd0 : d = 0 := le_antisymm (le_of_not_gt hdpos) hd; subst hd0; simp [regularisedKernel]
lemma sun_conv_kernel_bound {K : Pos → Pos} (hK : ∀ z : Pos, ‖K z‖ ≤ ‖rieszKernel 2 z‖) (hKm : Measurable K) {u : Pos → ℝ} (hu_int : Integrable u (volume : Measure Pos)) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hu_sup : ∀ y : Pos, ‖u y‖ ≤ A) (hu_L1 : ∫ y : Pos, ‖u y‖ ≤ B) (x : Pos) : ‖∫ y : Pos, u y • K (x - y) ∂(volume : Measure Pos)‖ ≤ (∫ z : Pos, ‖rkNear 2 z‖) * A + (Classical.choose (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))) * B := by
  let Bfar : ℝ := Classical.choose (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))
  have hBfar0 : 0 ≤ Bfar := (Classical.choose_spec (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).1
  have hBfar : ∀ z : Pos, ‖rkFar 2 z‖ ≤ Bfar := (Classical.choose_spec (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).2
  have hnear_int : Integrable (fun y : Pos => ‖rkNear 2 (x - y)‖) (volume : Measure Pos) := by
    have h := (integrable_rkNear (α := 2) (by norm_num : (2 : ℝ) < 3)).norm.comp_sub_left x
    simpa [Function.comp_def] using h
  have hnear_u_int : Integrable (fun y : Pos => ‖u y‖ * ‖rkNear 2 (x - y)‖) (volume : Measure Pos) := by
    refine (hnear_int.const_mul A).mono' ?_ ?_
    · exact (hu_int.norm.aestronglyMeasurable.mul hnear_int.aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun y => ?_; have hle := mul_le_mul_of_nonneg_right (hu_sup y) (norm_nonneg (rkNear 2 (x - y))); rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg (u y)) (norm_nonneg (rkNear 2 (x - y))))]
  have hfar_u_int : Integrable (fun y : Pos => ‖u y‖ * Bfar) (volume : Measure Pos) := hu_int.norm.mul_const Bfar; have hmaj_int : Integrable (fun y : Pos => ‖u y‖ * ‖rkNear 2 (x - y)‖ + ‖u y‖ * Bfar) (volume : Measure Pos) := hnear_u_int.add hfar_u_int
  have hstep : ‖∫ y : Pos, u y • K (x - y) ∂(volume : Measure Pos)‖ ≤ ∫ y : Pos, (‖u y‖ * ‖rkNear 2 (x - y)‖ + ‖u y‖ * Bfar) ∂(volume : Measure Pos) := by
    refine (norm_integral_le_integral_norm _).trans ?_; refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj_int ?_
    refine Filter.Eventually.of_forall fun y => ?_; change ‖u y • K (x - y)‖ ≤ _
    rw [norm_smul]; have hKle : ‖K (x - y)‖ ≤ ‖rkNear 2 (x - y)‖ + Bfar := by
      calc ‖K (x - y)‖ ≤ ‖rieszKernel 2 (x - y)‖ := hK _
        _ = ‖rkNear 2 (x - y) + rkFar 2 (x - y)‖ := by rw [rkNear_add_rkFar]
        _ ≤ ‖rkNear 2 (x - y)‖ + ‖rkFar 2 (x - y)‖ := norm_add_le _ _
        _ ≤ ‖rkNear 2 (x - y)‖ + Bfar := by gcongr; exact hBfar _
    calc ‖u y‖ * ‖K (x - y)‖ ≤ ‖u y‖ * (‖rkNear 2 (x - y)‖ + Bfar) := mul_le_mul_of_nonneg_left hKle (norm_nonneg _)
      _ = ‖u y‖ * ‖rkNear 2 (x - y)‖ + ‖u y‖ * Bfar := mul_add _ _ _
  have hsplit : ∫ y : Pos, (‖u y‖ * ‖rkNear 2 (x - y)‖ + ‖u y‖ * Bfar) ∂(volume : Measure Pos) = (∫ y : Pos, ‖u y‖ * ‖rkNear 2 (x - y)‖) + ∫ y : Pos, ‖u y‖ * Bfar := integral_add hnear_u_int hfar_u_int; have hnear_eq : (∫ y : Pos, ‖rkNear 2 (x - y)‖) = ∫ z : Pos, ‖rkNear 2 z‖ := integral_sub_left_eq_self (fun z : Pos => ‖rkNear 2 z‖) (volume : Measure Pos) x
  have hnear_le : (∫ y : Pos, ‖u y‖ * ‖rkNear 2 (x - y)‖) ≤ (∫ z : Pos, ‖rkNear 2 z‖) * A := by
    have hmaj := hnear_int.const_mul A; have := integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmaj (Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_right (hu_sup y) (norm_nonneg _))
    rw [integral_const_mul, hnear_eq] at this; simpa [mul_comm] using this
  have hfar_eq : (∫ y : Pos, ‖u y‖ * Bfar) = (∫ y : Pos, ‖u y‖) * Bfar := by { exact integral_mul_const Bfar (fun y : Pos => ‖u y‖) }
  have hfar_le : (∫ y : Pos, ‖u y‖ * Bfar) ≤ B * Bfar := by
    rw [hfar_eq]; exact mul_le_mul_of_nonneg_right hu_L1 hBfar0
  calc ‖∫ y : Pos, u y • K (x - y) ∂(volume : Measure Pos)‖ ≤ (∫ y : Pos, ‖u y‖ * ‖rkNear 2 (x - y)‖) + ∫ y : Pos, ‖u y‖ * Bfar := hstep.trans_eq hsplit
    _ ≤ (∫ z : Pos, ‖rkNear 2 z‖) * A + B * Bfar := add_le_add hnear_le hfar_le
    _ = (∫ z : Pos, ‖rkNear 2 z‖) * A + (Classical.choose (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))) * B := by { rw [mul_comm B Bfar] }
theorem sun_kernel_diff_L1_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) : ∫ z : Pos, ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖ ∂(volume : Measure Pos) ≤ d * ∫ u : Pos in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖ := by
  calc ∫ z : Pos, ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖ ∂(volume : Measure Pos) ≤ tailBallR d := integral_rieszKernel_cutoff_diff_le hχ hd
    _ = d * ∫ u : Pos in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖ := tailBallR_eq d hd
lemma sun_spatialDensity_norm_le {g : ℝ → Phase → ℝ} {t : ℝ} {M : ℝ} (hM : 0 ≤ M) {x : Pos} (hpt : ∀ v : Pos, ‖g t (x, v)‖ ≤ M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) : ‖spatialDensity g t x‖ ≤ M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  have hcoef : 0 ≤ M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by positivity
  have hmaj : Integrable (fun v : Pos => M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
    have := sun_velMass_integrable.const_mul (M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)); simpa [mul_assoc] using this
  have hstep : ‖spatialDensity g t x‖ ≤ ∫ v : Pos, M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos) := by
    refine (norm_integral_le_integral_norm _).trans ?_; refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _) hmaj ?_
    exact Filter.Eventually.of_forall hpt
  calc ‖spatialDensity g t x‖ ≤ ∫ v : Pos, M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos) := hstep
    _ = M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * sun_velMass := by
        rw [integral_const_mul]; rfl
    _ = M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by ring
lemma sun_spatialDensity_norm_le_weight12 {g : ℝ → Phase → ℝ} {t : ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z : Phase, japaneseBracket z ^ 12 * |g t z| ≤ M) (x : Pos) : ‖spatialDensity g t x‖ ≤ M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  refine sun_spatialDensity_norm_le hM ?_; intro v
  have h1 := sun_weight12_norm_le_factor (z := ((x, v) : Phase)) (v := g t (x, v)) (M := M) hM (by simpa [Real.norm_eq_abs] using h (x, v))
  simpa using h1
lemma sun_phase_L1_le {h : Phase → ℝ} {M : ℝ} (hM : 0 ≤ M) (hpt : ∀ z : Phase, ‖h z‖ ≤ M * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) : ∫ z : Phase, ‖h z‖ ≤ M * sun_velMass ^ 2 := by
  have hmaj : Integrable (fun z : Phase => M * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))) (volume : Measure Phase) := sun_integrable_phase_product.const_mul M; have hstep : ∫ z : Phase, ‖h z‖ ≤ ∫ z : Phase, M * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Phase) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg _) hmaj ?_; exact Filter.Eventually.of_forall fun z => by
      have := hpt z
      calc ‖h z‖ ≤ M * (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) := this
        _ = M * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := by ring
  have hprod : ∫ z : Phase, M * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) ∂(volume : Measure Phase) = M * sun_velMass ^ 2 := by
    rw [integral_const_mul]; have hz : (∫ z : Phase, (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Phase)) = sun_velMass ^ 2 := by
      rw [show (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) from Measure.volume_eq_prod (Pos) (Pos)]; have hmul := integral_prod_mul (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
      simpa [sun_velMass, pow_two] using hmul
    rw [hz]
  exact hstep.trans_eq hprod
lemma sun_spatialDensity_hasFDerivAt {T0 : ℝ} {g : ℝ → Phase → ℝ} (hreg : SoftRegularity T0 g) {t : ℝ} (ht : t ∈ softTimeInterval T0) {M : ℝ} (hM : 0 ≤ M) (hder : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (g t) z‖ ≤ M) (x : Pos) : HasFDerivAt (fun x' : Pos => spatialDensity g t x') (spatialDensityDeriv g t x) x := by
  let F : Pos → Pos → ℝ := fun x' v => g t (x', v); let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x' v => (fderiv ℝ (g t) (x', v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)
  let bound : Pos → ℝ := fun v => M * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ); have hbound_int : Integrable bound (volume : Measure Pos) := by
    have := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul M
    simpa [bound] using this
  have hslice_cont : Continuous (g t) := (hreg.slice_contDiff t ht).continuous; have hFderiv_cont : Continuous (fun z : Phase => fderiv ℝ (g t) z) := (hreg.slice_contDiff t ht).continuous_fderiv (by simp)
  have hF'_cont : Continuous (fun v : Pos => F' x v) := by
    have h1 : Continuous (fun v : Pos => fderiv ℝ (g t) (x, v)) := hFderiv_cont.comp (continuous_const.prodMk continuous_id); exact h1.clm_comp continuous_const
  have hF'_bound : ∀ x' v : Pos, ‖F' x' v‖ ≤ bound v := by
    intro x' v; have hcomp : ‖F' x' v‖ ≤ ‖fderiv ℝ (g t) (x', v)‖ := by
      calc ‖F' x' v‖ ≤ ‖fderiv ℝ (g t) (x', v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (g t) (x', v)‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
        _ = ‖fderiv ℝ (g t) (x', v)‖ := mul_one _
    have h2 := sun_weight12_norm_le_factor (z := ((x', v) : Phase)) (v := ‖fderiv ℝ (g t) (x', v)‖) (M := M) hM (by simpa using hder (x', v))
    have h2' : ‖fderiv ℝ (g t) (x', v)‖ ≤ M * (1 + ‖x'‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by { simpa using h2 }
    have h3 : (1 + ‖x'‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖x'‖ ^ 2 := by linarith [sq_nonneg ‖x'‖]
      simpa using Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-2 : ℝ) ≤ 0)
    calc ‖F' x' v‖ ≤ ‖fderiv ℝ (g t) (x', v)‖ := hcomp
      _ ≤ M * (1 + ‖x'‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := h2'
      _ ≤ M * 1 * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by gcongr
      _ = bound v := by simp [bound]
  obtain ⟨Cval, hCval0, hCval⟩ := hreg.rapid_decay 0 (by norm_num) 8
  have hslice_int : Integrable (fun v : Pos => g t (x, v)) (volume : Measure Pos) := by
    have hmaj : Integrable (fun v : Pos => Cval * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
      have := sun_velMass_integrable.const_mul (Cval * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)); simpa [mul_assoc] using this
    refine hmaj.mono' ?_ ?_
    · exact (hslice_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      have hcv := hCval t ht (x, v); rw [norm_iteratedFDeriv_zero] at hcv
      have h2 := sun_weight8_norm_le_factor (z := ((x, v) : Phase)) (v := g t (x, v)) (M := Cval) hCval0 (by simpa [Real.norm_eq_abs] using hcv)
      simpa [Real.norm_eq_abs] using h2
  have hD : HasFDerivAt (fun x' : Pos => ∫ v : Pos, F x' v) (∫ v : Pos, F' x v) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := ℝ) (H := Pos) (α := Pos) (F := F) (F' := F') (bound := bound) (s := (univ : Set Pos)) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.of_forall fun x' => ?_; exact (hslice_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact hslice_int
    · exact hF'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v x' _ => ?_; exact hF'_bound x' v
    · refine Filter.Eventually.of_forall fun v x' _ => ?_
      have hd : Differentiable ℝ (g t) := (hreg.slice_contDiff t ht).differentiable (by simp)
      have hcomp := (hd (x', v)).hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' v); simpa [F, F', Function.comp_def] using hcomp
  simpa [spatialDensity, spatialDensityDeriv, F, F'] using hD
lemma sun_spatialDensityDeriv_norm_le_weight12 {T0 : ℝ} {g : ℝ → Phase → ℝ} (hreg : SoftRegularity T0 g) {t : ℝ} (ht : t ∈ softTimeInterval T0) {M : ℝ} (hM : 0 ≤ M) (hder : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (g t) z‖ ≤ M) (x : Pos) : ‖spatialDensityDeriv g t x‖ ≤ M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  let F' : Pos → Pos → Pos →L[ℝ] ℝ := fun y v => (fderiv ℝ (g t) (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos); have hF'_cont : Continuous (fun v : Pos => F' x v) := by
    have hFderiv_cont : Continuous (fun z : Phase => fderiv ℝ (g t) z) := (hreg.slice_contDiff t ht).continuous_fderiv (by simp)
    have h1 : Continuous (fun v : Pos => fderiv ℝ (g t) (x, v)) := hFderiv_cont.comp (continuous_const.prodMk continuous_id); exact h1.clm_comp continuous_const
  have hbound : ∀ v : Pos, ‖F' x v‖ ≤ M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v; have hcomp : ‖F' x v‖ ≤ ‖fderiv ℝ (g t) (x, v)‖ := by
      calc ‖F' x v‖ ≤ ‖fderiv ℝ (g t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (g t) (x, v)‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
        _ = ‖fderiv ℝ (g t) (x, v)‖ := mul_one _
    have h2 := sun_weight12_norm_le_factor (z := ((x, v) : Phase)) (v := ‖fderiv ℝ (g t) (x, v)‖) (M := M) hM (by simpa using hder (x, v))
    have h2' : ‖fderiv ℝ (g t) (x, v)‖ ≤ M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by { simpa using h2 }
    exact hcomp.trans h2'
  have hmaj : Integrable (fun v : Pos => M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
    have := sun_velMass_integrable.const_mul (M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)); simpa [mul_assoc] using this
  have hstep : ‖spatialDensityDeriv g t x‖ ≤ ∫ v : Pos, M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos) := by
    refine (norm_integral_le_integral_norm _).trans ?_; refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _) hmaj (Filter.Eventually.of_forall hbound)
  calc ‖spatialDensityDeriv g t x‖ ≤ ∫ v : Pos, M * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos) := hstep
    _ = M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
        rw [integral_const_mul]; rw [sun_velMass]
        ring
lemma sun_integrable_smul_kernel_shift {K : Pos → Pos} (hK : ∀ z : Pos, ‖K z‖ ≤ ‖rieszKernel 2 z‖) (hKm : Measurable K) {u : Pos → ℝ} (hu_int : Integrable u (volume : Measure Pos)) {A : ℝ} (hA0 : 0 ≤ A) (hu_sup : ∀ y : Pos, ‖u y‖ ≤ A) (x : Pos) : Integrable (fun y : Pos => u y • K (x - y)) (volume : Measure Pos) := by
  let Bfar : ℝ := Classical.choose (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))
  have hBfar0 : 0 ≤ Bfar := (Classical.choose_spec (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).1
  have hBfar : ∀ z : Pos, ‖rkFar 2 z‖ ≤ Bfar := (Classical.choose_spec (exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).2
  have hnear_int : Integrable (fun y : Pos => ‖rkNear 2 (x - y)‖) (volume : Measure Pos) := by
    have h := (integrable_rkNear (α := 2) (by norm_num : (2 : ℝ) < 3)).norm.comp_sub_left x
    simpa [Function.comp_def] using h
  have hnear_u_int : Integrable (fun y : Pos => ‖u y‖ * ‖rkNear 2 (x - y)‖) (volume : Measure Pos) := by
    refine (hnear_int.const_mul A).mono' ?_ ?_
    · exact hu_int.norm.aestronglyMeasurable.mul hnear_int.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_; have hle := mul_le_mul_of_nonneg_right (hu_sup y) (norm_nonneg (rkNear 2 (x - y))); rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg (u y)) (norm_nonneg (rkNear 2 (x - y))))]
  have hfar_u_int : Integrable (fun y : Pos => ‖u y‖ * Bfar) (volume : Measure Pos) := hu_int.norm.mul_const Bfar; have hmaj_int : Integrable (fun y : Pos => ‖u y‖ * ‖rkNear 2 (x - y)‖ + ‖u y‖ * Bfar) (volume : Measure Pos) := hnear_u_int.add hfar_u_int
  have hKshift_meas : AEStronglyMeasurable (fun y : Pos => K (x - y)) volume := hKm.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure Pos) x); have htarget_meas : AEStronglyMeasurable (fun y : Pos => u y • K (x - y)) volume := hu_int.aestronglyMeasurable.smul hKshift_meas
  refine hmaj_int.mono' htarget_meas ?_; refine Filter.Eventually.of_forall fun y => ?_
  have hKle : ‖K (x - y)‖ ≤ ‖rkNear 2 (x - y)‖ + Bfar := by
    calc ‖K (x - y)‖ ≤ ‖rieszKernel 2 (x - y)‖ := hK _
      _ = ‖rkNear 2 (x - y) + rkFar 2 (x - y)‖ := by rw [rkNear_add_rkFar]
      _ ≤ ‖rkNear 2 (x - y)‖ + ‖rkFar 2 (x - y)‖ := norm_add_le _ _
      _ ≤ ‖rkNear 2 (x - y)‖ + Bfar := by gcongr; exact hBfar _
  have hval : ‖u y • K (x - y)‖ ≤ ‖u y‖ * ‖rkNear 2 (x - y)‖ + ‖u y‖ * Bfar := by
    rw [norm_smul]; exact (mul_le_mul_of_nonneg_left hKle (norm_nonneg _)).trans_eq (mul_add _ _ _)
  have := hval; simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (u y • K (x - y)))] using hval
lemma sun_shift_hasFDerivAt {ρ : Pos → ℝ} {Dρ : Pos → (Pos →L[ℝ] ℝ)} (hρ : ∀ y : Pos, HasFDerivAt ρ (Dρ y) y) (x : Pos) (y : Pos) : HasFDerivAt (fun z : Pos => ρ (x - z)) (-(Dρ (x - y))) y := by
  have hlin : HasFDerivAt (fun z : Pos => x - z) (-(ContinuousLinearMap.id ℝ Pos)) y := by { simpa using (hasFDerivAt_id y).const_sub x }
  have hcomp := (hρ (x - y)).comp y hlin
  simpa [Function.comp_def] using hcomp
lemma sun_ibp_shift_vec {u : Pos → ℝ} {Du : Pos → (Pos →L[ℝ] ℝ)} {g : Pos → Pos} {x v : Pos} (hu : ∀ z : Pos, HasFDerivAt (fun y : Pos => u (x - y)) (-(Du (x - z))) z) (hg : ∀ z : Pos, DifferentiableAt ℝ g z) (h1 : Integrable (fun z : Pos => (Du (x - z) v) • g z) (volume : Measure Pos)) (h2 : Integrable (fun z : Pos => u (x - z) • (fderiv ℝ g z v)) (volume : Measure Pos)) (h3 : Integrable (fun z : Pos => u (x - z) • g z) (volume : Measure Pos)) : ∫ z : Pos, u (x - z) • (fderiv ℝ g z v) ∂(volume : Measure Pos) = ∫ z : Pos, (Du (x - z) v) • g z ∂(volume : Measure Pos) := by
  have h1' : Integrable (fun z : Pos => (fderiv ℝ (fun y : Pos => u (x - y)) z v) • g z) (volume : Measure Pos) := by
    refine h1.neg.congr ?_; exact Filter.Eventually.of_forall fun z => by
      change -((Du (x - z) v) • g z) = (fderiv ℝ (fun y : Pos => u (x - y)) z v) • g z; rw [(hu z).fderiv]
      simp
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure Pos)) (f := fun z : Pos => u (x - z)) (g := g) (v := v) h1' h2 h3 (fun z _ => (hu z).differentiableAt) (fun z _ => hg z); have hneg : (fun z : Pos => (fderiv ℝ (fun y : Pos => u (x - y)) z v) • g z) = fun z : Pos => -((Du (x - z) v) • g z) := by
    funext z; rw [(hu z).fderiv]
    simp
  rw [hneg, integral_neg] at h; simpa using h
theorem sun_rieszFieldDeriv_eq_weak {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) {Mρ MD : ℝ} (hMρ0 : 0 ≤ Mρ) (hMD0 : 0 ≤ MD) (hρ_int : Integrable (spatialDensity f t) (volume : Measure Pos)) (hDρ_int : Integrable (spatialDensityDeriv f t) (volume : Measure Pos)) (hρ_sup : ∀ y : Pos, ‖spatialDensity f t y‖ ≤ Mρ) (hDρ_sup : ∀ y : Pos, ‖spatialDensityDeriv f t y‖ ≤ MD) (x v : Pos) : (rieszFieldDeriv 2 f t x) v = ∫ z : Pos, (spatialDensityDeriv f t (x - z) v) • rieszKernel 2 z ∂(volume : Measure Pos) := by
  let ρ : Pos → ℝ := spatialDensity f t; let Dρ : Pos → (Pos →L[ℝ] ℝ) := spatialDensityDeriv f t
  have hρ_has : ∀ y : Pos, HasFDerivAt ρ (Dρ y) y := fun y => soft_spatialDensity_hasFDerivAt hf ht y; obtain ⟨Mfar, hMfar0, hMfar⟩ := exists_bound_fderiv_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨Bfar, hBfar0, hBfar⟩ := exists_bound_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2)
  have hnear_raw_int : Integrable (fun z : Pos => (Dρ (x - z)).smulRight (rkNear 2 z)) (volume : Measure Pos) := by
    have hbound : Integrable (fun z : Pos => MD * ‖rkNear 2 z‖) (volume : Measure Pos) := (integrable_rkNear (α := 2) (by norm_num : (2 : ℝ) < 3)).norm.const_mul MD
    refine hbound.mono' ?_ ?_
    · have hmeasD : AEStronglyMeasurable (fun z : Pos => Dρ (x - z)) volume := hDρ_int.aestronglyMeasurable.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure Pos) x); have hmeasN : AEStronglyMeasurable (fun z : Pos => rkNear 2 z) volume := (measurable_rkNear 2).aestronglyMeasurable; have hpair : AEMeasurable (fun z : Pos => (Dρ (x - z), rkNear 2 z)) (volume : Measure Pos) := hmeasD.aemeasurable.prodMk (measurable_rkNear 2).aemeasurable; have hcont : Continuous fun p : (Pos →L[ℝ] ℝ) × Pos => p.1.smulRight p.2 := (StrongDual.smulRightL ℝ Pos Pos).continuous₂; exact hcont.comp_aestronglyMeasurable hpair.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_; rw [ContinuousLinearMap.norm_smulRight_apply]; exact mul_le_mul_of_nonneg_right (hDρ_sup (x - z)) (norm_nonneg _)
  have hfar_raw_int : Integrable (fun y : Pos => ρ y • fderiv ℝ (rkFar 2) (x - y)) (volume : Measure Pos) := by
    have hbound : Integrable (fun y : Pos => ‖ρ y‖ * Mfar) (volume : Measure Pos) := hρ_int.norm.mul_const Mfar; refine hbound.mono' ?_ ?_
    · have hmeasρ : AEStronglyMeasurable ρ volume := hρ_int.aestronglyMeasurable
      have hmeasK : AEStronglyMeasurable (fun y : Pos => fderiv ℝ (rkFar 2) (x - y)) volume := ((continuous_fderiv_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact hmeasρ.smul hmeasK
    · refine Filter.Eventually.of_forall fun y => ?_; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hMfar (x - y)) (norm_nonneg _)
  have hnear_apply : (∫ z : Pos, (Dρ (x - z)).smulRight (rkNear 2 z) ∂(volume : Measure Pos)) v = ∫ z : Pos, (Dρ (x - z) v) • rkNear 2 z ∂(volume : Measure Pos) := by
    rw [ContinuousLinearMap.integral_apply hnear_raw_int v]; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
      simp [ContinuousLinearMap.smulRight_apply])
  have hfar_apply : (∫ y : Pos, ρ y • fderiv ℝ (rkFar 2) (x - y) ∂(volume : Measure Pos)) v = ∫ y : Pos, ρ y • (fderiv ℝ (rkFar 2) (x - y) v) ∂(volume : Measure Pos) := by
    rw [ContinuousLinearMap.integral_apply hfar_raw_int v]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp)
  have hfar_change : (∫ y : Pos, ρ y • (fderiv ℝ (rkFar 2) (x - y) v) ∂(volume : Measure Pos)) = ∫ z : Pos, ρ (x - z) • (fderiv ℝ (rkFar 2) z v) ∂(volume : Measure Pos) := by { simpa using integral_sub_left_eq_self (fun z : Pos => ρ (x - z) • (fderiv ℝ (rkFar 2) z v)) (volume : Measure Pos) x }
  have hρ_shift_int : Integrable (fun z : Pos => ρ (x - z)) (volume : Measure Pos) := hρ_int.comp_sub_left x; have hDρ_shift_eval_int : Integrable (fun z : Pos => Dρ (x - z) v) (volume : Measure Pos) := by
    have hbase : Integrable (fun y : Pos => Dρ y v) (volume : Measure Pos) := by
      have hcontEval : Continuous fun f : Pos →L[ℝ] ℝ => f v := continuous_eval_const v; have hmaj := hDρ_int.norm.mul_const ‖v‖
      refine hmaj.mono' ?_ ?_
      · exact hcontEval.comp_aestronglyMeasurable hDρ_int.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun y => by simpa using ContinuousLinearMap.le_opNorm (Dρ y) v
    exact hbase.comp_sub_left x
  have hIBP1 : Integrable (fun z : Pos => (Dρ (x - z) v) • rkFar 2 z) (volume : Measure Pos) := by
    have hmaj : Integrable (fun z : Pos => ‖Dρ (x - z) v‖ * Bfar) (volume : Measure Pos) := hDρ_shift_eval_int.norm.mul_const Bfar; refine hmaj.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : Pos => Dρ (x - z) v) volume := hDρ_shift_eval_int.aestronglyMeasurable; have h2 : AEStronglyMeasurable (fun z : Pos => rkFar 2 z) volume := ((measurable_rkFar 2)).aestronglyMeasurable; exact h1.smul h2
    · refine Filter.Eventually.of_forall fun z => ?_; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hBfar z) (norm_nonneg _)
  have hIBP2 : Integrable (fun z : Pos => ρ (x - z) • (fderiv ℝ (rkFar 2) z v)) (volume : Measure Pos) := by
    have hmaj : Integrable (fun z : Pos => ‖ρ (x - z)‖ * (Mfar * ‖v‖)) (volume : Measure Pos) := hρ_shift_int.norm.mul_const (Mfar * ‖v‖); refine hmaj.mono' ?_ ?_
    · have hmeasρ : AEStronglyMeasurable (fun z : Pos => ρ (x - z)) volume := hρ_shift_int.aestronglyMeasurable
      have hmeasK : AEStronglyMeasurable (fun z : Pos => fderiv ℝ (rkFar 2) z v) volume := ((continuous_eval_const v).comp (continuous_fderiv_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2))).aestronglyMeasurable
      exact hmeasρ.smul hmeasK
    · refine Filter.Eventually.of_forall fun z => ?_; rw [norm_smul]; have h1 : ‖fderiv ℝ (rkFar 2) z v‖ ≤ Mfar * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hMfar z) (norm_nonneg v)); exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hIBP3 : Integrable (fun z : Pos => ρ (x - z) • rkFar 2 z) (volume : Measure Pos) := by
    have hmaj : Integrable (fun z : Pos => ‖ρ (x - z)‖ * Bfar) (volume : Measure Pos) := hρ_shift_int.norm.mul_const Bfar; refine hmaj.mono' ?_ ?_
    · exact hρ_shift_int.aestronglyMeasurable.smul (measurable_rkFar 2).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hBfar z) (norm_nonneg _)
  have hharm_has : ∀ z : Pos, HasFDerivAt (fun y : Pos => ρ (x - y)) (-(Dρ (x - z))) z := fun z => sun_shift_hasFDerivAt hρ_has x z; have hfar_ibp : (∫ z : Pos, ρ (x - z) • (fderiv ℝ (rkFar 2) z v) ∂(volume : Measure Pos)) = ∫ z : Pos, (Dρ (x - z) v) • rkFar 2 z ∂(volume : Measure Pos) := sun_ibp_shift_vec (u := ρ) (Du := Dρ) (g := rkFar 2) (x := x) (v := v) hharm_has (fun z => ((contDiff_rkFar (α := 2) (by norm_num : (1 : ℝ) < 2)).differentiable (by simp)) z) hIBP1 hIBP2 hIBP3
  have hnear_ibp_int : Integrable (fun z : Pos => (Dρ (x - z) v) • rkNear 2 z) (volume : Measure Pos) := by
    have hmeas : AEStronglyMeasurable (fun z : Pos => (Dρ (x - z) v) • rkNear 2 z) volume := hDρ_shift_eval_int.aestronglyMeasurable.smul (measurable_rkNear 2).aestronglyMeasurable; have hmaj : Integrable (fun z : Pos => MD * ‖v‖ * ‖rkNear 2 z‖) (volume : Measure Pos) := ((integrable_rkNear (α := 2) (by norm_num : (2 : ℝ) < 3)).norm.const_mul (MD * ‖v‖))
    refine hmaj.mono' hmeas ?_; refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_smul]; have h1 : ‖Dρ (x - z) v‖ ≤ MD * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hDρ_sup (x - z)) (norm_nonneg v))
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hweak : (∫ z : Pos, (Dρ (x - z) v) • rkNear 2 z ∂(volume : Measure Pos)) + (∫ z : Pos, (Dρ (x - z) v) • rkFar 2 z ∂(volume : Measure Pos)) = ∫ z : Pos, (Dρ (x - z) v) • rieszKernel 2 z ∂(volume : Measure Pos) := by
    rw [← integral_add hnear_ibp_int hIBP1]; refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change (Dρ (x - z) v) • rkNear 2 z + (Dρ (x - z) v) • rkFar 2 z = (Dρ (x - z) v) • rieszKernel 2 z; rw [← smul_add, rkNear_add_rkFar]
  unfold rieszFieldDeriv; rw [add_apply, hnear_apply, hfar_apply, hfar_change, hfar_ibp]
  exact hweak
theorem sun_rkFieldDeriv_eq_weak {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) {g : ℝ → Phase → ℝ} {t : ℝ} {Mρ MD : ℝ} (hMρ0 : 0 ≤ Mρ) (hMD0 : 0 ≤ MD) (hρ_has : ∀ y : Pos, HasFDerivAt (fun x : Pos => spatialDensity g t x) (spatialDensityDeriv g t y) y) (hρ_int : Integrable (spatialDensity g t) (volume : Measure Pos)) (hDρ_int : Integrable (spatialDensityDeriv g t) (volume : Measure Pos)) (hρ_sup : ∀ y : Pos, ‖spatialDensity g t y‖ ≤ Mρ) (hDρ_sup : ∀ y : Pos, ‖spatialDensityDeriv g t y‖ ≤ MD) (x v : Pos) : (rkFieldDeriv 2 χ d g t x) v = ∫ z : Pos, (spatialDensityDeriv g t (x - z) v) • regularisedKernel 2 χ d z ∂(volume : Measure Pos) := by
  let ρ : Pos → ℝ := spatialDensity g t; let Dρ : Pos → (Pos →L[ℝ] ℝ) := spatialDensityDeriv g t
  let K : Pos → Pos := regularisedKernel 2 χ d; have hKcd : ContDiff ℝ 1 K := rk_regKernel_contDiff (α := 2) (by norm_num) hχ hd
  have hKdiff : Differentiable ℝ K := hKcd.differentiable (by simp)
  have hKmeas : Measurable K := pr_regKernel_measurable hχ hd; have hKle : ∀ z : Pos, ‖K z‖ ≤ ‖rieszKernel 2 z‖ := fun z => sun_regularisedKernel_norm_le hχ hd.le z
  obtain ⟨D, hD0, hDb⟩ := sun_regKernel_fderiv_bound_scaled (χ := χ) hχ; have hKD : ∀ z : Pos, ‖fderiv ℝ K z‖ ≤ D / d ^ 3 := fun z => hDb d hd z
  have hρ_shift_int : Integrable (fun z : Pos => ρ (x - z)) (volume : Measure Pos) := hρ_int.comp_sub_left x; have hraw_int : Integrable (fun y : Pos => ρ y • fderiv ℝ K (x - y)) (volume : Measure Pos) := by
    have hmaj : Integrable (fun y : Pos => ‖ρ y‖ * (D / d ^ 3)) (volume : Measure Pos) := by { simpa [mul_comm] using hρ_int.norm.const_mul (D / d ^ 3) }
    refine hmaj.mono' ?_ ?_
    · have hmeasK : AEStronglyMeasurable (fun y : Pos => fderiv ℝ K (x - y)) volume := ((hKcd.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable; exact hρ_int.aestronglyMeasurable.smul hmeasK
    · refine Filter.Eventually.of_forall fun y => ?_; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hKD (x - y)) (norm_nonneg _)
  have hraw_apply : (∫ y : Pos, ρ y • fderiv ℝ K (x - y) ∂(volume : Measure Pos)) v = ∫ y : Pos, ρ y • (fderiv ℝ K (x - y) v) ∂(volume : Measure Pos) := by
    rw [ContinuousLinearMap.integral_apply hraw_int v]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp)
  have hchange : (∫ y : Pos, ρ y • (fderiv ℝ K (x - y) v) ∂(volume : Measure Pos)) = ∫ z : Pos, ρ (x - z) • (fderiv ℝ K z v) ∂(volume : Measure Pos) := by { simpa using integral_sub_left_eq_self (fun z : Pos => ρ (x - z) • (fderiv ℝ K z v)) (volume : Measure Pos) x }
  have hDρ_eval_int : Integrable (fun y : Pos => Dρ y v) (volume : Measure Pos) := by
    have hcontEval : Continuous fun A : Pos →L[ℝ] ℝ => A v := continuous_eval_const v; have hmaj := hDρ_int.norm.mul_const ‖v‖
    refine hmaj.mono' ?_ ?_
    · exact hcontEval.comp_aestronglyMeasurable hDρ_int.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => by simpa using ContinuousLinearMap.le_opNorm (Dρ y) v
  have hIBP1 : Integrable (fun z : Pos => (Dρ (x - z) v) • K z) (volume : Measure Pos) := by
    have hsup : ∀ y : Pos, ‖Dρ y v‖ ≤ MD * ‖v‖ := fun y => (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hDρ_sup y) (norm_nonneg v)); obtain ⟨A, hA0, hAsup⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : Pos, ‖Dρ y v‖ ≤ A := ⟨MD * ‖v‖, by positivity, hsup⟩
    have h := sun_integrable_smul_kernel_shift hKle hKmeas hDρ_eval_int hA0 hAsup x; simpa using h.comp_sub_left x
  have hIBP2 : Integrable (fun z : Pos => ρ (x - z) • (fderiv ℝ K z v)) (volume : Measure Pos) := by
    have hmaj : Integrable (fun z : Pos => ‖ρ (x - z)‖ * ((D / d ^ 3) * ‖v‖)) (volume : Measure Pos) := hρ_shift_int.norm.mul_const ((D / d ^ 3) * ‖v‖); refine hmaj.mono' ?_ ?_
    · have hmeasK : AEStronglyMeasurable (fun z : Pos => fderiv ℝ K z v) volume := ((continuous_eval_const v).comp (hKcd.continuous_fderiv one_ne_zero)).aestronglyMeasurable; exact hρ_shift_int.aestronglyMeasurable.smul hmeasK
    · refine Filter.Eventually.of_forall fun z => ?_; rw [norm_smul]; have h1 : ‖fderiv ℝ K z v‖ ≤ (D / d ^ 3) * ‖v‖ := (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hKD z) (norm_nonneg v)); exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hIBP3 : Integrable (fun z : Pos => ρ (x - z) • K z) (volume : Measure Pos) := by
    have h := sun_integrable_smul_kernel_shift hKle hKmeas hρ_int hMρ0 hρ_sup x; simpa using h.comp_sub_left x
  have hshift_has : ∀ z : Pos, HasFDerivAt (fun y : Pos => ρ (x - y)) (-(Dρ (x - z))) z := fun z => sun_shift_hasFDerivAt hρ_has x z; have hibp := sun_ibp_shift_vec (u := ρ) (Du := Dρ) (g := K) (x := x) (v := v) hshift_has (fun z => hKdiff z) hIBP1 hIBP2 hIBP3
  unfold rkFieldDeriv; exact hraw_apply.trans (hchange.trans hibp)
lemma sun_spatialDensity_bound_of_weight8 {g : ℝ → Phase → ℝ} {t : ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z : Phase, japaneseBracket z ^ 8 * ‖g t z‖ ≤ M) (x : Pos) : ‖spatialDensity g t x‖ ≤ M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  refine sun_spatialDensity_norm_le hM ?_; intro v
  have h1 := sun_weight8_norm_le_factor (z := ((x, v) : Phase)) (v := g t (x, v)) (M := M) hM (h (x, v)); simpa using h1
lemma sun_integrable_fderiv_inl {g : Phase → ℝ} {y : Pos} {M : ℝ} (hM : 0 ≤ M) (hcont : Continuous (fun z : Phase => fderiv ℝ g z)) (hder : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ g z‖ ≤ M) : Integrable (fun v : Pos => (fderiv ℝ g (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) (volume : Measure Pos) := by
  have hmeas : AEStronglyMeasurable (fun v : Pos => (fderiv ℝ g (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) volume := by
    have h1 : Continuous (fun v : Pos => fderiv ℝ g (y, v)) := hcont.comp (continuous_const.prodMk continuous_id); exact (h1.clm_comp continuous_const).aestronglyMeasurable
  have hmaj : Integrable (fun v : Pos => M * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
    have := sun_velMass_integrable.const_mul (M * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)); simpa [mul_assoc] using this
  refine hmaj.mono' hmeas ?_; refine Filter.Eventually.of_forall fun v => ?_
  have hcomp : ‖(fderiv ℝ g (y, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ ‖fderiv ℝ g (y, v)‖ := by
    calc _ ≤ ‖fderiv ℝ g (y, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ g (y, v)‖ * 1 := mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
      _ = ‖fderiv ℝ (g) (y, v)‖ := mul_one _
  have h2 := sun_weight12_norm_le_factor (z := ((y, v) : Phase)) (v := ‖fderiv ℝ g (y, v)‖) (M := M) hM (by simpa using hder (y, v))
  have h2' : ‖fderiv ℝ g (y, v)‖ ≤ M * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by simpa using h2
  exact hcomp.trans h2'
end RieszChaos.ProofsB.SoftUniform
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
lemma sun_integrable_spatialDensityDeriv {T0 : ℝ} {g : ℝ → Phase → ℝ} (hreg : SoftRegularity T0 g) {t : ℝ} (ht : t ∈ softTimeInterval T0) {M : ℝ} (hM : 0 ≤ M) (hder : ∀ z : Phase, japaneseBracket z ^ 12 * ‖fderiv ℝ (g t) z‖ ≤ M) : Integrable (spatialDensityDeriv g t) (volume : Measure Pos) := by
  have hmeas : AEStronglyMeasurable (spatialDensityDeriv g t) (volume : Measure Pos) := by
    have hfun : spatialDensityDeriv g t = fderiv ℝ (fun x : Pos => spatialDensity g t x) := by
      funext x; exact (sun_spatialDensity_hasFDerivAt hreg ht hM hder x).fderiv.symm
    rw [hfun]; exact (measurable_fderiv ℝ (fun x : Pos => spatialDensity g t x)).aestronglyMeasurable
  have hmaj : Integrable (fun x : Pos => (M * sun_velMass) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul (M * sun_velMass)
  refine hmaj.mono' hmeas ?_; refine Filter.Eventually.of_forall fun x => ?_
  have h1 := sun_spatialDensityDeriv_norm_le_weight12 hreg ht hM hder x
  calc ‖spatialDensityDeriv g t x‖ ≤ M * sun_velMass * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := h1
    _ = (M * sun_velMass) * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by ring
end RieszChaos.ProofsB.SoftUniform
