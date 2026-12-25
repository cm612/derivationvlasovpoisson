module
public import ChaosF.Gen.DensBasic
public import ChaosF.Gen.KernelBasic
public import CoulombCutoff.Infra.Potential.LocalIntegrability

/-! # Part F, general velocity field: the force-mean bound for a density (`DensData`)

Copies of the density lemmas of `RepulsiveChaos.Likelihood.Identity` (`dens_fderiv_bound`, `rho_lip'`, ...) and of
`cur_forceMean_bound` (CurProjectionKernel), with `DensData` in place of `RepulsiveData`: the forceMean bound uses only the
density (its clauses `density_derivatives`, `positive`, `probability`, `smooth4`), not the score.  Names carry `fd_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical CoulombCutoff RepulsiveChaos ChaosF
open scoped ENNReal


lemma fd_dens_fderiv_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-c*(‖z.1‖+‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 1 (by norm_num)
  rwa [norm_iteratedFDeriv_one] at h
lemma fd_dens_val_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    f t z ≤ C * Real.exp (-c*(‖z.1‖+‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  exact h
lemma fd_mark_integral_eq_vec {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → Pos) :
    ∫ z, g z ∂(markLaw f t) = ∫ z, f t z • g z := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (gen_dens_contDiff hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]
lemma fd_phase_probability_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
lemma fd_dens_fderiv_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y v : Pos) :
    ‖fderiv ℝ (f t) (y, v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
  have h1 : Real.exp (-c * (‖y‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    apply Real.exp_le_exp.2
    have := mul_nonneg hf.c_pos.le (norm_nonneg y)
    nlinarith
  calc ‖fderiv ℝ (f t) (y, v)‖ ≤ C * Real.exp (-c * (‖y‖ + ‖v‖)) := fd_dens_fderiv_bound hf ht (y, v)
    _ ≤ |C| * Real.exp (-c * (‖y‖ + ‖v‖)) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
lemma fd_dens_val_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y v : Pos) :
    ‖f t (y, v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
  have h1 : Real.exp (-c * (‖y‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    apply Real.exp_le_exp.2
    have := mul_nonneg hf.c_pos.le (norm_nonneg y)
    nlinarith
  rw [Real.norm_of_nonneg (hf.positive t ht (y, v)).le]
  calc f t (y, v) ≤ C * Real.exp (-c * (‖y‖ + ‖v‖)) := fd_dens_val_bound hf ht (y, v)
    _ ≤ |C| * Real.exp (-c * (‖y‖ + ‖v‖)) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (-(c * ‖v‖)) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
lemma fd_slice_integrable' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun v : Pos => f t (y, v)) := by
  refine Integrable.mono' ((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|)
    ((((gen_dens_contDiff hf ht).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v => fd_dens_val_bound' hf ht y v)
lemma fd_rho_bound' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ‖CoulombCutoff.spatialDensity f t y‖ ≤ |C| * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := by
  unfold CoulombCutoff.spatialDensity
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le
    ((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|)
    (Filter.Eventually.of_forall fun v => fd_dens_val_bound' hf ht y v)
lemma fd_rho_lip' {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y y' : Pos) :
    ‖CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y'‖ ≤
      |C| * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
  have hdiff : CoulombCutoff.spatialDensity f t y - CoulombCutoff.spatialDensity f t y' =
      ∫ v : Pos, (f t (y, v) - f t (y', v)) :=
    (integral_sub (fd_slice_integrable' hf ht y) (fd_slice_integrable' hf ht y')).symm
  rw [hdiff]
  have hmv : ∀ v : Pos, ‖f t (y, v) - f t (y', v)‖ ≤ |C| * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ := by
    intro v
    have hg : ∀ x : Pos, HasFDerivAt (fun w : Pos => f t (w, v))
        ((fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x := fun x =>
      ((dns_dens_contDiffAt hf ht (x, v)).differentiableAt (by norm_num)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x v)
    have hinl : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by simp)
    have hbd : ∀ x ∈ (Set.univ : Set Pos),
        ‖fderiv ℝ (fun w : Pos => f t (w, v)) x‖ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
      intro x _
      calc ‖fderiv ℝ (fun w : Pos => f t (w, v)) x‖
          = ‖(fderiv ℝ (f t) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ := by
            rw [(hg x).fderiv]
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (f t) (x, v)‖ * 1 := mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
        _ ≤ |C| * Real.exp (-(c * ‖v‖)) := by
            rw [mul_one]; exact fd_dens_fderiv_bound' hf ht x v
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w : Pos => f t (w, v))
      (C := |C| * Real.exp (-(c * ‖v‖))) (s := Set.univ)
      (fun x _ => (hg x).differentiableAt) hbd convex_univ (Set.mem_univ y') (Set.mem_univ y)
    exact this
  calc ‖∫ v : Pos, (f t (y, v) - f t (y', v))‖
      ≤ ∫ v : Pos, |C| * Real.exp (-(c * ‖v‖)) * ‖y - y'‖ :=
        norm_integral_le_of_norm_le
          (((CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos).const_mul |C|).mul_const _)
          (Filter.Eventually.of_forall hmv)
    _ = |C| * (∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖y - y'‖ := by
        rw [integral_mul_const, integral_const_mul]
lemma fd_rho_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) := by
  have hc : Continuous (f t) := (gen_dens_contDiff hf ht).continuous
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable
theorem fd_cur_forceMean_shifted {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x,‖K x‖ ≤ M) (x : Pos) :
    forceMean K f t x = ∫ y,spatialDensity f t (x-y) • K y := by
  have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((fd_phase_probability_integrable hf ht).norm.mul_const M)
      ((((gen_dens_contDiff hf ht).continuous).aestronglyMeasurable).smul
        ((hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  unfold forceMean
  rw [fd_mark_integral_eq_vec hf ht,Measure.volume_eq_prod,integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  have he : (fun y : Pos => ∫ v : Pos, f t (y,v) • K (x-y)) =
      fun y => spatialDensity f t y • K (x-y) := by
    funext y
    exact integral_smul_const (fun v => f t (y,v)) (K (x-y))
  rw [he]
  have hs := integral_sub_left_eq_self (μ:=volume) (fun y : Pos => spatialDensity f t (x-y) • K y) x
  simpa only [sub_sub_cancel] using hs

theorem fd_cur_forceMean_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKc : Continuous K) (hodd : ∀ x, K (-x) = -K x)
    (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (hsupp : ∀ x, R ≤ ‖x‖ → K x=0)
    (hdec : ∀ x, x ≠ 0 → ‖K x‖ ≤ B/‖x‖^2) (x : Pos) :
    ‖forceMean K f t x‖ ≤
      (2*Real.pi*B*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))))*R^2 := by
  let ρ := spatialDensity f t
  let L := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  have hL : 0 ≤ L := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hball : IntegrableOn K (Metric.ball 0 R) :=
    (hKc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Pos) R)).mono_set Metric.ball_subset_closedBall
  have hzero : ∀ z ∉ Metric.ball (0:Pos) R, K z=0 := fun z hz =>
    hsupp z (by simpa [Metric.mem_ball,not_lt] using hz)
  have hKI : Integrable K := by
    have he : K = (Metric.ball (0:Pos) R).indicator K := by
      funext z
      by_cases hz : z ∈ Metric.ball (0:Pos) R
      · simp [hz]
      · rw [Set.indicator_of_notMem hz,hzero z hz]
    rw [he]
    exact (integrable_indicator_iff measurableSet_ball).2 hball
  have hK0 : ∫ y, K y = 0 := by
    have hn := integral_neg_eq_self K volume
    simp_rw [hodd] at hn
    rw [integral_neg] at hn
    have h2 : (2:ℝ) • ∫ y,K y = 0 := by rw [two_smul]; nth_rewrite 1 [← hn]; simp
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hρm := fd_rho_measurable hf ht
  have hI : Integrable (fun y => ρ (x-y) • K y) := by
    refine (hKI.norm.const_mul L).mono'
      ((hρm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul hKc.aestronglyMeasurable) ?_
    filter_upwards [] with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (fd_rho_bound' hf ht _) (norm_nonneg _)
  have he : forceMean K f t x = ∫ y, (ρ (x-y) - ρ x) • K y := by
    rw [fd_cur_forceMean_shifted hf ht K hKc.measurable M hM x]
    simp_rw [sub_smul]
    have hI2 : Integrable (fun y => ρ x • K y) := hKI.smul (ρ x)
    rw [integral_sub hI hI2, integral_smul, hK0, smul_zero, sub_zero]
  rw [he]
  have hz : ∀ y ∉ Metric.ball (0:Pos) R, (ρ (x-y)-ρ x) • K y = 0 :=
    fun y hy => by rw [hzero y hy,smul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hm := integrableOn_rpow_norm_ball (s:=1) (by norm_num) hR
  have hmaj := hm.const_mul (L*B)
  refine (norm_integral_le_of_norm_le (μ:=volume.restrict (Metric.ball (0:Pos) R)) hmaj
    ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall fun y hy => ?_))).trans ?_
  · by_cases hy0 : y=0
    · subst y; simp
    · rw [norm_smul]
      have hρ := fd_rho_lip' hf ht (x-y) x
      have hh : ‖ρ (x-y)-ρ x‖ ≤ L*‖y‖ := by simpa [ρ,L] using hρ
      have hp := norm_pos_iff.mpr hy0
      calc
        _ ≤ (L*‖y‖)*(B/‖y‖^2) :=
          mul_le_mul hh (hdec y hy0) (norm_nonneg _) (mul_nonneg hL hp.le)
        _ = (L*B)*‖y‖^(-(1:ℝ)) := by
          rw [Real.rpow_neg hp.le,Real.rpow_one]
          field_simp
  · rw [integral_const_mul, integral_rpow_norm_ball (s:=1) (by norm_num) hR]
    norm_num [Real.rpow_two]
    dsimp [L]
    ring_nf
    rfl

end ChaosF.Proofs
