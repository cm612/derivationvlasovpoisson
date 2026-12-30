module
public import ChaosF.Gen.DensBasicF
public import ChaosF.Gen.DensBasicE
public import ChaosF.Setting.Basic
public import RepulsiveChaos.Likelihood.Identity
public import CoulombCutoff.Infra.Potential.LocalIntegrability

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Classical CoulombCutoff
open scoped ENNReal
open RepulsiveChaos

/-- The checked Part D forceMean_shifted argument, using only its actual
Identity dependencies rather than importing the whole restart graph. -/
theorem cur_forceMean_shifted {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x,‖K x‖ ≤ M) (x : Pos) :
    forceMean K f t x = ∫ y,spatialDensity f t (x-y) • K y := by
  have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((dns_phase_probability_integrable hf.toDensData ht).norm.mul_const M)
      ((((dns_dens_contDiff hf.toDensData ht).continuous).aestronglyMeasurable).smul
        ((hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  unfold forceMean
  rw [dns_mark_integral_eq_vec hf.toDensData ht,Measure.volume_eq_prod,integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  have he : (fun y : Pos => ∫ v : Pos, f t (y,v) • K (x-y)) =
      fun y => spatialDensity f t y • K (x-y) := by
    funext y
    exact integral_smul_const (fun v => f t (y,v)) (K (x-y))
  rw [he]
  have hs := integral_sub_left_eq_self (μ:=volume) (fun y : Pos => spatialDensity f t (x-y) • K y) x
  simpa only [sub_sub_cancel] using hs

/-- Odd compactly supported force: shift the convolution, subtract density
at the centre using the zeroth moment, and integrate the first moment.
The constant does not use a uniform bound on the force at the origin. -/
theorem cur_forceMean_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ RepulsiveChaos.paddedWindow T pad)
    (K : Pos → Pos) (hKc : Continuous K) (hodd : ∀ x, K (-x) = -K x)
    (M : ℝ) (hM : ∀ x, ‖K x‖ ≤ M)
    (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B)
    (hsupp : ∀ x, R ≤ ‖x‖ → K x=0)
    (hdec : ∀ x, x ≠ 0 → ‖K x‖ ≤ B/‖x‖^2) (x : Pos) :
    ‖RepulsiveChaos.forceMean K f t x‖ ≤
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
  have hρm := dns_rho_measurable hf.toDensData ht
  have hI : Integrable (fun y => ρ (x-y) • K y) := by
    refine (hKI.norm.const_mul L).mono'
      ((hρm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul hKc.aestronglyMeasurable) ?_
    filter_upwards [] with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (dns_rho_bound' hf.toDensData ht _) (norm_nonneg _)
  have he : RepulsiveChaos.forceMean K f t x = ∫ y, (ρ (x-y) - ρ x) • K y := by
    rw [cur_forceMean_shifted hf ht K hKc.measurable M hM x]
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
      have hρ := dns_rho_lip' hf.toDensData ht (x-y) x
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
