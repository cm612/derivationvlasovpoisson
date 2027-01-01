module

public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.S3.RhoDominated
public import VPFPChaos.Tracking.A1.All
public import VPFPChaos.Tracking.A1.FieldTools
public import VPFPChaos.Tracking.A2.RieszIdent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Block F2: the bias term `O(a)` of the response formula

This file develops the measure-theoretic inputs for the bias estimate in `trkF2All`:
the spatial law `ρ_t` of the reference process is dominated by a constant multiple of
volume (from `trkS3_rho_dominated`), the regular part `A = K - K_a` of the Coulomb
kernel is integrable against `ρ_t` with integral norm `O(a)`, and the different
`n/N` scaling is controlled by `N^{-2/3} ≤ a`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F2

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2
open VPFPChaos.Tracking.S3
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- A `trkF1_Mollifier` is an `trkA1_Mollifier`. -/
lemma trkF2_A1_mollifier {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) : trkA1_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The reference law of F2 is the spatial law of S3. -/
lemma trkF2_rho_eq_S3 (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase) (t : ℝ) :
    trkF2_rho fIn W γ t = trkS3_rho fIn W γ t := rfl

/-- The F1 mollified kernel agrees with the A1 mollified kernel. -/
lemma trkF2_Ka_eq_A1 (φ : Pos → ℝ) (a : ℝ) :
    trkF1_Ka φ a = trkA1_Ka φ a := by
  funext x
  unfold trkF1_Ka trkA1_Ka trkF1_kernelConv trkA1_convK trkF1_phi2 trkA1_phi2
    trkF1_phiA trkA1_phiA
  rfl

/-- The rescaled mollifier of F1 is the rescaled mollifier of A1. -/
lemma trkF2_phiA_eq_A1 (φ : Pos → ℝ) (a : ℝ) :
    trkF1_phiA φ a = trkA1_phiA φ a := rfl

/-- The inverse-square identity `|z|^{-2} = (|z|²)⁻¹` for the A1 pointwise bound. -/
lemma trkF2_inv_sq_eq (z : Pos) : ‖z‖ ^ (-(2 : ℝ)) = (‖z‖ ^ 2)⁻¹ := by
  rw [Real.rpow_neg (norm_nonneg z)]
  norm_num

/-- The regular part `A` vanishes outside the open ball of radius `a`. -/
lemma trkF2_A_eq_zero_of_ge {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {z : Pos} (hz : a ≤ ‖z‖) : trkA1_A φ a z = 0 := by
  have hρ : trkA1_RadialDensity (trkA1_phi2 φ a) a := trkA1_phi2_radialDensity hφ ha
  by_cases h0 : z = 0
  · subst h0
    unfold trkA1_A trkA1_Ka
    rw [trkA1_convK_zero hρ.radial]
    simp [kC]
  · rw [trkA1_A_eq_smul hφ ha h0, trkA1_theta_eq_one hρ hz, sub_self, zero_smul]

/-- Measurability of the regular part `A = K - K_a`. -/
lemma trkF2_A_measurable {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    Measurable (trkA1_A φ a) := by
  have hρ : trkA1_RadialDensity (trkA1_phi2 φ a) a := trkA1_phi2_radialDensity hφ ha
  have htheta_cont : Continuous (trkA1_theta (trkA1_phi2 φ a)) := by
    unfold trkA1_theta
    have hint : ∀ x y : ℝ, IntervalIntegrable
        (fun s : ℝ => s ^ 2 * trkA1_prof (trkA1_phi2 φ a) s) volume x y := by
      intro x y
      have hcont : Continuous fun s : ℝ => s ^ 2 * trkA1_prof (trkA1_phi2 φ a) s :=
        (continuous_pow 2).mul hρ.prof_continuous
      exact hcont.intervalIntegrable x y
    have hprim : Continuous fun r : ℝ =>
        ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof (trkA1_phi2 φ a) s :=
      intervalIntegral.continuous_primitive hint 0
    have hmul : Continuous fun r : ℝ =>
        (4 * Real.pi) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof (trkA1_phi2 φ a) s :=
      continuous_const.mul hprim
    simpa [trkA1_theta, mul_assoc] using hmul
  have htheta_meas : Measurable fun x : Pos => trkA1_theta (trkA1_phi2 φ a) ‖x‖ :=
    htheta_cont.measurable.comp continuous_norm.measurable
  have hEq : trkA1_A φ a = fun x : Pos =>
      if x = 0 then (0 : Pos) else
        (1 - trkA1_theta (trkA1_phi2 φ a) ‖x‖) • kC x := by
    funext x
    by_cases hx : x = 0
    · subst hx
      simp only [if_pos rfl]
      unfold trkA1_A trkA1_Ka
      rw [trkA1_convK_zero hρ.radial]
      simp [kC]
    · rw [if_neg hx]
      exact trkA1_A_eq_smul hφ ha hx
  rw [hEq]
  refine Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const ?_
  exact (measurable_const.sub htheta_meas).smul trkA1_measurable_kC

/-- The Coulomb kernel `kC (y - ·)` is integrable against any probability measure
dominated by `M • volume`. -/
lemma trkF2_integrable_kC {ρ : Measure Pos} [IsProbabilityMeasure ρ]
    {M : ℝ} (hM : 0 < M)
    (hdom : ρ ≤ ENNReal.ofReal M • (volume : Measure Pos)) (y : Pos) :
    Integrable (fun x : Pos => kC (y - x)) ρ := by
  have hmeas : AEStronglyMeasurable (fun x : Pos => kC (y - x)) ρ :=
    (trkA1_measurable_kC.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hmeasV : AEStronglyMeasurable (fun x : Pos => kC (y - x)) (volume : Measure Pos) :=
    (trkA1_measurable_kC.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  let s : Set Pos := Metric.ball y 1
  have hs : MeasurableSet s := measurableSet_ball
  rw [show ρ = ρ.restrict s + ρ.restrict sᶜ from
    (Measure.restrict_add_restrict_compl (μ := ρ) hs).symm, integrable_add_measure]
  constructor
  · have hbase : IntegrableOn (fun x : Pos => ‖kC (y - x)‖) s volume := by
      have h := trkA2_integrableOn_kC_ball_center (1 : ℝ) one_pos y
      refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_ball
      rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
    have hvec : IntegrableOn (fun x : Pos => kC (y - x)) s volume :=
      hbase.mono' hmeasV.restrict (Filter.Eventually.of_forall fun x => le_rfl)
    have hvecM : Integrable (fun x : Pos => kC (y - x))
        ((ENNReal.ofReal M • (volume : Measure Pos)).restrict s) := by
      rw [Measure.restrict_smul]
      exact hvec.smul_measure ENNReal.ofReal_ne_top
    exact hvecM.mono_measure (Measure.restrict_mono_measure hdom s)
  · have hbound : ∀ x ∈ sᶜ, ‖kC (y - x)‖ ≤ 1 := by
      intro x hx
      have hdist : (1 : ℝ) ≤ ‖y - x‖ := by
        have hx' : ¬ dist x y < 1 := by simpa [s, Metric.mem_ball] using hx
        have h1 : 1 ≤ dist x y := le_of_not_gt hx'
        simpa [dist_eq_norm, norm_sub_rev] using h1
      have hsq : (1 : ℝ) ≤ ‖y - x‖ ^ 2 := by nlinarith [norm_nonneg (y - x)]
      rw [trkA2_kC_norm, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      exact inv_le_one_of_one_le₀ hsq
    refine (integrable_const (1 : ℝ) : Integrable (fun _ : Pos => (1 : ℝ))
      (ρ.restrict sᶜ)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hs.compl] with x hx
    exact hbound x hx

/-- Pointwise domination of `A` by the indicator of the ball of radius `a` and `|kC|`. -/
lemma trkF2_A_norm_le_indicator {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (y x : Pos) :
    ‖trkA1_A φ a (y - x)‖ ≤
      (Metric.ball y a).indicator (fun x : Pos => ‖kC (y - x)‖) x := by
  by_cases hx : x ∈ Metric.ball y a
  · rw [Set.indicator_of_mem hx]
    have hle : ‖y - x‖ ≤ a := by
      have h' : ‖x - y‖ < a := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [norm_sub_rev]
      exact h'.le
    have hA := trkA1_A_norm_bound hφ ha (y - x)
    rw [if_pos hle] at hA
    refine hA.trans ?_
    rw [trkA2_kC_norm, trkF2_inv_sq_eq]
  · rw [Set.indicator_of_notMem hx]
    have hge : a ≤ ‖y - x‖ := by
      have h' : ¬ ‖x - y‖ < a := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [norm_sub_rev]
      exact le_of_not_gt h'
    rw [trkF2_A_eq_zero_of_ge hφ ha hge, norm_zero]

/-- The regular part `A (y - ·)` is integrable against any probability measure
dominated by `M • volume`. -/
lemma trkF2_integrable_A {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {ρ : Measure Pos} [IsProbabilityMeasure ρ] {M : ℝ} (hM : 0 < M)
    (hdom : ρ ≤ ENNReal.ofReal M • (volume : Measure Pos)) (y : Pos) :
    Integrable (fun x : Pos => trkA1_A φ a (y - x)) ρ := by
  have hmeas : AEStronglyMeasurable (fun x : Pos => trkA1_A φ a (y - x)) ρ :=
    ((trkF2_A_measurable hφ ha).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  let g : Pos → ℝ := (Metric.ball y a).indicator (fun x : Pos => ‖kC (y - x)‖)
  have hbase : IntegrableOn (fun x : Pos => ‖kC (y - x)‖) (Metric.ball y a) volume := by
    have h := trkA2_integrableOn_kC_ball_center a ha y
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_ball
    rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
  have hgvol : Integrable g volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hbase
  have hgM : Integrable g (ENNReal.ofReal M • (volume : Measure Pos)) :=
    hgvol.smul_measure ENNReal.ofReal_ne_top
  have hρg : Integrable g ρ := hgM.mono_measure hdom
  refine hρg.mono' hmeas ?_
  filter_upwards with x
  exact trkF2_A_norm_le_indicator hφ ha y x

/-- Integral bound for the regular part: `‖∫ A(y - x) ρ(dx)‖ ≤ 4π M a`. -/
lemma trkF2_integral_A_bound {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {ρ : Measure Pos} [IsProbabilityMeasure ρ] {M : ℝ} (hM : 0 < M)
    (hdom : ρ ≤ ENNReal.ofReal M • (volume : Measure Pos)) (y : Pos) :
    ‖∫ x, trkA1_A φ a (y - x) ∂ρ‖ ≤ 4 * Real.pi * M * a := by
  have hAint : Integrable (fun x : Pos => trkA1_A φ a (y - x)) ρ :=
    trkF2_integrable_A hφ ha hM hdom y
  let g : Pos → ℝ := (Metric.ball y a).indicator (fun x : Pos => ‖kC (y - x)‖)
  have hbase : IntegrableOn (fun x : Pos => ‖kC (y - x)‖) (Metric.ball y a) volume := by
    have h := trkA2_integrableOn_kC_ball_center a ha y
    refine IntegrableOn.congr_fun h (fun x _ => ?_) measurableSet_ball
    rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
  have hgvol : Integrable g volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hbase
  have hgM : Integrable g (ENNReal.ofReal M • (volume : Measure Pos)) :=
    hgvol.smul_measure ENNReal.ofReal_ne_top
  have hρg : Integrable g ρ := hgM.mono_measure hdom
  have hmono : (fun x : Pos => ‖trkA1_A φ a (y - x)‖) ≤ g :=
    fun x => trkF2_A_norm_le_indicator hφ ha y x
  calc ‖∫ x, trkA1_A φ a (y - x) ∂ρ‖
      ≤ ∫ x, ‖trkA1_A φ a (y - x)‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, g x ∂ρ := integral_mono hAint.norm hρg hmono
    _ ≤ ∫ x, g x ∂(ENNReal.ofReal M • (volume : Measure Pos)) :=
        integral_mono_measure hdom (Filter.Eventually.of_forall fun x =>
          (Set.indicator_nonneg (fun _ _ => norm_nonneg _) x)) hgM
    _ = M * ∫ x, g x ∂(volume : Measure Pos) := by
        rw [integral_smul_measure]
        simp [ENNReal.toReal_ofReal hM.le]
    _ = 4 * Real.pi * M * a := by
        have hg : (∫ x, g x ∂(volume : Measure Pos)) = 4 * Real.pi * a := by
          unfold g
          rw [integral_indicator measurableSet_ball]
          have h := trkA2_integral_kC_ball_center a ha y
          rw [show (∫ x in Metric.ball y a, ‖kC (y - x)‖) =
              ∫ x in Metric.ball y a, ‖kC (x - y)‖ from
            integral_congr_ae (Filter.Eventually.of_forall fun x => by
              change ‖kC (y - x)‖ = ‖kC (x - y)‖
              rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev])]
          exact h
        rw [hg]
        ring

/-- `L(N) = log(e + N)` is at least `1` for every `N ≥ 0`. -/
lemma trkF2_L_ge_one (N : ℕ) : 1 ≤ trkF1_L N := by
  unfold trkF1_L
  have harg : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hlog := Real.log_le_log (Real.exp_pos 1) harg
  simpa using hlog

/-- The scale `a = (L² / N)^(1/3)` is positive for `N ≥ 2`. -/
lemma trkF2_a_pos (N : ℕ) (hN : 2 ≤ N) : 0 < trkF1_a N := by
  unfold trkF1_a
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one (trkF2_L_ge_one N)
  exact Real.rpow_pos_of_pos (div_pos (pow_pos hLpos 2) hNpos) _

/-- `N^{-2/3} ≤ a` for `N ≥ 2`. -/
lemma trkF2_N_rpow_le_a (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ trkF1_a N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hstep1 : (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hL2 : (1 : ℝ) ≤ (trkF1_L N) ^ 2 :=
    one_le_pow₀ (trkF2_L_ge_one N)
  have hbase : (1 : ℝ) / (N : ℝ) ≤ (trkF1_L N) ^ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right hL2 hNpos.le
  have hstep2 : ((N : ℝ)⁻¹) ^ (1 / 3 : ℝ) ≤ trkF1_a N := by
    unfold trkF1_a
    exact Real.rpow_le_rpow (by positivity) (by simpa [one_div] using hbase) (by norm_num)
  have hinv : ((N : ℝ)⁻¹) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.inv_rpow hNpos.le, Real.rpow_neg hNpos.le]
  calc (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := hstep1
    _ = ((N : ℝ)⁻¹) ^ (1 / 3 : ℝ) := hinv.symm
    _ ≤ trkF1_a N := hstep2

/-- **F2 bias estimate `O(a)`**: the first analytic conjunct of `trkF2All`, isolated
from the reference flow `G` and the solution `Z`. -/
theorem trkF2_bias_bound :
    ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (φ : Pos → ℝ), trkF1_Mollifier φ → ∀ (M0 : ℝ), 0 < M0 →
        ∃ C : ℝ, 0 < C ∧
        ∀ (b : ℝ), 0 < b → ∃ L0 : ℝ, 0 < L0 ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
              (n : ℝ) ≤ (N : ℝ) →
              ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Pos,
                ‖((n : ℝ) / (N : ℝ)) • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
                  C * trkF1_a N := by
  intro T C0 m κ hT hm hκ φ hφ M0 _hM0
  have hφA : trkA1_Mollifier φ := trkF2_A1_mollifier hφ
  obtain ⟨M, hMpos, hdom⟩ := trkS3_rho_dominated hT hm hκ
  refine ⟨4 * Real.pi * M + max C0 0 + 1, by positivity, ?_⟩
  intro b _hb
  refine ⟨1, one_pos, ?_⟩
  intro N ν hN hRange fIn W E γ hD n hn hnN t ht y
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hν0 : 0 ≤ ν := by
    have hpos : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) *
        Real.exp ((1 : ℝ) * Real.log (Real.exp 1 + (N : ℝ)) ^ (1 / 3 : ℝ)) := by
      positivity
    exact le_trans hpos.le hRange.1
  have hν1 : ν ≤ 1 := hRange.2
  let ρ : Measure Pos := trkF2_rho fIn W γ t
  have hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  have hWProb : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI : IsProbabilityMeasure ρ := by
    unfold ρ trkF2_rho oneLaw
    infer_instance
  have hρdom : ρ ≤ ENNReal.ofReal M • (volume : Measure Pos) := by
    have h := hdom ν hν0 hν1 fIn W E γ hD t ht
    simpa [ρ, trkF2_rho_eq_S3] using h
  have ha : 0 < trkF1_a N := trkF2_a_pos N hN
  have hAint : Integrable (fun x : Pos => trkA1_A φ (trkF1_a N) (y - x)) ρ :=
    trkF2_integrable_A hφA ha hMpos hρdom y
  have hkCint : Integrable (fun x : Pos => kC (y - x)) ρ :=
    trkF2_integrable_kC hMpos hρdom y
  have hAbound :
      ‖∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ‖ ≤
        4 * Real.pi * M * trkF1_a N :=
    trkF2_integral_A_bound hφA ha hMpos hρdom y
  have hEeq : E t y = ∫ x, kC (y - x) ∂ρ := by
    simpa [ρ, trkF2_rho] using hD.field_eq t ht y
  have hKaeq : trkF2_KaRho φ (trkF1_a N) fIn W γ t y =
      ∫ x, kC (y - x) ∂ρ -
        ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ := by
    unfold trkF2_KaRho
    have hpt : ∀ x : Pos, trkF1_Ka φ (trkF1_a N) (y - x) =
        kC (y - x) - trkA1_A φ (trkF1_a N) (y - x) := by
      intro x
      rw [trkF2_Ka_eq_A1]
      unfold trkA1_A
      abel
    calc (∫ x, trkF1_Ka φ (trkF1_a N) (y - x) ∂ρ)
        = ∫ x, (kC (y - x) -
            trkA1_A φ (trkF1_a N) (y - x)) ∂ρ :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = ∫ x, kC (y - x) ∂ρ -
            ∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ :=
          integral_sub hkCint hAint
  have hdiff : trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y =
      -(∫ x, trkA1_A φ (trkF1_a N) (y - x) ∂ρ) := by
    rw [hKaeq, hEeq]
    abel
  have hKa_bound :
      ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
        4 * Real.pi * M * trkF1_a N := by
    rw [hdiff, norm_neg]
    exact hAbound
  let c : ℝ := (n : ℝ) / (N : ℝ)
  have hNrpow_le : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    simpa [Real.rpow_one] using h
  have hn0 : 0 ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
    exact le_trans this hn
  have hc0 : 0 ≤ c := div_nonneg hn0 hNpos.le
  have hc1 : c ≤ 1 := by
    rw [show c = (n : ℝ) / (N : ℝ) from rfl, div_le_one hNpos]
    exact hnN
  have hc_abs : |c| ≤ 1 := by
    rw [abs_of_nonneg hc0]
    exact hc1
  have hcsub_abs : |c - 1| ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    have hcsub : c - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos hcsub]
    have hnum : (N : ℝ) - (n : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by linarith
    have hdiv : ((N : ℝ) - (n : ℝ)) / (N : ℝ) ≤
        (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hnum hNpos.le
    have heq : -(c - 1) = ((N : ℝ) - (n : ℝ)) / (N : ℝ) := by
      dsimp [c]
      field_simp [hNpos.ne']
      ring
    rw [heq]
    refine hdiv.trans ?_
    have hinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hNpos.le, Real.rpow_one]
    have hpow_eq : (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ) =
        (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      calc (N : ℝ) ^ (1 / 3 : ℝ) / (N : ℝ)
          = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ)⁻¹ := by rw [div_eq_mul_inv]
        _ = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ)) := by rw [hinv]
        _ = (N : ℝ) ^ (1 / 3 + -(1 : ℝ)) := by rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by congr 1; norm_num
    exact le_of_eq hpow_eq
  have hsplit : c • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y =
      c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y) +
        (c - 1) • E t y := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hEnorm : ‖E t y‖ ≤ max C0 0 :=
    (hD.field_le t ht y).trans (le_max_left _ _)
  have hmax0 : 0 ≤ max C0 0 := le_max_right _ _
  have hNpow_le_a := trkF2_N_rpow_le_a N hN
  have hgoal :
      ‖c • trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ ≤
        (4 * Real.pi * M + max C0 0 + 1) * trkF1_a N := by
    rw [hsplit]
    calc ‖c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y) +
          (c - 1) • E t y‖
        ≤ ‖c • (trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y)‖ +
            ‖(c - 1) • E t y‖ := norm_add_le _ _
      _ = |c| * ‖trkF2_KaRho φ (trkF1_a N) fIn W γ t y - E t y‖ +
            |c - 1| * ‖E t y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * (4 * Real.pi * M * trkF1_a N) +
            (N : ℝ) ^ (-(2 / 3 : ℝ)) * max C0 0 := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul hc_abs hKa_bound (norm_nonneg _) zero_le_one
          · exact mul_le_mul hcsub_abs hEnorm (norm_nonneg _) (Real.rpow_nonneg hNpos.le _)
      _ ≤ 1 * (4 * Real.pi * M * trkF1_a N) + max C0 0 * trkF1_a N := by
          have := mul_le_mul_of_nonneg_right hNpow_le_a hmax0
          nlinarith
      _ ≤ (4 * Real.pi * M + max C0 0 + 1) * trkF1_a N := by
          have h4 : 0 ≤ 4 * Real.pi * M := by positivity
          nlinarith [ha]
  exact hgoal

end VPFPChaos.Tracking.F2
