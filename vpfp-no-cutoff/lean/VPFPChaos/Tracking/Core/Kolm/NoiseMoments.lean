module

public import VPFPChaos.Tracking.S2.RefFlow
public import VPFPChaos.Infra.Dynkin.Moments
public import VPFPChaos.Tracking.Core.Kolm.Markov

/-!
# Moments of the noise increments under the Wiener measure

For `0 ≤ s ≤ x`, the noise `trkS2_noise ν w s x = √(2ν) • (w x - w s)` (with the time
conversion `toNNReal`) is a Gaussian vector with `E ‖·‖^q = (2ν)^{q/2} (x-s)^{q/2} c_q`
(`trkCK_noise_moment`), where `c_q = ∫ ‖y‖^q` under the standard Gaussian.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory ProbabilityTheory VPFPChaos.Dynkin VPFPChaos.Tracking.S2 Set
open scoped NNReal

/-- The absolute moment `∫ ‖y‖^q` of the standard Gaussian on `Pos`. -/
noncomputable def trkCK_cstd (q : ℝ) : ℝ := ∫ y : Pos, ‖y‖ ^ q ∂(stdGaussian Pos)

/-- The noise increment is a time-shifted Wiener increment scaled by `√(2ν)`. -/
lemma trkCK_noise_eq_incr (ν : ℝ) (w : C(ℝ≥0, Pos)) {s x : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) :
    trkS2_noise ν w s x = (Real.sqrt (2 * ν) : ℝ) •
      (w (s.toNNReal + (x - s).toNNReal) - w s.toNNReal) := by
  have hx : x.toNNReal = s.toNNReal + (x - s).toNNReal := by
    rw [← Real.toNNReal_add hs (sub_nonneg.2 hsx)]
    congr 1
    ring
  unfold trkS2_noise noiseAt
  rw [hx]

/-- The `q`-th absolute moment of a noise increment under the Wiener measure. -/
lemma trkCK_noise_moment {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s x : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) {q : ℝ} (hq : 0 ≤ q) :
    ∫ w, ‖trkS2_noise ν w s x‖ ^ q ∂W =
      (Real.sqrt (2 * ν)) ^ q * (x - s) ^ (q / 2) * trkCK_cstd q := by
  have := hW.isProbabilityMeasure
  set σ := s.toNNReal with hσ
  set τ := (x - s).toNNReal with hτ
  have hΔ : ∀ w : C(ℝ≥0, Pos), ‖trkS2_noise ν w s x‖ ^ q =
      (Real.sqrt (2 * ν)) ^ q * ‖w (σ + τ) - w σ‖ ^ q := by
    intro w
    rw [trkCK_noise_eq_incr ν w hs hsx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  have hmeas : Measurable (fun w : C(ℝ≥0, Pos) => w (σ + τ) - w σ) := measurable_delta σ τ
  have hint : ∫ w, ‖w (σ + τ) - w σ‖ ^ q ∂W = ∫ y : Pos, ‖y‖ ^ q ∂(gaussPos τ) := by
    rw [← law_delta hW σ τ, integral_map hmeas.aemeasurable]
    exact (by fun_prop : Continuous fun y : Pos => ‖y‖ ^ q).aestronglyMeasurable
  rw [integral_congr_ae (Filter.Eventually.of_forall hΔ), integral_const_mul, hint,
    integral_norm_gaussPos]
  have hτx : ((τ : ℝ)) = x - s := Real.coe_toNNReal _ (sub_nonneg.2 hsx)
  rw [hτx, trkCK_cstd]
  ring

/-- Integrability of a single noise moment under the Wiener measure. -/
lemma trkCK_noise_integrable {ν : ℝ} {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s x : ℝ} (hs : 0 ≤ s) (hsx : s ≤ x) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun w => ‖trkS2_noise ν w s x‖ ^ q) W := by
  have := hW.isProbabilityMeasure
  set σ := s.toNNReal with hσ
  set τ := (x - s).toNNReal with hτ
  have hmeas : Measurable (fun w : C(ℝ≥0, Pos) => w (σ + τ) - w σ) := measurable_delta σ τ
  have hG : Integrable (fun y : Pos => ‖y‖ ^ q) (gaussPos τ) := integrable_norm_rpow_gaussPos hq τ
  have hG' : Integrable (fun y : Pos => ‖y‖ ^ q) (W.map (fun w : C(ℝ≥0, Pos) => w (σ + τ) - w σ)) := by
    rw [law_delta hW σ τ]
    exact hG
  have hM : Integrable (fun w : C(ℝ≥0, Pos) => ‖w (σ + τ) - w σ‖ ^ q) W :=
    (integrable_map_measure hG'.aestronglyMeasurable hmeas.aemeasurable).1 hG'
  have e : (fun w => ‖trkS2_noise ν w s x‖ ^ q) =
      fun w => (Real.sqrt (2 * ν)) ^ q * ‖w (σ + τ) - w σ‖ ^ q := by
    funext w
    rw [trkCK_noise_eq_incr ν w hs hsx, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
  rw [e]
  exact hM.const_mul _

/-- Joint continuity of `(w, u) ↦ ‖trkS2_noise ν w s u‖^q`. -/
lemma trkCK_noise_joint_cont (ν s q : ℝ) (hq : 0 ≤ q) :
    Continuous (fun p : C(ℝ≥0, Pos) × ℝ => ‖trkS2_noise ν p.1 s p.2‖ ^ q) := by
  have hev : Continuous (fun p : C(ℝ≥0, Pos) × ℝ => p.1 p.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hev2 : Continuous (fun p : C(ℝ≥0, Pos) × ℝ => p.1 s.toNNReal) :=
    (continuous_eval_const s.toNNReal).comp continuous_fst
  have hn : Continuous (fun p : C(ℝ≥0, Pos) × ℝ => trkS2_noise ν p.1 s p.2) := by
    unfold trkS2_noise noiseAt
    exact (continuous_const (y := (Real.sqrt (2 * ν) : ℝ))).smul (hev.sub hev2)
  exact hn.norm.rpow_const (fun _ => Or.inr hq)

/-- The product integrability needed for the Fubini exchange of `w` and `u`. -/
lemma trkCK_noise_prod_integrable {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (Function.uncurry fun (w : C(ℝ≥0, Pos)) (u : ℝ) => ‖trkS2_noise ν w s u‖ ^ q)
      (W.prod (volume.restrict (Ioc s (s + h)))) := by
  have := hW.isProbabilityMeasure
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (w : C(ℝ≥0, Pos)) (u : ℝ) =>
      ‖trkS2_noise ν w s u‖ ^ q) (W.prod (volume.restrict (Ioc s (s + h)))) :=
    (trkCK_noise_joint_cont ν s q hq).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun u hu => ?_)
    exact trkCK_noise_integrable hW hs (by linarith [hu.1]) hq
  · have hform : ∀ u ∈ Ioc s (s + h), ∫ w, ‖(Function.uncurry fun (w : C(ℝ≥0, Pos)) (u : ℝ) =>
        ‖trkS2_noise ν w s u‖ ^ q) (w, u)‖ ∂W =
        (Real.sqrt (2 * ν)) ^ q * (u - s) ^ (q / 2) * trkCK_cstd q := by
      intro u hu
      have hc : ∀ w : C(ℝ≥0, Pos), ‖(Function.uncurry fun (w : C(ℝ≥0, Pos)) (u : ℝ) =>
          ‖trkS2_noise ν w s u‖ ^ q) (w, u)‖ = ‖trkS2_noise ν w s u‖ ^ q := fun w =>
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
      rw [integral_congr_ae (Filter.Eventually.of_forall hc)]
      exact trkCK_noise_moment hν hW hs hu.1.le hq
    have hcont : Continuous (fun u : ℝ => (Real.sqrt (2 * ν)) ^ q * (u - s) ^ (q / 2) *
        trkCK_cstd q) :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
        (fun _ => Or.inr (by linarith))))).mul continuous_const
    have hI : IntegrableOn (fun u : ℝ => (Real.sqrt (2 * ν)) ^ q * (u - s) ^ (q / 2) *
        trkCK_cstd q) (Ioc s (s + h)) :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact hI.congr_fun (fun u hu => (hform u hu).symm) measurableSet_Ioc

/-- Fubini exchange: the expectation of a time integral of noise moments. -/
lemma trkCK_noise_fubini {ν : ℝ} (hν : 0 ≤ ν) {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) {q : ℝ} (hq : 0 ≤ q) :
    ∫ w, (∫ u in s..s + h, ‖trkS2_noise ν w s u‖ ^ q) ∂W =
      ∫ u in s..s + h, (Real.sqrt (2 * ν)) ^ q * (u - s) ^ (q / 2) * trkCK_cstd q := by
  have := hW.isProbabilityMeasure
  simp_rw [intervalIntegral.integral_of_le (show s ≤ s + h by linarith)]
  have hswap := integral_integral_swap (μ := W) (ν := volume.restrict (Ioc s (s + h)))
    (f := fun (w : C(ℝ≥0, Pos)) (u : ℝ) => ‖trkS2_noise ν w s u‖ ^ q)
    (trkCK_noise_prod_integrable hν hW hs hh hq)
  beta_reduce at hswap
  rw [hswap]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  exact trkCK_noise_moment hν hW hs hu.1.le hq

/-- Algebra: `J² ≤ L Q` from the nonnegativity of `Q - 2cJ + c²L` with `cL = J`. -/
lemma trkCK_alg_sq (J Q L c : ℝ) (hL : 0 < L) (hcL : c * L = J)
    (hnn : 0 ≤ Q - 2 * c * J + c ^ 2 * L) : J ^ 2 ≤ L * Q := by
  have h1 : c ^ 2 * L = c * J := by rw [← hcL]; ring
  have h2 : c * J ≤ Q := by linarith
  have h3 : J ^ 2 = L * (c * J) := by rw [← hcL]; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 hL.le

/-- Algebra: `J³ ≤ L² Q₃` from the nonnegativity of `Q₃ - 3c²J + 2c³L` with `cL = J`, `c ≥ 0`. -/
lemma trkCK_alg_cube (J Q L c : ℝ) (hL : 0 < L) (hcL : c * L = J)
    (hnn : 0 ≤ Q - 3 * c ^ 2 * J + 2 * c ^ 3 * L) : J ^ 3 ≤ L ^ 2 * Q := by
  have h1 : 3 * c ^ 2 * J = 3 * c ^ 3 * L := by rw [← hcL]; ring
  have h2 : c ^ 3 * L ≤ Q := by linarith
  have h3 : J ^ 3 = L ^ 2 * (c ^ 3 * L) := by rw [← hcL]; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `(∫_a^b f)² ≤ (b - a) ∫_a^b f²` for continuous nonnegative `f`. -/
lemma trkCK_sq_int_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u) {a b : ℝ}
    (hab : a < b) : (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, f u ^ 2 := by
  have hL : 0 < b - a := by linarith
  have hJ0 : 0 ≤ ∫ u in a..b, f u := intervalIntegral.integral_nonneg hab.le (fun u _ => hf0 u)
  have hc0 : 0 ≤ (∫ u in a..b, f u) / (b - a) := div_nonneg hJ0 hL.le
  have hcL := div_mul_cancel₀ (∫ u in a..b, f u) hL.ne'
  have hnn : 0 ≤ ∫ u in a..b, (f u - (∫ u in a..b, f u) / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun u _ => sq_nonneg _)
  have i1 : IntervalIntegrable (fun u => f u ^ 2) volume a b := (hf.pow 2).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun u => (-(2 * ((∫ u in a..b, f u) / (b - a)))) * f u) volume a b :=
    (hf.const_mul _).intervalIntegrable a b
  have i3 : IntervalIntegrable (fun _ : ℝ => ((∫ u in a..b, f u) / (b - a)) ^ 2) volume a b :=
    intervalIntegrable_const
  have hexp : ∫ u in a..b, (f u - (∫ u in a..b, f u) / (b - a)) ^ 2 =
      (∫ u in a..b, f u ^ 2) - 2 * ((∫ u in a..b, f u) / (b - a)) * (∫ u in a..b, f u) +
        ((∫ u in a..b, f u) / (b - a)) ^ 2 * (b - a) := by
    have e : ∀ u, (f u - (∫ u in a..b, f u) / (b - a)) ^ 2 =
        (f u ^ 2 + (-(2 * ((∫ u in a..b, f u) / (b - a)))) * f u) +
          ((∫ u in a..b, f u) / (b - a)) ^ 2 := fun u => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have key := trkCK_alg_sq (∫ u in a..b, f u) (∫ u in a..b, f u ^ 2) (b - a)
    ((∫ u in a..b, f u) / (b - a)) hL hcL (by linarith)
  linarith [key]

/-- `(∫_a^b f)³ ≤ (b - a)² ∫_a^b f³` for continuous nonnegative `f`. -/
lemma trkCK_cube_int_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ u, 0 ≤ f u) {a b : ℝ}
    (hab : a < b) : (∫ u in a..b, f u) ^ 3 ≤ (b - a) ^ 2 * ∫ u in a..b, f u ^ 3 := by
  have hL : 0 < b - a := by linarith
  have hJ0 : 0 ≤ ∫ u in a..b, f u := intervalIntegral.integral_nonneg hab.le (fun u _ => hf0 u)
  have hc0 : 0 ≤ (∫ u in a..b, f u) / (b - a) := div_nonneg hJ0 hL.le
  have hcL := div_mul_cancel₀ (∫ u in a..b, f u) hL.ne'
  have hnn : 0 ≤ ∫ u in a..b, (f u - (∫ u in a..b, f u) / (b - a)) ^ 2 * (f u + 2 * ((∫ u in a..b, f u) / (b - a))) :=
    intervalIntegral.integral_nonneg hab.le (fun u _ => mul_nonneg (sq_nonneg _) (by linarith [hf0 u, hc0]))
  have i1 : IntervalIntegrable (fun u => f u ^ 3) volume a b := (hf.pow 3).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun u => (-(3 * ((∫ u in a..b, f u) / (b - a)) ^ 2)) * f u) volume a b :=
    (hf.const_mul _).intervalIntegrable a b
  have i3 : IntervalIntegrable (fun _ : ℝ => 2 * ((∫ u in a..b, f u) / (b - a)) ^ 3) volume a b :=
    intervalIntegrable_const
  have hexp : ∫ u in a..b, (f u - (∫ u in a..b, f u) / (b - a)) ^ 2 *
        (f u + 2 * ((∫ u in a..b, f u) / (b - a))) =
      (∫ u in a..b, f u ^ 3) - 3 * ((∫ u in a..b, f u) / (b - a)) ^ 2 * (∫ u in a..b, f u) +
        2 * ((∫ u in a..b, f u) / (b - a)) ^ 3 * (b - a) := by
    have e : ∀ u, (f u - (∫ u in a..b, f u) / (b - a)) ^ 2 *
        (f u + 2 * ((∫ u in a..b, f u) / (b - a))) =
        (f u ^ 3 + (-(3 * ((∫ u in a..b, f u) / (b - a)) ^ 2)) * f u) +
          2 * ((∫ u in a..b, f u) / (b - a)) ^ 3 := fun u => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have key := trkCK_alg_cube (∫ u in a..b, f u) (∫ u in a..b, f u ^ 3) (b - a)
    ((∫ u in a..b, f u) / (b - a)) hL hcL (by linarith)
  linarith [key]

end VPFPChaos.Tracking.Core
