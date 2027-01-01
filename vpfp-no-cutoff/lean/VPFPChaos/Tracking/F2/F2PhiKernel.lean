module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import VPFPChaos.Tracking.Interface.F2
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.F2.Bias
public import VPFPChaos.Tracking.F3.Modulus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Block F2 support: spatial-average kernel estimates and exponential tails

Jensen's inequality for `exp` against the mollified probability density `κ(X - y) dy`,
one-sided and two-sided exponential moment bounds for the spatial average
`∫ κ(X - y) R(ω, y) dy`, and the resulting exponential tail estimate.  These are the
analytic core of the second tail conjunct of `trkF2All` (`(φ_a * R_t)(X_i(t))`).
-/

@[expose] public section
namespace VPFPChaos.Tracking.F2
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.F3
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Weighted Jensen inequality for `exp` with the mollified density `κ (x - ·)`. -/
lemma trkF2_exp_jensen_kernel {κ : Pos → ℝ} {x : Pos} {lam : ℝ}
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ_cont : Continuous κ)
    (hκ_cs : HasCompactSupport κ) (hκ_int : ∫ y : Pos, κ y = 1)
    {R : Pos → ℝ} (hRcont : Continuous R) :
    Real.exp (lam * ∫ y : Pos, κ (x - y) * R y) ≤
      ∫ y : Pos, κ (x - y) * Real.exp (lam * R y) := by
  classical
  let kx : Pos → ℝ := fun y => κ (x - y)
  have hsubcont : Continuous (fun z : Pos => x - z) :=
    (continuous_const : Continuous (fun _ : Pos => x)).sub continuous_id
  have hkx_cont : Continuous kx := hκ_cont.comp hsubcont
  have hKcompact : IsCompact (tsupport κ) := hκ_cs.isCompact
  have hkx_cs : HasCompactSupport kx := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hKcompact.image hsubcont) ?_
    intro y hy
    have hy' : κ (x - y) ≠ 0 := hy
    refine ⟨x - y, subset_tsupport κ hy', ?_⟩
    simp
  have hkx_int : Integrable kx volume :=
    hkx_cont.integrable_of_hasCompactSupport hkx_cs
  have hkx_integral : ∫ y : Pos, kx y = 1 := by
    have h := integral_sub_left_eq_self κ volume x
    simpa [kx, hκ_int] using h
  let dens : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (kx y)
  have hdens_meas : Measurable dens :=
    ENNReal.measurable_ofReal.comp hkx_cont.measurable
  let μ : Measure Pos := volume.withDensity dens
  have hμprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    dsimp [dens]
    rw [← ofReal_integral_eq_lintegral_ofReal hkx_int
      (Filter.Eventually.of_forall fun y => hκ0 (x - y))]
    rw [hkx_integral]
    norm_num
  haveI : IsProbabilityMeasure μ := hμprob
  have hdensity_eq : ∀ g : Pos → ℝ, (∫ y, g y ∂μ) = ∫ y, kx y * g y := by
    intro g
    calc ∫ y, g y ∂μ = ∫ y, (dens y).toReal • g y :=
          integral_withDensity_eq_integral_toReal_smul hdens_meas (Filter.Eventually.of_forall fun y => by simp [dens]) g
      _ = ∫ y, kx y * g y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          show (dens y).toReal • g y = kx y * g y
          rw [smul_eq_mul]
          have hdval : (dens y).toReal = kx y := ENNReal.toReal_ofReal (hκ0 (x - y))
          rw [hdval]
  have hR_int_vol : Integrable (fun y : Pos => kx y * R y) volume := by
    have hprod_cont : Continuous (fun y : Pos => kx y * R y) := hkx_cont.mul hRcont
    have hprod_cs : HasCompactSupport (fun y : Pos => kx y * R y) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hKcompact.image hsubcont) ?_
      intro y hy
      have hkxne : kx y ≠ 0 := left_ne_zero_of_mul hy
      have hy' : κ (x - y) ≠ 0 := hkxne
      refine ⟨x - y, subset_tsupport κ hy', ?_⟩
      simp
    exact hprod_cont.integrable_of_hasCompactSupport hprod_cs
  have hexp_int_vol : Integrable (fun y : Pos => kx y * Real.exp (lam * R y)) volume := by
    have hprod_cont : Continuous (fun y : Pos => kx y * Real.exp (lam * R y)) :=
      hkx_cont.mul (Real.continuous_exp.comp (continuous_const.mul hRcont))
    have hprod_cs : HasCompactSupport (fun y : Pos => kx y * Real.exp (lam * R y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hKcompact.image hsubcont) ?_
      intro y hy
      have hkxne : kx y ≠ 0 := left_ne_zero_of_mul hy
      have hy' : κ (x - y) ≠ 0 := hkxne
      refine ⟨x - y, subset_tsupport κ hy', ?_⟩
      simp
    exact hprod_cont.integrable_of_hasCompactSupport hprod_cs
  have hdens_toReal : ∀ y : Pos, (dens y).toReal = kx y :=
    fun y => ENNReal.toReal_ofReal (hκ0 (x - y))
  have hfunR : (fun y : Pos => (dens y).toReal • R y) = fun y => kx y * R y := by
    funext y
    rw [smul_eq_mul, hdens_toReal y]
  have hfunExp : (fun y : Pos => (dens y).toReal •
      Real.exp (lam * R y)) = fun y => kx y * Real.exp (lam * R y) := by
    funext y
    rw [smul_eq_mul, hdens_toReal y]
  have hR_int_μ : Integrable R μ := by
    rw [integrable_withDensity_iff_integrable_smul' hdens_meas
      (Filter.Eventually.of_forall fun y => by simp [dens])]
    rw [hfunR]
    exact hR_int_vol
  have hexp_int_μ : Integrable (fun y : Pos => Real.exp (lam * R y)) μ := by
    rw [integrable_withDensity_iff_integrable_smul' hdens_meas
      (Filter.Eventually.of_forall fun y => by simp [dens])]
    rw [hfunExp]
    exact hexp_int_vol
  have hlin_int_μ : Integrable (fun y : Pos => lam * R y) μ :=
    hR_int_μ.const_mul lam
  have hcomp_jensen := ConvexOn.map_integral_le
    (s := Set.univ) (f := fun y : Pos => lam * R y) (g := Real.exp)
    convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun y => Set.mem_univ _) hlin_int_μ hexp_int_μ
  have hint_eq_lin : ∫ y : Pos, lam * R y ∂μ = lam * ∫ y : Pos, R y ∂μ :=
    integral_const_mul lam R
  have hmoment_eq : ∫ y : Pos, R y ∂μ = ∫ y : Pos, kx y * R y := by
    rw [hdensity_eq R]
  have hexp_moment_eq : ∫ y : Pos, Real.exp (lam * R y) ∂μ =
      ∫ y : Pos, kx y * Real.exp (lam * R y) := hdensity_eq _
  rw [hint_eq_lin, hmoment_eq, hexp_moment_eq] at hcomp_jensen
  simpa [kx] using hcomp_jensen

/-- Integrability of `κ(x - ·) * f` for continuous compactly supported `κ` and
continuous `f`. -/
lemma trkF2_kernel_mul_integrable {κ : Pos → ℝ} {x : Pos}
    (hκ_cont : Continuous κ) (hκ_cs : HasCompactSupport κ)
    {f : Pos → ℝ} (hf : Continuous f) :
    Integrable (fun y : Pos => κ (x - y) * f y) volume := by
  have hsubcont : Continuous (fun z : Pos => x - z) :=
    (continuous_const : Continuous (fun _ : Pos => x)).sub continuous_id
  have hprod_cont : Continuous (fun y : Pos => κ (x - y) * f y) :=
    (hκ_cont.comp hsubcont).mul hf
  have hKcompact : IsCompact (tsupport κ) := hκ_cs.isCompact
  have hprod_cs : HasCompactSupport (fun y : Pos => κ (x - y) * f y) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hKcompact.image hsubcont) ?_
    intro y hy
    have hkxne : κ (x - y) ≠ 0 := left_ne_zero_of_mul hy
    refine ⟨x - y, subset_tsupport κ hkxne, ?_⟩
    simp
  exact hprod_cont.integrable_of_hasCompactSupport hprod_cs

set_option maxHeartbeats 800000 in
/-- **One-sided exponential moment of the spatial average** `∫ κ(X - y) R(·, y) dy`.
On the event `χ = 1`, the point `X` stays in the ball of radius `Rmax`, so the mollifier
`κ` is supported in a fixed ball and bounded by `B`; Jensen's inequality followed by
Tonelli reduces the exponential moment to the pointwise moments of `R`. -/
lemma trkF2_exp_average_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (χ : Ω → ℝ) (R : Ω → Pos → ℝ) (X : Ω → Pos)
    {κ : Pos → ℝ} {a lam C0 K Rmax B V : ℝ}
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ_cont : Continuous κ)
    (hκ_cs : HasCompactSupport κ) (hκ_int : ∫ y : Pos, κ y = 1)
    (hκ_bound : ∀ y, κ y ≤ B) (hB0 : 0 ≤ B) (hC00 : 0 ≤ C0)
    (hκ_supp : ∀ y, κ y ≠ 0 → ‖y‖ ≤ a / 2)
    (hχ01 : ∀ ω, χ ω = 0 ∨ χ ω = 1)
    (hχm : AEMeasurable χ μ)
    (hRm : AEMeasurable (fun p : Ω × Pos => R p.1 p.2) (μ.prod volume))
    (hXb : ∀ ω, χ ω = 1 → ‖X ω‖ ≤ Rmax)
    (hRcont : ∀ ω, χ ω = 1 → Continuous (fun y : Pos => R ω y))
    (hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ y : Pos,
      ∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω y)) ∂μ
        ≤ ENNReal.ofReal (C0 * Real.exp K))
    (hV : volume (Metric.ball (0 : Pos) (Rmax + a / 2 + 1)) ≤ ENNReal.ofReal V)
    (hV0 : 0 ≤ V)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ∫⁻ ω, ENNReal.ofReal
        (χ ω * Real.exp (ε * lam * (∫ y : Pos, κ (X ω - y) * R ω y)))
      ∂μ ≤ ENNReal.ofReal (C0 * (B * V) * Real.exp K) := by
  classical
  let r : ℝ := Rmax + a / 2 + 1
  let ind : Pos → ℝ := (Metric.ball (0 : Pos) r).indicator (fun _ => (1 : ℝ))
  let lam' : ℝ := ε * lam
  let g : Ω × Pos → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (B * ind p.2 * (χ p.1 * Real.exp (lam' * R p.1 p.2)))
  have hind_meas : Measurable ind :=
    measurable_const.indicator measurableSet_ball
  have hg_meas_real : AEMeasurable
      (fun p : Ω × Pos => B * ind p.2 * (χ p.1 * Real.exp (lam' * R p.1 p.2)))
      (μ.prod volume) := by
    have hχΩ : AEMeasurable (fun p : Ω × Pos => χ p.1) (μ.prod volume) :=
      hχm.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := volume))
    have hindΩ : AEMeasurable (fun p : Ω × Pos => ind p.2) (μ.prod volume) :=
      hind_meas.comp measurable_snd |>.aemeasurable
    have hexpΩ : AEMeasurable
        (fun p : Ω × Pos => Real.exp (lam' * R p.1 p.2)) (μ.prod volume) :=
      Real.continuous_exp.measurable.comp_aemeasurable (hRm.const_mul lam')
    have hχexp : AEMeasurable
        (fun p : Ω × Pos => χ p.1 * Real.exp (lam' * R p.1 p.2)) (μ.prod volume) :=
      hχΩ.mul hexpΩ
    have hBind : AEMeasurable (fun p : Ω × Pos => B * ind p.2) (μ.prod volume) :=
      (aemeasurable_const.mul hindΩ)
    exact hBind.mul hχexp
  have hg_meas : AEMeasurable (fun p : Ω × Pos => g p) (μ.prod volume) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_meas_real
  have hpoint : ∀ ω : Ω,
      ENNReal.ofReal (χ ω * Real.exp (lam' * (∫ y : Pos, κ (X ω - y) * R ω y)))
        ≤ ∫⁻ y : Pos, g (ω, y) ∂volume := by
    intro ω
    rcases hχ01 ω with hχz | hχo
    · rw [hχz]
      simp
    · have hXle : ‖X ω‖ ≤ Rmax := hXb ω hχo
      have hj := trkF2_exp_jensen_kernel (κ := κ) (x := X ω) (lam := lam')
        hκ0 hκ_cont hκ_cs hκ_int (hRcont ω hχo)
      have hexp_cont : Continuous (fun y : Pos => Real.exp (lam' * R ω y)) :=
        Real.continuous_exp.comp (continuous_const.mul (hRcont ω hχo))
      have hSint : Integrable
          (fun y : Pos => κ (X ω - y) * Real.exp (lam' * R ω y)) volume :=
        trkF2_kernel_mul_integrable hκ_cont hκ_cs hexp_cont
      have hSnn : ∀ y : Pos, 0 ≤ κ (X ω - y) * Real.exp (lam' * R ω y) :=
        fun y => mul_nonneg (hκ0 _) (Real.exp_pos _).le
      have hinner_bound : ∀ y : Pos,
          κ (X ω - y) ≤ B * ind y := by
        intro y
        by_cases hk : κ (X ω - y) = 0
        · rw [hk]
          exact mul_nonneg hB0 (Set.indicator_nonneg (fun _ _ => by norm_num) y)
        · have hsupp := hκ_supp (X ω - y) hk
          have hy_norm : ‖y‖ ≤ Rmax + a / 2 := by
            have hdecomp : y = X ω - (X ω - y) := by abel
            rw [hdecomp]
            exact (norm_sub_le _ _).trans (add_le_add hXle hsupp)
          have hy_lt : ‖y‖ < r := by dsimp [r]; linarith
          have hmem : y ∈ Metric.ball (0 : Pos) r := by
            rw [Metric.mem_ball]
            simpa [dist_eq_norm] using hy_lt
          dsimp only [ind]
          rw [Set.indicator_of_mem hmem]
          norm_num
          exact hκ_bound _
      calc ENNReal.ofReal (χ ω * Real.exp (lam' * (∫ y : Pos, κ (X ω - y) * R ω y)))
          = ENNReal.ofReal (Real.exp (lam' * (∫ y : Pos, κ (X ω - y) * R ω y))) := by
              rw [hχo]; norm_num
        _ ≤ ENNReal.ofReal (∫ y : Pos, κ (X ω - y) * Real.exp (lam' * R ω y)) :=
              ENNReal.ofReal_le_ofReal hj
        _ = ∫⁻ y : Pos,
              ENNReal.ofReal (κ (X ω - y) * Real.exp (lam' * R ω y)) :=
              ofReal_integral_eq_lintegral_ofReal hSint
                (Filter.Eventually.of_forall hSnn)
        _ ≤ ∫⁻ y : Pos, g (ω, y) ∂volume := by
              refine lintegral_mono fun y => ?_
              apply ENNReal.ofReal_le_ofReal
              show κ (X ω - y) * Real.exp (lam' * R ω y) ≤
                B * ind y * (χ ω * Real.exp (lam' * R ω y))
              rw [hχo]
              norm_num
              exact mul_le_mul_of_nonneg_right (hinner_bound y) (Real.exp_pos _).le
  have hstep1 : ∫⁻ ω : Ω,
        ENNReal.ofReal (χ ω * Real.exp (lam' * (∫ y : Pos, κ (X ω - y) * R ω y)))
        ∂μ ≤ ∫⁻ ω : Ω, ∫⁻ y : Pos, g (ω, y) ∂volume ∂μ :=
    lintegral_mono hpoint
  have hswap : ∫⁻ ω : Ω, ∫⁻ y : Pos, g (ω, y) ∂volume ∂μ =
      ∫⁻ y : Pos, ∫⁻ ω : Ω, g (ω, y) ∂μ ∂volume := by
    rw [← lintegral_prod (fun p : Ω × Pos => g p) hg_meas]
    exact lintegral_prod_symm (fun p : Ω × Pos => g p) hg_meas
  have hinner : ∀ y : Pos,
      ∫⁻ ω : Ω, g (ω, y) ∂μ ≤
        ENNReal.ofReal (B * ind y) * ENNReal.ofReal (C0 * Real.exp K) := by
    intro y
    have hconst : ∀ ω : Ω, g (ω, y) =
        ENNReal.ofReal (B * ind y) *
          ENNReal.ofReal (χ ω * Real.exp (lam' * R ω y)) := by
      intro ω
      dsimp [g]
      rw [ENNReal.ofReal_mul (mul_nonneg hB0
        (Set.indicator_nonneg (fun _ _ => by norm_num) y))]
    simp_rw [hconst]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_of_nonneg_left (hExp ε hε y) (by simp)
  have hy_bound : ∫⁻ y : Pos,
        ENNReal.ofReal (B * ind y) * ENNReal.ofReal (C0 * Real.exp K) ∂volume ≤
      ENNReal.ofReal (C0 * (B * V) * Real.exp K) := by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hli : ∫⁻ y : Pos, ENNReal.ofReal (B * ind y) ∂volume =
        ENNReal.ofReal B * volume (Metric.ball (0 : Pos) r) := by
      have hind_eq : (fun y : Pos => ENNReal.ofReal (B * ind y)) =
          (Metric.ball (0 : Pos) r).indicator (fun _ => ENNReal.ofReal B) := by
        funext y
        by_cases hy : y ∈ Metric.ball (0 : Pos) r <;> simp [ind, hy]
      rw [hind_eq, lintegral_indicator_const measurableSet_ball]
    rw [hli]
    have hV' : volume (Metric.ball (0 : Pos) r) ≤ ENNReal.ofReal V := by
      simpa [r] using hV
    have hBV : ENNReal.ofReal B * volume (Metric.ball (0 : Pos) r) ≤
        ENNReal.ofReal (B * V) := by
      calc ENNReal.ofReal B * volume (Metric.ball (0 : Pos) r)
          ≤ ENNReal.ofReal B * ENNReal.ofReal V := by gcongr
        _ = ENNReal.ofReal (B * V) := by rw [ENNReal.ofReal_mul hB0]
    calc (ENNReal.ofReal B * volume (Metric.ball (0 : Pos) r)) *
          ENNReal.ofReal (C0 * Real.exp K)
        ≤ ENNReal.ofReal (B * V) * ENNReal.ofReal (C0 * Real.exp K) := by gcongr
      _ = ENNReal.ofReal (C0 * (B * V) * Real.exp K) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hB0 hV0)]
          congr 1
          ring
  calc ∫⁻ ω : Ω,
        ENNReal.ofReal (χ ω * Real.exp (lam' * (∫ y : Pos, κ (X ω - y) * R ω y)))
        ∂μ
      ≤ ∫⁻ ω : Ω, ∫⁻ y : Pos, g (ω, y) ∂volume ∂μ := hstep1
    _ = ∫⁻ y : Pos, ∫⁻ ω : Ω, g (ω, y) ∂μ ∂volume := hswap
    _ ≤ ∫⁻ y : Pos,
        ENNReal.ofReal (B * ind y) * ENNReal.ofReal (C0 * Real.exp K) ∂volume :=
          lintegral_mono hinner
    _ ≤ ENNReal.ofReal (C0 * (B * V) * Real.exp K) := hy_bound

/-- **Two-sided exponential tail with a multiplicative prefactor `P`.** -/
lemma trkF2_chebyshev_tail_prefactor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (χ R : Ω → ℝ) (hχm : AEMeasurable χ μ) (hRm : AEMeasurable R μ)
    {lam δ K P : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hP : 0 ≤ P)
    (hχ0 : ∀ ω, 0 ≤ χ ω) (hχ1 : ∀ ω, χ ω ≤ 1)
    (hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω)) ∂μ
        ≤ ENNReal.ofReal (P * Real.exp K)) :
    μ {ω | χ ω = 1 ∧ δ < |R ω|} ≤
      ENNReal.ofReal (2 * P * Real.exp (K - lam * δ)) := by
  have hFmeas : ∀ ε : ℝ, AEMeasurable
      (fun ω : Ω => ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω))) μ := by
    intro ε
    have hlin : AEMeasurable (fun ω : Ω => ε * lam * R ω) μ :=
      hRm.const_mul (ε * lam)
    have hexp : AEMeasurable (fun ω : Ω => Real.exp (ε * lam * R ω)) μ :=
      Real.continuous_exp.measurable.comp_aemeasurable hlin
    have hmul : AEMeasurable (fun ω : Ω => χ ω * Real.exp (ε * lam * R ω)) μ :=
      hχm.mul hexp
    exact ENNReal.measurable_ofReal.comp_aemeasurable hmul
  have hone : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      μ {ω | χ ω = 1 ∧ δ < ε * R ω} ≤
        ENNReal.ofReal (P * Real.exp (K - lam * δ)) := by
    intro ε hε
    have hsub : {ω : Ω | χ ω = 1 ∧ δ < ε * R ω} ⊆
        {ω : Ω | ENNReal.ofReal (Real.exp (lam * δ)) ≤
          ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω))} := by
      intro ω hω
      rcases hω with ⟨hχ, hR⟩
      rw [Set.mem_ofPred_eq]
      apply ENNReal.ofReal_le_ofReal
      have hprod : lam * δ ≤ ε * lam * R ω := by
        have h1 : lam * δ ≤ lam * (ε * R ω) :=
          mul_le_mul_of_nonneg_left hR.le hlam
        have hcomm : ε * lam * R ω = lam * (ε * R ω) := by ring
        rw [hcomm]
        exact h1
      have hExpLe : Real.exp (lam * δ) ≤ Real.exp (ε * lam * R ω) :=
        Real.exp_le_exp.mpr hprod
      calc Real.exp (lam * δ) ≤ Real.exp (ε * lam * R ω) := hExpLe
        _ = 1 * Real.exp (ε * lam * R ω) := by ring
        _ ≤ χ ω * Real.exp (ε * lam * R ω) :=
            mul_le_mul_of_nonneg_right (by linarith [hχ1 ω]) (Real.exp_pos _).le
    have hMark := meas_ge_le_lintegral_div (hFmeas ε)
      (by positivity : ENNReal.ofReal (Real.exp (lam * δ)) ≠ 0)
      ENNReal.ofReal_ne_top
    calc μ {ω | χ ω = 1 ∧ δ < ε * R ω}
        ≤ (∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω)) ∂μ) /
            ENNReal.ofReal (Real.exp (lam * δ)) :=
          (measure_mono hsub).trans hMark
      _ ≤ ENNReal.ofReal (P * Real.exp K) / ENNReal.ofReal (Real.exp (lam * δ)) :=
          ENNReal.div_le_div_right (hExp ε hε) _
      _ = ENNReal.ofReal (P * Real.exp (K - lam * δ)) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
          congr 1
          rw [Real.exp_sub]
          ring
  have hone1 := hone 1 (Or.inl rfl)
  have hone2 := hone (-1) (Or.inr rfl)
  have hsubset : {ω : Ω | χ ω = 1 ∧ δ < |R ω|} ⊆
      {ω : Ω | χ ω = 1 ∧ δ < 1 * R ω} ∪
        {ω : Ω | χ ω = 1 ∧ δ < (-1) * R ω} := by
    intro ω hω
    rcases hω with ⟨hχ, hR⟩
    rcases le_total 0 (R ω) with hpos | hneg
    · left
      exact ⟨hχ, by simpa using hR.trans_le (by rw [abs_of_nonneg hpos])⟩
    · right
      exact ⟨hχ, by have : |R ω| = -R ω := abs_of_nonpos hneg; nlinarith⟩
  calc μ {ω | χ ω = 1 ∧ δ < |R ω|}
      ≤ μ ({ω : Ω | χ ω = 1 ∧ δ < 1 * R ω} ∪
          {ω : Ω | χ ω = 1 ∧ δ < (-1) * R ω}) := measure_mono hsubset
    _ ≤ μ {ω : Ω | χ ω = 1 ∧ δ < 1 * R ω} +
          μ {ω : Ω | χ ω = 1 ∧ δ < (-1) * R ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (P * Real.exp (K - lam * δ)) +
          ENNReal.ofReal (P * Real.exp (K - lam * δ)) := add_le_add hone1 hone2
    _ = ENNReal.ofReal (2 * P * Real.exp (K - lam * δ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
/-- **Tail of the spatial average under a pointwise exponential moment bound.** -/
lemma trkF2_tail_kernel_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (χ : Ω → ℝ) (R : Ω → Pos → ℝ) (X : Ω → Pos)
    {κ : Pos → ℝ} {a lam C0 K Rmax B V δ : ℝ}
    (hκ0 : ∀ y, 0 ≤ κ y) (hκ_cont : Continuous κ)
    (hκ_cs : HasCompactSupport κ) (hκ_int : ∫ y : Pos, κ y = 1)
    (hκ_bound : ∀ y, κ y ≤ B) (hB0 : 0 ≤ B) (hC00 : 0 ≤ C0)
    (hκ_supp : ∀ y, κ y ≠ 0 → ‖y‖ ≤ a / 2)
    (hχ01 : ∀ ω, χ ω = 0 ∨ χ ω = 1)
    (hχm : AEMeasurable χ μ)
    (hRm : AEMeasurable (fun p : Ω × Pos => R p.1 p.2) (μ.prod volume))
    (hXb : ∀ ω, χ ω = 1 → ‖X ω‖ ≤ Rmax)
    (hRcont : ∀ ω, χ ω = 1 → Continuous (fun y : Pos => R ω y))
    (hSm : AEMeasurable (fun ω : Ω => ∫ y : Pos, κ (X ω - y) * R ω y) μ)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ)
    (hExp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ y : Pos,
      ∫⁻ ω, ENNReal.ofReal (χ ω * Real.exp (ε * lam * R ω y)) ∂μ
        ≤ ENNReal.ofReal (C0 * Real.exp K))
    (hV : volume (Metric.ball (0 : Pos) (Rmax + a / 2 + 1)) ≤ ENNReal.ofReal V)
    (hV0 : 0 ≤ V) :
    μ {ω | χ ω = 1 ∧
        δ < |∫ y : Pos, κ (X ω - y) * R ω y|} ≤
      ENNReal.ofReal (2 * (C0 * (B * V)) * Real.exp (K - lam * δ)) := by
  have hχ0 : ∀ ω, 0 ≤ χ ω := by
    intro ω; rcases hχ01 ω with h | h <;> simp [h]
  have hχ1 : ∀ ω, χ ω ≤ 1 := by
    intro ω; rcases hχ01 ω with h | h <;> simp [h]
  have hmom : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ∫⁻ ω, ENNReal.ofReal
          (χ ω * Real.exp (ε * lam * (∫ y : Pos, κ (X ω - y) * R ω y))) ∂μ
        ≤ ENNReal.ofReal ((C0 * (B * V)) * Real.exp K) := by
    intro ε hε
    simpa only [mul_assoc] using
      trkF2_exp_average_moment χ R X hκ0 hκ_cont hκ_cs hκ_int hκ_bound hB0 hC00
        hκ_supp hχ01 hχm hRm hXb hRcont hExp hV hV0 ε hε
  have htail := trkF2_chebyshev_tail_prefactor χ
    (fun ω => ∫ y : Pos, κ (X ω - y) * R ω y) hχm hSm
    hlam hδ (mul_nonneg hC00 (mul_nonneg hB0 hV0)) hχ0 hχ1 hmom
  exact htail

end VPFPChaos.Tracking.F2
