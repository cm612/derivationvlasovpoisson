module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H3.ANorm
public import VPFPChaos.Hierarchy.InitialDens
public import VPFPChaos.Infra.ODE.OnePath
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The `α = 0` initial bound of block H3

This module proves the special case `α = 0` of the H3 initial norm estimate
`Y_k(0) ≤ C^k exp(CNα²/a)`: for `α = 0` the exponential weight of `h_k` reduces to the
stopping indicator `χ_0`, so `h_k(0)` is dominated by the first `k` initial product
marginal.  The initial inverse-distance restriction bounds the interaction potential in
`𝔥_k` by `2 M₀ k`, and the `IsData` bound on `f_in` makes the remaining one-particle
integral factor and converge uniformly in `q ≥ 4`.  The constant is explicit and independent
of `N, ν, k, q, λ, Z`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The Gaussian weight `v ↦ exp (-2κ ‖v‖²)` is integrable on `ℝ³`. -/
lemma trkH3_init0_integrable_gaussian {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun v : Pos => Real.exp (-(2 * κ) * ‖v‖ ^ 2)) (volume : Measure Pos) := by
  have hb : 0 < ((2 * κ : ℝ) : ℂ).re := by
    simpa using (show 0 < 2 * κ by positivity)
  have hc : Integrable (fun v : Pos =>
      Complex.exp (-((2 * κ : ℝ) : ℂ) * ‖v‖ ^ 2)) (volume : Measure Pos) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := Pos) (b := ((2 * κ : ℝ) : ℂ)) (c := 0) (w := 0) hb
  have hre := hc.re
  have hEq : (fun v : Pos => Real.exp (-(2 * κ) * ‖v‖ ^ 2))
      = fun v : Pos => RCLike.re (Complex.exp (-((2 * κ : ℝ) : ℂ) * ‖v‖ ^ 2)) := by
    funext v
    have hsq_re : (((‖v‖ : ℂ) ^ 2)).re = ‖v‖ ^ 2 := by
      rw [pow_two, Complex.mul_re]
      simp
      ring
    have hsq_im : (((‖v‖ : ℂ) ^ 2)).im = 0 := by
      rw [pow_two, Complex.mul_im]
      simp
    simp [Complex.exp_re, hsq_re, hsq_im]
  rw [hEq]
  exact hre

/-- The Japanese-bracket weight `x ↦ (1 + ‖x‖²)^(-m/2)` is integrable on `ℝ³` for `m > 3`. -/
lemma trkH3_init0_integrable_jap {m : ℝ} (hm : 3 < m) :
    Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2))) (volume : Measure Pos) := by
  have hdim : (Module.finrank ℝ Pos : ℝ) < m := by
    have h : Module.finrank ℝ Pos = 3 := by
      simp [Pos, finrank_euclideanSpace_fin]
    rw [h]
    exact_mod_cast hm
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos))
    (r := m) hdim
  convert h using 1
  funext x
  congr 1
  ring

/-- The `x`-integral of the Japanese-bracket weight. -/
noncomputable def trkH3_init0_Xint (m : ℝ) : ℝ :=
  ∫ x : Pos, (1 + ‖x‖ ^ 2) ^ (-(m / 2))

/-- The `v`-integral of the Gaussian majorant. -/
noncomputable def trkH3_init0_Vint (κ : ℝ) : ℝ :=
  ∫ v : Pos, Real.exp (-(2 * κ) * ‖v‖ ^ 2)

/-- `Xint m` is nonnegative. -/
lemma trkH3_init0_Xint_nonneg (m : ℝ) : 0 ≤ trkH3_init0_Xint m := by
  unfold trkH3_init0_Xint
  refine integral_nonneg ?_
  intro x
  exact Real.rpow_nonneg (by positivity) _

/-- `Vint κ` is nonnegative. -/
lemma trkH3_init0_Vint_nonneg (κ : ℝ) : 0 ≤ trkH3_init0_Vint κ := by
  unfold trkH3_init0_Vint
  refine integral_nonneg ?_
  intro v
  exact Real.exp_pos _ |>.le

/-- One-particle `lintegral` bound used in the `α = 0` initial estimate. -/
lemma trkH3_init0_one_particle_lintegral_le {C0 m κ lam0 : ℝ}
    (hC0 : 0 ≤ C0) (hm : 3 < m) (hκ : 0 < κ) {q : ℕ} (hq : 4 ≤ q)
    (hlam0pos : 0 < lam0) (hlam0 : lam0 < min (κ / 2) (1 / 2))
    {fIn : Phase → ℝ} (hnn : ∀ z, 0 ≤ fIn z)
    (hbound : ∀ z : Phase, fIn z ≤
      C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))) :
    (∫⁻ z : Phase, ENNReal.ofReal
        (Real.exp (q * lam0 * ‖z.2‖ ^ 2) * (fIn z) ^ q *
          (1 + ‖z.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))
      ∂(volume : Measure Phase))
      ≤ ENNReal.ofReal (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hbase_pos : ∀ x : Pos, 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
  have hg_nn : ∀ x : Pos, 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := fun x =>
    Real.rpow_nonneg (hbase_pos x).le _
  have hB_nn : ∀ v : Pos, 0 ≤ Real.exp (-(2 * κ) * ‖v‖ ^ 2) := fun v =>
    (Real.exp_pos _).le
  have hpt : ∀ z : Phase,
      Real.exp (q * lam0 * ‖z.2‖ ^ 2) * (fIn z) ^ q *
          (1 + ‖z.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)
        ≤ C0 ^ q * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
            Real.exp (-(2 * κ) * ‖z.2‖ ^ 2) := by
    intro z
    set x : Pos := z.1
    set v : Pos := z.2
    set s : ℝ := ‖v‖ ^ 2
    have hs : 0 ≤ s := by positivity
    have hfpow : (fIn z) ^ q ≤
        (C0 * ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) *
          Real.exp (-(κ * s))) ^ q := by
      refine pow_le_pow_left₀ (hnn z) (hbound z) q
    have hexpκ : (Real.exp (-(κ * s))) ^ q = Real.exp (-((q : ℝ) * κ * s)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hAq : ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ^ q =
        (1 + ‖x‖ ^ 2) ^ ((-(m / 2)) * (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_mul (hbase_pos x).le]
    have hAprod : ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ^ q *
        (1 + ‖x‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) =
        (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := by
      rw [hAq, ← Real.rpow_add (hbase_pos x)]
      congr 1
      have hqreal : (q : ℝ) ≠ 0 := hqpos.ne'
      field_simp [hqreal]
      ring
    have hcomb : Real.exp (q * lam0 * s) * Real.exp (-((q : ℝ) * κ * s)) =
        Real.exp (-((q : ℝ) * (κ - lam0)) * s) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hcoef : (q : ℝ) * (κ - lam0) ≥ 2 * κ := by
      have hlt : lam0 < κ / 2 := lt_of_lt_of_le hlam0 (min_le_left _ _)
      have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hmid : κ / 2 ≤ κ - lam0 := by linarith
      have hmul : (4 : ℝ) * (κ - lam0) ≥ 4 * (κ / 2) :=
        mul_le_mul_of_nonneg_left hmid (by norm_num)
      nlinarith
    have hexp_le : Real.exp (-((q : ℝ) * (κ - lam0)) * s) ≤
        Real.exp (-(2 * κ) * s) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hCq : (C0 * ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) * Real.exp (-(κ * s))) ^ q =
        C0 ^ q * ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ^ q *
          (Real.exp (-(κ * s))) ^ q := by
      rw [mul_pow, mul_pow]
    calc Real.exp (q * lam0 * s) * (fIn z) ^ q *
          (1 + ‖x‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)
        ≤ Real.exp (q * lam0 * s) *
            ((C0 * ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) * Real.exp (-(κ * s))) ^ q) *
            (1 + ‖x‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) := by
          gcongr
      _ = C0 ^ q * Real.exp (q * lam0 * s) * Real.exp (-((q : ℝ) * κ * s)) *
            (((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ^ q *
              (1 + ‖x‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)) := by
          rw [hCq, hexpκ]
          ring
      _ = C0 ^ q * (Real.exp (q * lam0 * s) * Real.exp (-((q : ℝ) * κ * s))) *
            ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
          rw [hAprod]
          ring
      _ = C0 ^ q * Real.exp (-((q : ℝ) * (κ - lam0)) * s) *
            ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
          rw [hcomb]
      _ ≤ C0 ^ q * Real.exp (-(2 * κ) * s) *
            ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
          have hCq0 : 0 ≤ C0 ^ q := pow_nonneg hC0 q
          have hW0 : 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) := hg_nn x
          have hstep := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hCq0 hW0)
          nlinarith
      _ = C0 ^ q * ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) *
            Real.exp (-(2 * κ) * ‖v‖ ^ 2) := by
          rw [show s = ‖v‖ ^ 2 from rfl]
          ring
  -- Compare the lintegrals pointwise.
  have hmono : (∫⁻ z : Phase, ENNReal.ofReal
        (Real.exp (q * lam0 * ‖z.2‖ ^ 2) * (fIn z) ^ q *
          (1 + ‖z.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2))
        ∂(volume : Measure Phase))
      ≤ ∫⁻ z : Phase, ENNReal.ofReal
        (C0 ^ q * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
          Real.exp (-(2 * κ) * ‖z.2‖ ^ 2)) ∂(volume : Measure Phase) := by
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    exact hpt z
  refine hmono.trans ?_
  have hCq_nn : 0 ≤ C0 ^ q := pow_nonneg hC0 q
  have hfac : (∫⁻ z : Phase, ENNReal.ofReal
        (C0 ^ q * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
          Real.exp (-(2 * κ) * ‖z.2‖ ^ 2)) ∂(volume : Measure Phase))
      = ENNReal.ofReal (C0 ^ q) *
          (∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
            ∂(volume : Measure Pos)) *
          ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(2 * κ) * ‖v‖ ^ 2))
            ∂(volume : Measure Pos) := by
    have hA_meas : Measurable (fun x : Pos =>
        ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hB_meas : Measurable (fun v : Pos =>
        ENNReal.ofReal (Real.exp (-(2 * κ) * ‖v‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    let F : Pos → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (C0 ^ q) * ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
    let G : Pos → ℝ≥0∞ := fun v =>
      ENNReal.ofReal (Real.exp (-(2 * κ) * ‖v‖ ^ 2))
    have hEqfun : (fun z : Phase => ENNReal.ofReal
        (C0 ^ q * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
          Real.exp (-(2 * κ) * ‖z.2‖ ^ 2)))
        = fun z : Phase => F z.1 * G z.2 := by
      funext z
      rw [ENNReal.ofReal_mul (mul_nonneg hCq_nn (hg_nn z.1)),
        ENNReal.ofReal_mul hCq_nn]
    calc
      (∫⁻ z : Phase, ENNReal.ofReal
          (C0 ^ q * ((1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
            Real.exp (-(2 * κ) * ‖z.2‖ ^ 2)) ∂(volume : Measure Phase))
        = ∫⁻ z : Phase, F z.1 * G z.2 ∂(volume : Measure Phase) := by rw [hEqfun]
      _ = (∫⁻ x : Pos, F x ∂(volume : Measure Pos)) *
            ∫⁻ v : Pos, G v ∂(volume : Measure Pos) := by
          rw [Measure.volume_eq_prod Pos Pos]
          exact MeasureTheory.lintegral_prod_mul (μ := (volume : Measure Pos))
            (ν := (volume : Measure Pos)) (f := F) (g := G)
            ((measurable_const.mul hA_meas).aemeasurable) hB_meas.aemeasurable
      _ = ENNReal.ofReal (C0 ^ q) *
            (∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
              ∂(volume : Measure Pos)) *
            ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(2 * κ) * ‖v‖ ^ 2))
              ∂(volume : Measure Pos) := by
          simp only [F, G]
          rw [lintegral_const_mul _ hA_meas]
  rw [hfac]
  have hX_int := trkH3_init0_integrable_jap hm
  have hV_int := trkH3_init0_integrable_gaussian hκ
  have hXeq : (∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
      ∂(volume : Measure Pos)) = ENNReal.ofReal (trkH3_init0_Xint m) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hX_int
      (Filter.Eventually.of_forall hg_nn)).symm
  have hVeq : (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(2 * κ) * ‖v‖ ^ 2))
      ∂(volume : Measure Pos)) = ENNReal.ofReal (trkH3_init0_Vint κ) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hV_int
      (Filter.Eventually.of_forall hB_nn)).symm
  rw [hXeq, hVeq]
  rw [← ENNReal.ofReal_mul hCq_nn,
    ← ENNReal.ofReal_mul (mul_nonneg hCq_nn (trkH3_init0_Xint_nonneg m))]
