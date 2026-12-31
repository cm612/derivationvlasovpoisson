module

public import VPFPChaos.Tracking.Interface.X2
public import VPFPChaos.Setting.Limit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

/-!
# X2: the initial component union bound (`omega`)

This file proves the first part of `VPFPChaos.Tracking.Interface.trkX2Shared`: the tail bound
`P(omega > w) <= C N^{-1} w^{-3}` for `w > 1`.  The only input on `f_in` used here is the
Gaussian/polynomial bound of `IsData`; the proof integrates the velocity variables first and
then bounds the spatial density by a convolution estimate.

Main declarations: `trkX2_velInt`, `trkX2_posInt` and `trkX2_lintegral_pair_majorant`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- `∫ exp (-κ |v|²) dv` on `ℝ³`, the constant obtained after integrating the velocity
variable in the initial density bound. -/
noncomputable def trkX2_velInt (κ : ℝ) : ℝ :=
  ∫ v : Pos, Real.exp (-(κ * ‖v‖ ^ 2))

/-- `∫ (1 + |x|²)^{-m/2} dx` on `ℝ³`, finite for `m > 3`. -/
noncomputable def trkX2_posInt (m : ℝ) : ℝ :=
  ∫ x : Pos, (1 + ‖x‖ ^ 2) ^ (-(m / 2))

/-- A constant `A = C0² (∫e^{-κ|v|²})² (∫(1+|x|²)^{-m/2}) (4π/3)` for the pair collision
bound. -/
noncomputable def trkX2_pairConst (C0 m κ : ℝ) : ℝ :=
  C0 ^ 2 * (trkX2_velInt κ) ^ 2 * trkX2_posInt m * (4 * Real.pi / 3)

/-- The Gaussian velocity integrand is integrable. -/
theorem trkX2_exp_integrable (κ : ℝ) (hκ : 0 < κ) :
    Integrable (fun v : Pos => Real.exp (-(κ * ‖v‖ ^ 2))) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos) (b := (κ : ℂ))
    (by simpa using hκ) 0 0
  have hre := hc.re
  refine hre.congr (Filter.Eventually.of_forall fun v => ?_)
  show RCLike.re (Complex.exp (-(κ : ℂ) * ↑‖v‖ ^ 2 + (0 : ℂ) * ↑(inner ℝ (0 : Pos) v))) = _
  rw [RCLike.re_to_complex, Complex.exp_re]
  have harg : (-(κ : ℂ) * ↑‖v‖ ^ 2 + (0 : ℂ) * ↑(inner ℝ (0 : Pos) v))
      = ((-(κ * ‖v‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero, mul_one]

/-- The Gaussian velocity integral is nonnegative. -/
theorem trkX2_velInt_nonneg (κ : ℝ) : 0 ≤ trkX2_velInt κ := by
  unfold trkX2_velInt
  exact integral_nonneg fun v => (Real.exp_pos _).le

/-- The Gaussian velocity integral is finite. -/
theorem trkX2_velInt_lt_top (κ : ℝ) (hκ : 0 < κ) :
    ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) < ⊤ :=
  Integrable.lintegral_lt_top (trkX2_exp_integrable κ hκ)

/-- The Gaussian velocity integral equals the `ℝ≥0∞` lower integral of its `ofReal`. -/
theorem trkX2_velInt_eq_lintegral (κ : ℝ) (hκ : 0 < κ) :
    ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2)))
      = ENNReal.ofReal (trkX2_velInt κ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (trkX2_exp_integrable κ hκ)
    (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le)]
  rfl

/-- The spatial polynomial integrand is integrable for `m > 3`. -/
theorem trkX2_poly_integrable (m : ℝ) (hm : 3 < m) :
    Integrable (fun x : Pos => (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Pos) (μ := (volume : Measure Pos))
    (r := m) (by simpa using hm)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  rw [neg_div]

/-- The spatial polynomial integral is nonnegative. -/
theorem trkX2_posInt_nonneg (m : ℝ) : 0 ≤ trkX2_posInt m := by
  unfold trkX2_posInt
  exact integral_nonneg fun x => Real.rpow_nonneg (by positivity) _

/-- The spatial polynomial integral is finite for `m > 3`. -/
theorem trkX2_posInt_lt_top (m : ℝ) (hm : 3 < m) :
    ∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) < ⊤ :=
  Integrable.lintegral_lt_top (trkX2_poly_integrable m hm)

/-- The spatial polynomial integral equals the `ℝ≥0∞` lower integral of its `ofReal`. -/
theorem trkX2_posInt_eq_lintegral (m : ℝ) (hm : 3 < m) :
    ∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
      = ENNReal.ofReal (trkX2_posInt m) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (trkX2_poly_integrable m hm)
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (by positivity) _)]
  rfl

/-- `(1 + |x|²)^{-m/2} ≤ 1` for `m > 0`. -/
theorem trkX2_poly_le_one (m : ℝ) (hm : 0 < m) (x : Pos) :
    (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ 1 := by
  have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hexp : -(m / 2) ≤ 0 := by linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hbase hexp

/-- The constant `trkX2_pairConst` is nonnegative when `C0 ≥ 0`. -/
theorem trkX2_pairConst_nonneg {C0 m κ : ℝ} (hC0 : 0 ≤ C0) :
    0 ≤ trkX2_pairConst C0 m κ := by
  unfold trkX2_pairConst
  have hv := trkX2_velInt_nonneg κ
  have hp := trkX2_posInt_nonneg m
  positivity

/-- **The initial density bound forces `C₀ > 0`.** -/
theorem trkX2_C0_pos {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hnn : ∀ z, 0 ≤ fIn z)
    (hmass : ∫⁻ z, ENNReal.ofReal (fIn z) = 1)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))) :
    0 < C0 := by
  by_contra hle
  have hle' : C0 ≤ 0 := le_of_not_gt hle
  have hz : ∀ z : Phase, fIn z = 0 := by
    intro z
    have hq : 0 < (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) := Real.rpow_pos_of_pos (by positivity) _
    have he : 0 < Real.exp (-(κ * ‖z.2‖ ^ 2)) := Real.exp_pos _
    have hprod : C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)) ≤ 0 := by
      have h1 : C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hq.le
      exact mul_nonpos_of_nonpos_of_nonneg h1 he.le
    have h0 := (hnn z).antisymm ((hbound z).trans hprod)
    exact h0.symm
  have hzero : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 0 := by
    simp [hz]
  rw [hzero] at hmass
  exact zero_ne_one hmass

/-- `initialMeasure fIn` is a probability measure when `∫ fIn = 1`. -/
theorem trkX2_initialMeasure_isProb (fIn : Phase → ℝ)
    (h : ∫⁻ z, ENNReal.ofReal (fIn z) = 1) :
    IsProbabilityMeasure (initialMeasure fIn) := by
  refine ⟨?_⟩
  unfold initialMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h

/-- A pair of points has the product law under the `N`-fold product measure. -/
theorem trkX2_pi_pair_measure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {s : Set (α × α)} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin N => μ) {X | (X i, X j) ∈ s} = (μ.prod μ) s := by
  classical
  have hind := (iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : α → α))
    (fun _ => aemeasurable_id)).indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 hind
  have h1 := (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq
  have hmap' : Measure.map (fun X : Fin N → α => (X i, X j))
      (Measure.pi fun _ : Fin N => μ) = μ.prod μ := by
    simpa only [Function.comp_apply, id_eq, h1, h2] using hmap
  have hm : Measurable fun X : Fin N → α => (X i, X j) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hpre : {X : Fin N → α | (X i, X j) ∈ s} =
      (fun X : Fin N → α => (X i, X j)) ⁻¹' s := rfl
  rw [hpre, ← Measure.map_apply hm hs, hmap']

/-- **The spatial convolution estimate.** If `A x = ofReal (C₀ (1+|x|²)^{-m/2})`,
`E v = ofReal (exp (-κ |v|²))` and `A x ≤ M`, then the fourfold integral over a pair of phases
with the pair-distance indicator is at most
`(∫ A) * M * (∫ E)² * volume (closedBall 0 δ)`. -/
theorem trkX2_lintegral_pair_majorant (A E : Pos → ℝ≥0∞) {M G : ℝ≥0∞} {δ : ℝ}
    (hAle : ∀ x, A x ≤ M) (hMtop : M ≠ ⊤)
    (hEne : ∀ v, E v ≠ ⊤)
    (hEint : ∫⁻ v : Pos, E v ∂(volume : Measure Pos) = G)
    (hGtop : G ≠ ⊤) :
    ∫⁻ p : Phase × Phase,
        (if ‖p.1.1 - p.2.1‖ ≤ δ then A p.1.1 * E p.1.2 * (A p.2.1 * E p.2.2) else 0)
        ∂(volume : Measure (Phase × Phase))
      ≤ (∫⁻ x : Pos, A x ∂(volume : Measure Pos))
          * (M * G * G * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3)) := by
  classical
  set B : Phase × Phase → ℝ≥0∞ := fun p =>
    if ‖p.1.1 - p.2.1‖ ≤ δ then A p.1.1 * E p.1.2 * (A p.2.1 * E p.2.2) else 0 with hB
  have hAne : ∀ x : Pos, A x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hMtop (hAle x)
  have hvol : ∀ x : Pos, (volume : Measure Pos) (Metric.closedBall x δ)
      = ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) := by
    intro x
    rw [EuclideanSpace.volume_closedBall_fin_three x δ]
    by_cases hδ : 0 ≤ δ
    · rw [← ENNReal.ofReal_pow hδ, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · have hδneg : δ < 0 := lt_of_not_ge hδ
      have hδ3 : δ ^ 3 < 0 := by
        have h2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδneg.ne
        nlinarith
      have hzero : ENNReal.ofReal δ = 0 := ENNReal.ofReal_eq_zero.2 hδneg.le
      have hzero3 : ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) = 0 := by
        apply ENNReal.ofReal_eq_zero.2
        have : (4 * Real.pi / 3) > 0 := by positivity
        nlinarith
      simp [hzero, hzero3]
  -- the inner `w` integral
  have h_w : ∀ (x : Pos) (v : Pos) (y : Pos),
      ∫⁻ w : Pos, B ((x, v), (y, w)) ∂(volume : Measure Pos)
        = (if ‖x - y‖ ≤ δ then (A x * E v * A y) * G else 0) := by
    intro x v y
    by_cases hc : ‖x - y‖ ≤ δ
    · have hfun : (fun w : Pos => B ((x, v), (y, w)))
          = fun w : Pos => (A x * E v * A y) * E w := by
        funext w
        simp only [hB, hc, ite_true]
        ac_rfl
      rw [hfun]
      have hfin : A x * E v * A y ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (hAne x) (hEne v)) (hAne y)
      rw [lintegral_const_mul' _ _ hfin, hEint]
      simp [hc]
    · have hfun : (fun w : Pos => B ((x, v), (y, w))) = fun _ : Pos => (0 : ℝ≥0∞) := by
        funext w
        simp [hB, hc]
      rw [hfun]
      simp [hc]
  -- the inner phase integral: integrate `w`, then `y`
  have h_inner_phase : ∀ z1 : Phase,
      ∫⁻ z2 : Phase, B (z1, z2) ∂(volume : Measure Phase)
        ≤ (A z1.1 * E z1.2) * (M * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) * G) := by
    intro z1
    rcases z1 with ⟨x, v⟩
    have h1 : ∫⁻ z2 : Phase, B ((x, v), z2) ∂(volume : Measure Phase)
        ≤ ∫⁻ y : Pos, ∫⁻ w : Pos, B ((x, v), (y, w))
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) :=
      lintegral_prod_le (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
        (fun z2 : Phase => B ((x, v), z2))
    refine h1.trans ?_
    have h2 : ∫⁻ y : Pos, ∫⁻ w : Pos, B ((x, v), (y, w))
        ∂(volume : Measure Pos) ∂(volume : Measure Pos)
        = ∫⁻ y : Pos, (if ‖x - y‖ ≤ δ then (A x * E v * A y) * G else 0)
            ∂(volume : Measure Pos) := by
      apply lintegral_congr
      intro y
      exact h_w x v y
    rw [h2]
    have h3 : ∫⁻ y : Pos, (if ‖x - y‖ ≤ δ then (A x * E v * A y) * G else 0)
        ∂(volume : Measure Pos)
        = (∫⁻ y : Pos, (if ‖x - y‖ ≤ δ then A x * E v * A y else 0)
            ∂(volume : Measure Pos)) * G := by
      have hfun : (fun y : Pos => (if ‖x - y‖ ≤ δ then (A x * E v * A y) * G else 0))
          = fun y : Pos => (if ‖x - y‖ ≤ δ then A x * E v * A y else 0) * G := by
        funext y; by_cases hc : ‖x - y‖ ≤ δ <;> simp [hc]
      rw [hfun, lintegral_mul_const' _ _ hGtop]
    rw [h3]
    have hfactor : A x * E v * (M * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) * G) =
        (A x * E v * (M * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3))) * G := by
      ac_rfl
    rw [hfactor]
    refine mul_le_mul_left ?_ G
    have h4 : ∀ y : Pos, (if ‖x - y‖ ≤ δ then A x * E v * A y else 0)
        ≤ (Metric.closedBall x δ).indicator (fun _ : Pos => A x * E v * M) y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall x δ
      · have hyd : ‖x - y‖ ≤ δ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
        simp only [Set.indicator_of_mem hy, hyd, if_true]
        gcongr
        exact hAle y
      · have hyd : ¬ ‖x - y‖ ≤ δ := by
          simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
        simp [Set.indicator_of_notMem hy, hyd]
    calc ∫⁻ y : Pos, (if ‖x - y‖ ≤ δ then A x * E v * A y else 0)
            ∂(volume : Measure Pos)
        ≤ ∫⁻ y : Pos, (Metric.closedBall x δ).indicator
            (fun _ : Pos => A x * E v * M) y ∂(volume : Measure Pos) :=
          lintegral_mono h4
      _ = (A x * E v * M) * (volume : Measure Pos) (Metric.closedBall x δ) :=
          lintegral_indicator_const Metric.isClosed_closedBall.measurableSet _
      _ = (A x * E v) * (M * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3)) := by
          rw [hvol x]
          ac_rfl
  -- integrate over the first phase
  have hstep1 : ∫⁻ p : Phase × Phase, B p ∂(volume : Measure (Phase × Phase))
      ≤ ∫⁻ z1 : Phase, ∫⁻ z2 : Phase, B (z1, z2)
          ∂(volume : Measure Phase) ∂(volume : Measure Phase) :=
    lintegral_prod_le (μ := (volume : Measure Phase)) (ν := (volume : Measure Phase)) B
  refine hstep1.trans ?_
  have hstep2 : ∫⁻ z1 : Phase, ∫⁻ z2 : Phase, B (z1, z2)
      ∂(volume : Measure Phase) ∂(volume : Measure Phase)
      ≤ ∫⁻ z1 : Phase, (A z1.1 * E z1.2) *
          (M * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) * G)
          ∂(volume : Measure Phase) :=
    lintegral_mono h_inner_phase
  refine hstep2.trans ?_
  set K : ℝ≥0∞ := M * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) * G with hK
  have hstep3 : ∫⁻ z1 : Phase, (A z1.1 * E z1.2) * K ∂(volume : Measure Phase)
      ≤ ∫⁻ x : Pos, ∫⁻ v : Pos, (A x * E v) * K
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) :=
    lintegral_prod_le (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
      (fun z1 : Phase => (A z1.1 * E z1.2) * K)
  refine hstep3.trans ?_
  have hKtop : K ≠ ⊤ := by
    unfold K
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hMtop ENNReal.ofReal_ne_top) hGtop
  have h4 : ∫⁻ x : Pos, ∫⁻ v : Pos, (A x * E v) * K
      ∂(volume : Measure Pos) ∂(volume : Measure Pos)
      = (∫⁻ x : Pos, A x ∂(volume : Measure Pos)) * (K * G) := by
    have hinner : ∀ x : Pos, ∫⁻ v : Pos, (A x * E v) * K
        ∂(volume : Measure Pos) = A x * (K * G) := by
      intro x
      have hfun : (fun v : Pos => (A x * E v) * K) = fun v : Pos => (A x * K) * E v := by
        funext v; ac_rfl
      rw [hfun]
      have hfin : A x * K ≠ ⊤ := ENNReal.mul_ne_top (hAne x) hKtop
      rw [lintegral_const_mul' _ _ hfin, hEint]
      rw [mul_assoc]
    calc ∫⁻ x : Pos, ∫⁻ v : Pos, (A x * E v) * K
            ∂(volume : Measure Pos) ∂(volume : Measure Pos)
        = ∫⁻ x : Pos, A x * (K * G) ∂(volume : Measure Pos) := by
          apply lintegral_congr; intro x; exact hinner x
      _ = (∫⁻ x : Pos, A x ∂(volume : Measure Pos)) * (K * G) :=
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top hKtop hGtop)
  rw [h4]
  have hKG : K * G = M * G * G * ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3) := by
    unfold K
    ac_rfl
  rw [hKG]

