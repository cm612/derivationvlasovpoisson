module

public import RieszChaos.Setting.Prelude
public import RieszChaos.ProofsB.RieszFlowAux
public import RieszChaos.Setting.PathLossProfile
public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.ProofsB.RieszFlowPotential
public import RieszChaos.ProofsB.KernelBridge
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Exact Riesz/Coulomb kernel geometry, radial integrals and angular cancellation

Standalone verified geometry facts for the Riesz kernel `rieszKernel α` on
`Pos = ℝ³`: exact ball and annulus radial integrals for the norm powers,
oddness cancellation of ball/annulus vector integrals, and sharp first-derivative formulas with explicit norm bounds, and gradient/potential identities.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.Geometry

open RieszChaos

noncomputable section

lemma finrank_pos_eq_three : Module.finrank ℝ Pos = 3 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
  rw [finrank_euclideanSpace]
  simp

lemma volume_real_ball_one_pos : (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) =
    4 * Real.pi / 3 := by
  have h := EuclideanSpace.volume_ball_fin_three (0 : Pos) 1
  rw [Measure.real_def, h]
  have hof : (ENNReal.ofReal (1 : ℝ)) = 1 := by simp
  rw [hof, one_pow, one_mul]
  have hpi : 0 ≤ Real.pi * 4 / 3 := by positivity
  rw [ENNReal.toReal_ofReal hpi]
  ring

/-- Exact `L^q` ball integral of the inverse norm on `ℝ³`:
`∫_{|z|<r} ‖z‖^{-q} = 4π r^{3-q}/(3-q)` for `q < 3`. -/
lemma integral_ball_rpow_norm {q r : ℝ} (hq0 : 0 < q) (hq : q < 3) (hr : 0 < r) :
    (∫ x in Metric.ball (0 : Pos) r, ‖x‖ ^ (-q) ∂(volume : Measure Pos)) =
      4 * Real.pi * r ^ (3 - q) / (3 - q) := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_pos_eq_three
  let g : ℝ → ℝ := fun y => if 0 < y ∧ y < r then y ^ (-q) else 0
  have hpoint : ∀ x : Pos,
      (Metric.ball (0 : Pos) r).indicator (fun x : Pos => ‖x‖ ^ (-q)) x =
        g ‖x‖ := by
    intro x
    rw [Set.indicator]
    have hmem : x ∈ Metric.ball (0 : Pos) r ↔ ‖x‖ < r := by
      rw [Metric.mem_ball, dist_zero_right]
    by_cases hx : x ∈ Metric.ball (0 : Pos) r
    · have hx' : ‖x‖ < r := hmem.mp hx
      by_cases hz : ‖x‖ = 0
      · have hxzero : x = 0 := norm_eq_zero.mp hz
        subst hxzero
        have h0 : (0 : Pos) ∈ Metric.ball (0 : Pos) r := by
          rw [Metric.mem_ball, dist_zero_right]
          simpa using hr
        simp [hz, g, Real.zero_rpow (neg_ne_zero.mpr hq0.ne')]
      · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hz)
        simp [hx, g, hpos, hx']
    · have hx' : ¬ ‖x‖ < r := fun h => hx (hmem.mpr h)
      by_cases hz : ‖x‖ = 0
      · have hxzero : x = 0 := norm_eq_zero.mp hz
        subst hxzero
        exfalso
        apply hx
        rw [Metric.mem_ball, dist_zero_right]
        simpa using hr
      · simp [hx, g, hx', hz]
  have hrw : (∫ x in Metric.ball (0 : Pos) r, ‖x‖ ^ (-q) ∂(volume : Measure Pos)) =
      ∫ x : Pos, (Metric.ball (0 : Pos) r).indicator (fun x : Pos => ‖x‖ ^ (-q)) x
        ∂(volume : Measure Pos) := by
    rw [MeasureTheory.integral_indicator measurableSet_ball]
  rw [hrw]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Pos)) g]
  rw [hdim]
  have hrad : (∫ y : ℝ in Set.Ioi 0, (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
      ∫ y : ℝ in Set.Ioo (0 : ℝ) r, y ^ (2 - q) := by
    have hfun : (fun y : ℝ => (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
        (Set.Ioo (0 : ℝ) r).indicator (fun y : ℝ => y ^ (2 - q)) := by
      funext y
      by_cases hy : y ∈ Set.Ioo (0 : ℝ) r
      · have hy0 : 0 < y := hy.1
        have hyr : y < r := hy.2
        rw [Set.indicator_of_mem hy]
        dsimp [g]
        rw [if_pos ⟨hy0, hyr⟩]
        rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
        congr 1
      · rw [Set.indicator_of_notMem hy]
        have hnot : ¬ (0 < y ∧ y < r) := fun h => hy ⟨h.1, h.2⟩
        simp [g, hnot]
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) r = Set.Ioo (0 : ℝ) r := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h.1, h⟩
    rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioo, hset]
  rw [hrad]
  have hIoo : (∫ y : ℝ in Set.Ioo (0 : ℝ) r, y ^ (2 - q)) =
      ∫ y : ℝ in (0 : ℝ)..r, y ^ (2 - q) := by
    rw [intervalIntegral.integral_of_le hr.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  have hmono : -1 < (2 - q) := by linarith
  rw [integral_rpow (Or.inl hmono)]
  have hpos : 0 < 3 - q := by linarith
  have hzero : (0 : ℝ) ^ (2 - q + 1) = 0 := by
    have hne : (2 - q + 1 : ℝ) ≠ 0 := by linarith
    exact Real.zero_rpow hne
  rw [hzero, sub_zero]
  have hcast : (2 - q + 1 : ℝ) = 3 - q := by ring
  rw [hcast]
  rw [volume_real_ball_one_pos]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have h3 : (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
  calc
    (3 : ℝ) * (4 * Real.pi / 3 * (r ^ (3 - q) / (3 - q)))
        = ((3 : ℝ) * (4 * Real.pi / 3)) * (r ^ (3 - q) / (3 - q)) := by ring
    _ = 4 * Real.pi * r ^ (3 - q) / (3 - q) := by
      rw [h3]
      field_simp [hpos.ne']

/-- Exact annular integral of the inverse norm on `ℝ³`:
`∫_{a<|z|<b} ‖z‖^{-q} = 4π (b^{3-q}-a^{3-q})/(3-q)` for `0<q<3` and `0<a<b`. -/
lemma integral_annulus_rpow_norm {q a b : ℝ} (hq : q < 3)
    (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}, ‖x‖ ^ (-q) ∂(volume : Measure Pos)) =
      4 * Real.pi * (b ^ (3 - q) - a ^ (3 - q)) / (3 - q) := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_pos_eq_three
  let S : Set Pos := {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}
  let g : ℝ → ℝ := fun y => if a < y ∧ y < b then y ^ (-q) else 0
  have hSmeas : MeasurableSet S := by
    have h1 : MeasurableSet {x : Pos | a < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have h2 : MeasurableSet {x : Pos | ‖x‖ < b} :=
      measurableSet_lt measurable_norm measurable_const
    exact h1.inter h2
  have hpoint : ∀ x : Pos, S.indicator (fun x : Pos => ‖x‖ ^ (-q)) x = g ‖x‖ := by
    intro x
    rw [Set.indicator]
    by_cases hx : x ∈ S
    · have hx' : a < ‖x‖ ∧ ‖x‖ < b := hx
      have hpos : 0 < ‖x‖ := lt_trans ha hx'.1
      simp [hx, g, hx', hpos]
    · have hx' : ¬ (a < ‖x‖ ∧ ‖x‖ < b) := fun h => hx h
      simp [hx, g, hx']
  have hrw : (∫ x in S, ‖x‖ ^ (-q) ∂(volume : Measure Pos)) =
      ∫ x : Pos, S.indicator (fun x : Pos => ‖x‖ ^ (-q)) x ∂(volume : Measure Pos) := by
    rw [MeasureTheory.integral_indicator hSmeas]
  rw [hrw]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Pos)) g]
  rw [hdim]
  have hrad : (∫ y : ℝ in Set.Ioi 0, (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
      ∫ y : ℝ in Set.Ioo a b, y ^ (2 - q) := by
    have hfun : (fun y : ℝ => (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
        (Set.Ioo a b).indicator (fun y : ℝ => y ^ (2 - q)) := by
      funext y
      by_cases hy : y ∈ Set.Ioo a b
      · have hy0 : 0 < y := lt_trans ha hy.1
        have hay : a < y := hy.1
        have hyb : y < b := hy.2
        rw [Set.indicator_of_mem hy]
        dsimp [g]
        rw [if_pos ⟨hay, hyb⟩]
        rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
        congr 1
      · rw [Set.indicator_of_notMem hy]
        have hnot : ¬ (a < y ∧ y < b) := fun h => hy ⟨h.1, h.2⟩
        simp [g, hnot]
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioo a b = Set.Ioo a b := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_trans ha h.1, h⟩
    rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioo, hset]
  rw [hrad]
  have hIoo : (∫ y : ℝ in Set.Ioo a b, y ^ (2 - q)) =
      ∫ y : ℝ in a..b, y ^ (2 - q) := by
    rw [intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  have hmono : -1 < (2 - q) := by linarith
  rw [integral_rpow (Or.inl hmono)]
  have hpos : 0 < 3 - q := by linarith
  have hcast : (2 - q + 1 : ℝ) = 3 - q := by ring
  rw [hcast]
  rw [volume_real_ball_one_pos]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have h3 : (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
  calc
    (3 : ℝ) * (4 * Real.pi / 3 * ((b ^ (3 - q) - a ^ (3 - q)) / (3 - q)))
        = ((3 : ℝ) * (4 * Real.pi / 3)) * ((b ^ (3 - q) - a ^ (3 - q)) / (3 - q)) := by ring
    _ = 4 * Real.pi * (b ^ (3 - q) - a ^ (3 - q)) / (3 - q) := by
      rw [h3]
      field_simp [hpos.ne']

/-- Exact logarithmic annular integral at the critical exponent `q = 3`:
`∫_{a<|z|<b} ‖z‖^{-3} = 4π log(b/a)` for `0<a<b`. -/
lemma integral_annulus_rpow_norm_three {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}, ‖x‖ ^ (-(3 : ℝ)) ∂(volume : Measure Pos)) =
      4 * Real.pi * Real.log (b / a) := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_pos_eq_three
  have hb : 0 < b := lt_trans ha hab
  let S : Set Pos := {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}
  let g : ℝ → ℝ := fun y => if a < y ∧ y < b then y ^ (-(3 : ℝ)) else 0
  have hSmeas : MeasurableSet S := by
    have h1 : MeasurableSet {x : Pos | a < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have h2 : MeasurableSet {x : Pos | ‖x‖ < b} :=
      measurableSet_lt measurable_norm measurable_const
    exact h1.inter h2
  have hpoint : ∀ x : Pos, S.indicator (fun x : Pos => ‖x‖ ^ (-(3 : ℝ))) x = g ‖x‖ := by
    intro x
    rw [Set.indicator]
    by_cases hx : x ∈ S
    · have hx' : a < ‖x‖ ∧ ‖x‖ < b := hx
      simp [hx, g, hx']
    · have hx' : ¬ (a < ‖x‖ ∧ ‖x‖ < b) := fun h => hx h
      simp [hx, g, hx']
  have hrw : (∫ x in S, ‖x‖ ^ (-(3 : ℝ)) ∂(volume : Measure Pos)) =
      ∫ x : Pos, S.indicator (fun x : Pos => ‖x‖ ^ (-(3 : ℝ))) x ∂(volume : Measure Pos) := by
    rw [MeasureTheory.integral_indicator hSmeas]
  rw [hrw]
  simp_rw [hpoint]
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Pos)) g]
  rw [hdim]
  have hrad : (∫ y : ℝ in Set.Ioi 0, (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
      ∫ y : ℝ in Set.Ioo a b, y⁻¹ := by
    have hfun : (fun y : ℝ => (y ^ (3 - 1 : ℕ) : ℝ) • g y) =
        (Set.Ioo a b).indicator (fun y : ℝ => y⁻¹) := by
      funext y
      by_cases hy : y ∈ Set.Ioo a b
      · have hy0 : 0 < y := lt_trans ha hy.1
        have hay : a < y := hy.1
        have hyb : y < b := hy.2
        rw [Set.indicator_of_mem hy]
        dsimp [g]
        rw [if_pos ⟨hay, hyb⟩]
        rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
        have hexp : ((2 : ℕ) : ℝ) + -(3 : ℝ) = -(1 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg_one]
      · rw [Set.indicator_of_notMem hy]
        have hnot : ¬ (a < y ∧ y < b) := fun h => hy ⟨h.1, h.2⟩
        simp [g, hnot]
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioo a b = Set.Ioo a b := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_trans ha h.1, h⟩
    rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioo, hset]
  rw [hrad]
  have hIoo : (∫ y : ℝ in Set.Ioo a b, y⁻¹) = ∫ y : ℝ in a..b, y⁻¹ := by
    rw [intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  rw [integral_inv_of_pos ha hb]
  rw [volume_real_ball_one_pos]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have h3 : (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
  calc
    (3 : ℝ) * (4 * Real.pi / 3 * Real.log (b / a))
        = ((3 : ℝ) * (4 * Real.pi / 3)) * Real.log (b / a) := by ring
    _ = 4 * Real.pi * Real.log (b / a) := by rw [h3]

/-- Pointwise norm-power identity for the Coulomb kernel: for `q > 0`,
`‖K(z)‖^q = |z|^{-2q}` everywhere (including `z = 0`). -/
lemma norm_rieszKernel_two_rpow {q : ℝ} (hq : 0 < q) (x : Pos) :
    ‖rieszKernel 2 x‖ ^ q = ‖x‖ ^ (-(2 * q)) := by
  by_cases hx : x = 0
  · subst hx
    rw [rieszKernel_zero, norm_zero, Real.zero_rpow hq.ne',
      Real.zero_rpow (by linarith : -(2 * q) ≠ 0)]
  · rw [norm_rieszKernel 2 hx]
    have h2 : (-(2 : ℝ)) * q = -(2 * q) := by ring
    rw [← h2, Real.rpow_mul (norm_nonneg x) (-(2 : ℝ)) q]

/-- Exact `L^q` ball integral of the Coulomb kernel norm:
`∫_{|z|<r} |K(z)|^q = 4π r^{3-2q}/(3-2q)` for `0 < q < 3/2`. -/
lemma integral_ball_rieszKernel_two_rpow {q r : ℝ} (hq0 : 0 < q) (hq : q < 3 / 2)
    (hr : 0 < r) :
    (∫ x in Metric.ball (0 : Pos) r, ‖rieszKernel 2 x‖ ^ q ∂(volume : Measure Pos)) =
      4 * Real.pi * r ^ (3 - 2 * q) / (3 - 2 * q) := by
  have hcongr : (∫ x in Metric.ball (0 : Pos) r, ‖rieszKernel 2 x‖ ^ q ∂(volume : Measure Pos)) =
      ∫ x in Metric.ball (0 : Pos) r, ‖x‖ ^ (-(2 * q)) ∂(volume : Measure Pos) := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    exact norm_rieszKernel_two_rpow hq0 x
  rw [hcongr]
  have h2q0 : 0 < 2 * q := by positivity
  have h2q : 2 * q < 3 := by linarith
  have h := integral_ball_rpow_norm (q := 2 * q) h2q0 h2q hr
  simpa [neg_mul] using h

/-- Exact annular integral of the Coulomb kernel `L^q` norm for `q < 3/2`. -/
lemma integral_annulus_rieszKernel_two_rpow {q a b : ℝ} (hq0 : 0 < q) (hq : q < 3 / 2)
    (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}, ‖rieszKernel 2 x‖ ^ q ∂(volume : Measure Pos)) =
      4 * Real.pi * (b ^ (3 - 2 * q) - a ^ (3 - 2 * q)) / (3 - 2 * q) := by
  have hcongr : (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        ‖rieszKernel 2 x‖ ^ q ∂(volume : Measure Pos)) =
      ∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}, ‖x‖ ^ (-(2 * q)) ∂(volume : Measure Pos) := by
    refine setIntegral_congr_fun ?_ fun x _ => norm_rieszKernel_two_rpow hq0 x
    have h1 : MeasurableSet {x : Pos | a < ‖x‖} :=
      measurableSet_lt measurable_const measurable_norm
    have h2 : MeasurableSet {x : Pos | ‖x‖ < b} :=
      measurableSet_lt measurable_norm measurable_const
    exact h1.inter h2
  rw [hcongr]
  have h2q : 2 * q < 3 := by linarith
  have h := integral_annulus_rpow_norm (q := 2 * q) h2q ha hab
  simpa [neg_mul] using h

/-- Exact logarithmic integral at the critical exponent `q = 3/2` (Coulomb):
`∫_{a<|z|<b} |K(z)|^{3/2} = 4π log(b/a)`. -/
lemma integral_annulus_rieszKernel_two_p32 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        ‖rieszKernel 2 x‖ ^ (3 / 2 : ℝ) ∂(volume : Measure Pos)) =
      4 * Real.pi * Real.log (b / a) := by
  have hcongr : (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        ‖rieszKernel 2 x‖ ^ (3 / 2 : ℝ) ∂(volume : Measure Pos)) =
      ∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        ‖x‖ ^ (-(3 : ℝ)) ∂(volume : Measure Pos) := by
    refine setIntegral_congr_fun ?_ fun x _ => ?_
    · have h1 : MeasurableSet {x : Pos | a < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      have h2 : MeasurableSet {x : Pos | ‖x‖ < b} :=
        measurableSet_lt measurable_norm measurable_const
      exact h1.inter h2
    · have h := norm_rieszKernel_two_rpow (by norm_num : (0 : ℝ) < 3 / 2) x
      have hexp : -(2 * (3 / 2 : ℝ)) = -(3 : ℝ) := by norm_num
      rw [hexp] at h
      exact h
  rw [hcongr]
  exact integral_annulus_rpow_norm_three ha hab

/-- Explicit critical truncated Coulomb integral for the target separation
scale `ε = N^{-3}` and outer radius `1`:
`∫_{N^{-3}<|z|<1} |K(z)|^{3/2} = 12π log N` for `N ≥ 2`. -/
lemma integral_truncated_rieszKernel_two_p32 (N : ℕ) (hN : 2 ≤ N) :
    (∫ x in {x : Pos | (N : ℝ) ^ (-(3 : ℝ)) < ‖x‖ ∧ ‖x‖ < 1},
        ‖rieszKernel 2 x‖ ^ (3 / 2 : ℝ) ∂(volume : Measure Pos)) =
      12 * Real.pi * Real.log (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hε1 : (N : ℝ) ^ (-(3 : ℝ)) < 1 := by
    have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have h := Real.rpow_lt_one_of_one_lt_of_neg h1 (by norm_num : -(3 : ℝ) < 0)
    simpa using h
  have h := integral_annulus_rieszKernel_two_p32 hε hε1
  rw [h]
  have hpow : (N : ℝ) ^ (-(3 : ℝ)) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hN0.le]
    exact congrArg Inv.inv (Real.rpow_natCast (N : ℝ) 3)
  have hratio : (1 : ℝ) / (N : ℝ) ^ (-(3 : ℝ)) = (N : ℝ) ^ 3 := by
    rw [hpow]
    have hN3 : (N : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hN0.ne'
    field_simp [hN3]
  rw [hratio, Real.log_pow]
  ring

/-- Exact short-range `L¹` mass of the Coulomb kernel:
`∫_{|z|<ε} |K(z)| = 4π ε`. -/
lemma integral_ball_norm_rieszKernel_two {ε : ℝ} (hε : 0 < ε) :
    (∫ x in Metric.ball (0 : Pos) ε, ‖rieszKernel 2 x‖ ∂(volume : Measure Pos)) =
      4 * Real.pi * ε := by
  have hcongr : (∫ x in Metric.ball (0 : Pos) ε, ‖rieszKernel 2 x‖ ∂(volume : Measure Pos)) =
      ∫ x in Metric.ball (0 : Pos) ε, ‖x‖ ^ (-(2 : ℝ)) ∂(volume : Measure Pos) := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    by_cases hx : x = 0
    · subst hx
      rw [rieszKernel_zero, norm_zero,
        Real.zero_rpow (by norm_num : -(2 : ℝ) ≠ 0)]
    · exact norm_rieszKernel 2 hx
  rw [hcongr]
  have h := integral_ball_rpow_norm (q := 2) (by norm_num) (by norm_num) hε
  norm_num at h
  simpa using h

/-- The Riesz kernel is odd, so its integral over any negation-invariant set
vanishes: this is the exact principal-value/angular cancellation of the
singular kernel over symmetric shells. -/
lemma integral_rieszKernel_eq_zero_of_neg_invariant {α : ℝ} {S : Set Pos}
    (hS : Neg.neg ⁻¹' S = S) :
    (∫ x in S, rieszKernel α x ∂(volume : Measure Pos)) = 0 := by
  have hmp : MeasurePreserving (fun x : Pos => -x) (volume : Measure Pos) (volume : Measure Pos) :=
    Measure.measurePreserving_neg (volume : Measure Pos)
  have hemb : MeasurableEmbedding (fun x : Pos => -x) :=
    Homeomorph.measurableEmbedding (Homeomorph.neg Pos)
  have hchange := hmp.setIntegral_preimage_emb hemb (fun x : Pos => rieszKernel α x) S
  rw [hS] at hchange
  have hneg : (∫ x in S, rieszKernel α (-x) ∂(volume : Measure Pos)) =
      -(∫ x in S, rieszKernel α x ∂(volume : Measure Pos)) := by
    have hfun : (fun x : Pos => rieszKernel α (-x)) =
        fun x : Pos => -(rieszKernel α x) := by
      funext x
      exact rieszKernel_neg α x
    rw [hfun]
    exact MeasureTheory.integral_neg (fun x : Pos => rieszKernel α x)
  have hEq : -(∫ x in S, rieszKernel α x ∂(volume : Measure Pos)) =
      ∫ x in S, rieszKernel α x ∂(volume : Measure Pos) := by
    rw [← hneg, hchange]
  set I : Pos := ∫ x in S, rieszKernel α x ∂(volume : Measure Pos)
  have hIeq : I = -I := hEq.symm
  have hsum : I + I = 0 := by
    have h' : I + I = I + (-I) := congrArg (fun x => I + x) hIeq
    rw [add_neg_cancel] at h'
    exact h' 
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    exact hsum
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Exact zero ball integral of the Riesz kernel around the origin. -/
lemma integral_ball_rieszKernel_eq_zero (α : ℝ) (r : ℝ) :
    (∫ x in Metric.ball (0 : Pos) r, rieszKernel α x ∂(volume : Measure Pos)) = 0 := by
  apply integral_rieszKernel_eq_zero_of_neg_invariant
  ext x
  simp [Metric.mem_ball, dist_zero_right, norm_neg]

/-- Exact zero annular integral of the Riesz kernel around the origin. -/
lemma integral_annulus_rieszKernel_eq_zero (α : ℝ) (a b : ℝ) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b}, rieszKernel α x ∂(volume : Measure Pos)) = 0 := by
  apply integral_rieszKernel_eq_zero_of_neg_invariant
  ext x
  simp [norm_neg]

/-- Exact zero ball integral of `x ↦ K(x-c)` on the ball of radius `r`
centred at `c`. -/
lemma integral_ball_shift_rieszKernel_eq_zero (α : ℝ) (c : Pos) (r : ℝ) :
    (∫ x in Metric.ball c r, rieszKernel α (x - c) ∂(volume : Measure Pos)) = 0 := by
  have hmp : MeasurePreserving (fun x : Pos => x + c)
      (volume : Measure Pos) (volume : Measure Pos) :=
    measurePreserving_add_right (volume : Measure Pos) c
  have hemb : MeasurableEmbedding (fun x : Pos => x + c) :=
    Homeomorph.measurableEmbedding (Homeomorph.addRight c)
  have hpre : (fun x : Pos => x + c) ⁻¹' Metric.ball c r = Metric.ball (0 : Pos) r := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have hchange := hmp.setIntegral_preimage_emb hemb
    (fun y : Pos => rieszKernel α (y - c)) (Metric.ball c r)
  rw [hpre] at hchange
  rw [← hchange]
  simpa using integral_ball_rieszKernel_eq_zero α r

/-- Exact zero annular integral of `x ↦ K(x-c)` on the annulus of radii
`a < b` centred at `c`. -/
lemma integral_annulus_shift_rieszKernel_eq_zero (α : ℝ) (c : Pos) (a b : ℝ) :
    (∫ x in {x : Pos | a < ‖x - c‖ ∧ ‖x - c‖ < b},
        rieszKernel α (x - c) ∂(volume : Measure Pos)) = 0 := by
  have hmp : MeasurePreserving (fun x : Pos => x + c)
      (volume : Measure Pos) (volume : Measure Pos) :=
    measurePreserving_add_right (volume : Measure Pos) c
  have hemb : MeasurableEmbedding (fun x : Pos => x + c) :=
    Homeomorph.measurableEmbedding (Homeomorph.addRight c)
  have hpre : (fun x : Pos => x + c) ⁻¹'
      {y : Pos | a < ‖y - c‖ ∧ ‖y - c‖ < b} =
      {x : Pos | a < ‖x‖ ∧ ‖x‖ < b} := by
    ext x
    simp
  have hchange := hmp.setIntegral_preimage_emb hemb
    (fun y : Pos => rieszKernel α (y - c))
    {y : Pos | a < ‖y - c‖ ∧ ‖y - c‖ < b}
  rw [hpre] at hchange
  rw [← hchange]
  simpa using integral_annulus_rieszKernel_eq_zero α a b

lemma apply_fderiv_rieszKernel {α : ℝ} {x : Pos} (hx : x ≠ 0) (v : Pos) :
    fderiv ℝ (rieszKernel α) x v =
      ‖x‖ ^ (-(1 + α)) • v +
        (((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * ⟪x, v⟫_ℝ) • x) := by
  rw [(RieszChaos.ProofsB.hasFDerivAt_rieszKernel (α := α) hx).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma norm_sub_mul_inner_smul_unit_le {α : ℝ} (hα : 1 ≤ α) {e v : Pos} (he : ‖e‖ = 1) :
    ‖v - ((1 + α) * ⟪e, v⟫_ℝ) • e‖ ≤ α * ‖v‖ := by
  have ht2 : (⟪e, v⟫_ℝ) ^ 2 ≤ ‖v‖ ^ 2 := by
    have h1 : |⟪e, v⟫_ℝ| ≤ ‖v‖ := by
      simpa [he] using abs_real_inner_le_norm e v
    have h2 := pow_le_pow_left₀ (abs_nonneg (⟪e, v⟫_ℝ)) h1 2
    simpa [sq_abs] using h2
  set c : ℝ := (1 + α) * ⟪e, v⟫_ℝ with hcdef
  have hsq : ‖v - c • e‖ ^ 2 ≤ (α * ‖v‖) ^ 2 := by
    have hsq_eq : ‖v - c • e‖ ^ 2 = ‖v‖ ^ 2 + (α ^ 2 - 1) * (⟪e, v⟫_ℝ) ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right]
      have hcomm : ⟪v, e⟫_ℝ = ⟪e, v⟫_ℝ := (real_inner_comm v e).symm
      rw [hcomm]
      have hnormc : ‖c • e‖ ^ 2 = c ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, one_pow, mul_one]
      rw [hnormc]
      dsimp [c]
      ring
    rw [hsq_eq]
    have hα2 : 0 ≤ α ^ 2 - 1 := by nlinarith
    calc ‖v‖ ^ 2 + (α ^ 2 - 1) * (⟪e, v⟫_ℝ) ^ 2
        ≤ ‖v‖ ^ 2 + (α ^ 2 - 1) * ‖v‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left ht2 hα2
          linarith
      _ = (α * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg v))).mp hsq

lemma norm_fderiv_rieszKernel_le_of_one_le {α : ℝ} (hα : 1 ≤ α) {x : Pos} (hx : x ≠ 0) :
    ‖fderiv ℝ (rieszKernel α) x‖ ≤ α * ‖x‖ ^ (-(1 + α)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set r : ℝ := ‖x‖ with hrdef
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hDv : fderiv ℝ (rieszKernel α) x v =
      r ^ (-(1 + α)) • (v - ((1 + α) * ⟪r⁻¹ • x, v⟫_ℝ) • (r⁻¹ • x)) := by
    rw [apply_fderiv_rieszKernel hx v]
    have hpow2 : r ^ (-(1 + α) - 2) = r ^ (-(1 + α)) * (r ^ 2)⁻¹ := by
      have h1 : r ^ (-(1 + α) - 2) = r ^ (-(1 + α)) * r ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hr]
        congr 1
      have h2 : r ^ (-(2 : ℝ)) = (r ^ 2)⁻¹ := by
        rw [Real.rpow_neg hr.le]
        exact congrArg Inv.inv (Real.rpow_natCast r 2)
      rw [h1, h2]
    rw [show ‖x‖ ^ (-(1 + α)) = r ^ (-(1 + α)) by rfl, hpow2]
    have hinner : ⟪r⁻¹ • x, v⟫_ℝ = r⁻¹ * ⟪x, v⟫_ℝ := by
      rw [real_inner_smul_left]
    rw [hinner]
    set t : ℝ := ⟪x, v⟫_ℝ with htdef
    set A : ℝ := r ^ (-(1 + α)) with hAdef
    have hc : (-(1 + α)) * (A * (r ^ 2)⁻¹) * t
        = - (A * ((1 + α) * (r⁻¹ * t) * r⁻¹)) := by
      dsimp [A]
      field_simp [hr.ne', hr2]
    rw [show (-(1 + α)) * (r ^ (-(1 + α)) * (r ^ 2)⁻¹) * t =
        (-(1 + α)) * (A * (r ^ 2)⁻¹) * t by rw [hAdef]]
    rw [hc, neg_smul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg]
    congr 2
    ring
  rw [hDv]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have he : ‖r⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hrdef, inv_mul_cancel₀ hr.ne']
  have hnorm := norm_sub_mul_inner_smul_unit_le hα he (v := v)
  calc r ^ (-(1 + α)) * ‖v - ((1 + α) * ⟪r⁻¹ • x, v⟫_ℝ) • (r⁻¹ • x)‖
      ≤ r ^ (-(1 + α)) * (α * ‖v‖) := by gcongr
    _ = α * ‖x‖ ^ (-(1 + α)) * ‖v‖ := by rw [hrdef]; ring

lemma norm_fderiv_rieszKernel_eq_of_one_le {α : ℝ} (hα : 1 ≤ α) {x : Pos} (hx : x ≠ 0) :
    ‖fderiv ℝ (rieszKernel α) x‖ = α * ‖x‖ ^ (-(1 + α)) := by
  apply le_antisymm (norm_fderiv_rieszKernel_le_of_one_le hα hx)
  set r : ℝ := ‖x‖ with hrdef
  have hr : 0 < r := norm_pos_iff.mpr hx
  set e : Pos := r⁻¹ • x with hedef
  have he_norm : ‖e‖ = 1 := by
    rw [hedef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hrdef, inv_mul_cancel₀ hr.ne']
  have he_mem : e ∈ Metric.sphere (0 : Pos) 1 := by
    simpa [Metric.mem_sphere, he_norm]
  have happ := ContinuousLinearMap.le_opNorm (fderiv ℝ (rieszKernel α) x) e
  -- evaluate derivative on e = x/|x|
  have hDe : fderiv ℝ (rieszKernel α) x e = -(α * r ^ (-(1 + α))) • e := by
    rw [apply_fderiv_rieszKernel hx e]
    have hinner : ⟪x, e⟫_ℝ = r := by
      rw [hedef, real_inner_smul_right, real_inner_self_eq_norm_sq, hrdef]
      field_simp [hr.ne']
    have hpow2 : r ^ (-(1 + α) - 2) = r ^ (-(1 + α)) * (r ^ 2)⁻¹ := by
      have h1 : r ^ (-(1 + α) - 2) = r ^ (-(1 + α)) * r ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hr]
        congr 1
      have h2 : r ^ (-(2 : ℝ)) = (r ^ 2)⁻¹ := by
        rw [Real.rpow_neg hr.le]
        exact congrArg Inv.inv (Real.rpow_natCast r 2)
      rw [h1, h2]
    rw [show ‖x‖ = r from rfl, hpow2, hinner, hedef, smul_smul]
    -- scalar identity
    rw [smul_smul, ← add_smul]
    congr 1
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    field_simp [hr.ne', hr2]
    ring
  rw [hDe] at happ
  have hDe_norm : ‖-(α * r ^ (-(1 + α))) • e‖ = α * r ^ (-(1 + α)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _)), he_norm, mul_one]
  rw [hDe_norm] at happ
  -- happ : α * r^(-(1+α)) ≤ ‖fderiv ...‖ * ‖e‖; ‖e‖=1
  simpa [he_norm, hrdef] using happ


/-- Euler homogeneity: `DK(x) x = -α K(x)` for the Riesz kernel. -/
lemma fderiv_rieszKernel_apply_self {α : ℝ} {x : Pos} (hx : x ≠ 0) :
    fderiv ℝ (rieszKernel α) x x = -(α • rieszKernel α x) := by
  rw [apply_fderiv_rieszKernel hx x, rieszKernel_of_ne_zero α hx]
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinner : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  rw [hinner]
  have hpow : ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-(1 + α)) := by
    have h1 : ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (-(1 + α)) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    simpa [Real.rpow_natCast] using h1
  have hcoef : (-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2
      = -(1 + α) * ‖x‖ ^ (-(1 + α)) := by
    calc (-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2
        = (-(1 + α)) * (‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2) := by ring
      _ = (-(1 + α)) * ‖x‖ ^ (-(1 + α)) := by rw [hpow]
  rw [hcoef, ← add_smul]
  have hcoef3 : ‖x‖ ^ (-(1 + α)) + -(1 + α) * ‖x‖ ^ (-(1 + α)) =
      -(α * ‖x‖ ^ (-(1 + α))) := by ring
  rw [hcoef3, neg_smul, smul_smul]

/-- Symmetry of the derivative matrix: the Riesz force field is curl-free
(it is the gradient of the Riesz potential). -/
lemma inner_fderiv_rieszKernel_symm {α : ℝ} {x : Pos} (hx : x ≠ 0) (v w : Pos) :
    ⟪fderiv ℝ (rieszKernel α) x v, w⟫_ℝ =
      ⟪v, fderiv ℝ (rieszKernel α) x w⟫_ℝ := by
  rw [apply_fderiv_rieszKernel hx v, apply_fderiv_rieszKernel hx w]
  have hA : 0 ≤ ‖x‖ ^ (-(1 + α)) := Real.rpow_nonneg (norm_nonneg x) _
  have hc : (-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) =
      -(1 + α) * ‖x‖ ^ (-(1 + α) - 2) := by ring
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x w, real_inner_comm x v]
  ring

/-- Trace/divergence identity: `tr DK(x) = (2-α)|x|^{-(1+α)}` in dimension
three; in particular the Coulomb kernel `α = 2` is divergence-free away
from the origin. -/
lemma trace_fderiv_rieszKernel {α : ℝ} {x : Pos} (hx : x ≠ 0) :
    (∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
      fderiv ℝ (rieszKernel α) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ) =
      (2 - α) * ‖x‖ ^ (-(1 + α)) := by
  have hcoord : ∀ i : Fin 3,
      ⟪EuclideanSpace.single i (1 : ℝ),
        fderiv ℝ (rieszKernel α) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
      ‖x‖ ^ (-(1 + α)) +
        ((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * x.ofLp i * x.ofLp i) := by
    intro i
    rw [apply_fderiv_rieszKernel hx]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h2 : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x.ofLp i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    have h1 : ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x.ofLp i := by
      rw [EuclideanSpace.inner_single_left]
      simp
    have h0 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 1 := by
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [h2, h1, h0]
    ring
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib]
  have hsum1 : (∑ _i : Fin 3, ‖x‖ ^ (-(1 + α))) = 3 * ‖x‖ ^ (-(1 + α)) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsumx : (∑ i : Fin 3, x.ofLp i * x.ofLp i) = ‖x‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq x
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hsum2 : (∑ i : Fin 3, (-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * x.ofLp i * x.ofLp i)
      = ((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) * (∑ i : Fin 3, x.ofLp i * x.ofLp i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc (∑ i : Fin 3, ‖x‖ ^ (-(1 + α))) +
        (∑ i : Fin 3, (-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2) * x.ofLp i * x.ofLp i)
      = 3 * ‖x‖ ^ (-(1 + α)) +
          ((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) * (∑ i : Fin 3, x.ofLp i * x.ofLp i) := by
        rw [hsum1, hsum2]
    _ = 3 * ‖x‖ ^ (-(1 + α)) +
          ((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) * ‖x‖ ^ 2 := by rw [hsumx]
    _ = (2 - α) * ‖x‖ ^ (-(1 + α)) := by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hpow : ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-(1 + α)) := by
        have h1 : ‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ (-(1 + α)) := by
          rw [← Real.rpow_add hr]
          congr 1
          ring
        simpa [Real.rpow_natCast] using h1
      calc 3 * ‖x‖ ^ (-(1 + α)) +
            ((-(1 + α)) * ‖x‖ ^ (-(1 + α) - 2)) * ‖x‖ ^ 2
          = 3 * ‖x‖ ^ (-(1 + α)) +
              (-(1 + α)) * (‖x‖ ^ (-(1 + α) - 2) * ‖x‖ ^ 2) := by ring
        _ = 3 * ‖x‖ ^ (-(1 + α)) + (-(1 + α)) * ‖x‖ ^ (-(1 + α)) := by rw [hpow]
        _ = (2 - α) * ‖x‖ ^ (-(1 + α)) := by ring

/-- The Coulomb kernel (`α = 2`) is divergence-free away from the origin. -/
lemma trace_fderiv_rieszKernel_two {x : Pos} (hx : x ≠ 0) :
    (∑ i : Fin 3, ⟪EuclideanSpace.single i (1 : ℝ),
      fderiv ℝ (rieszKernel 2) x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ) = 0 := by
  rw [trace_fderiv_rieszKernel hx]
  norm_num


lemma integrableOn_ball_rpow_norm_sub {q : ℝ} (hq : q < 3) (x : Pos) :
    IntegrableOn (fun y : Pos => ‖x - y‖ ^ (-q)) (Metric.ball x 1) volume := by
  have hα : q < Module.finrank ℝ Pos := by rw [finrank_pos_eq_three]; exact hq
  have hd : 1 ≤ Module.finrank ℝ Pos := by rw [finrank_pos_eq_three]; norm_num
  have hbase : IntegrableOn (fun y : Pos => ‖y‖ ^ (-q)) (Metric.ball 0 1) volume := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (μ := volume)
      (f := fun y : Pos => ‖y‖ ^ (-q)) (C := 1) (α := q) (r := 1) hd hα ?_ ?_
    · exact Filter.Eventually.of_forall fun y => by
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    · exact (measurable_norm.pow_const (-q)).aestronglyMeasurable
  have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hemb : MeasurableEmbedding (fun y : Pos => x - y) :=
    Homeomorph.measurableEmbedding (Homeomorph.subLeft x)
  have hpre : (fun y : Pos => x - y) ⁻¹' Metric.ball (0 : Pos) 1 = Metric.ball x 1 := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h := (hmp.integrableOn_comp_preimage hemb (f := fun t : Pos => ‖t‖ ^ (-q))
    (s := Metric.ball (0 : Pos) 1)).2 hbase
  rw [hpre] at h
  exact h

lemma weighted_rpow_norm_sub_integrable_bound {q : ℝ} (hq0 : 0 < q) (hq : q < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      (∫ y : Pos, ‖x - y‖ ^ (-q) * (1 + ‖y‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos)) ≤ C := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_pos_eq_three
  have hw_int : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) (volume : Measure Pos) := by
    have := integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    exact this
  set W : ℝ := ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos) with hWdef
  have hW0 : 0 ≤ W := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  let K : ℝ := 4 * Real.pi / (3 - q)
  have hK0 : 0 ≤ K := by
    rw [show K = 4 * Real.pi / (3 - q) from rfl]
    positivity
  refine ⟨K + W, add_nonneg hK0 hW0, fun x => ?_⟩
  let f : Pos → ℝ := fun y => ‖x - y‖ ^ (-q) * (1 + ‖y‖) ^ (-(4 : ℝ))
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun y : Pos => ‖x - y‖ ^ (-q)) :=
      (measurable_const.sub measurable_id).norm.pow_const _
    have h2 : Measurable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
      (measurable_const.add measurable_norm).pow_const _
    exact h1.mul h2
  have hB_int : IntegrableOn f B volume := by
    have hKint := integrableOn_ball_rpow_norm_sub hq x
    refine hKint.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas] with y hy
    have hw_le : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have hKnonneg : 0 ≤ ‖x - y‖ ^ (-q) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg hKnonneg (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_of_le_one_right hKnonneg hw_le
  have hBc_int : IntegrableOn f Bᶜ volume := by
    refine hw_int.integrableOn.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
    have hdist : 1 ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
      have : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
      rw [this] at hnot
      exact le_of_not_gt hnot
    have hKle : ‖x - y‖ ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdist (by linarith)
    have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw_nonneg)]
    exact mul_le_of_le_one_left hw_nonneg hKle
  have hfull_int : Integrable f volume := by
    have h := hB_int.union hBc_int
    have hunion : B ∪ Bᶜ = (univ : Set Pos) := by ext y; simp
    rw [hunion] at h
    simpa [IntegrableOn] using h
  have hsplit : (∫ y : Pos, f y ∂volume) = (∫ y in B, f y ∂volume) +
      (∫ y in Bᶜ, f y ∂volume) := by
    rw [← integral_add_compl hBmeas hfull_int]
  rw [hsplit]
  have hB_le : (∫ y in B, f y ∂volume) ≤ K := by
    have hraw : (∫ y in B, ‖x - y‖ ^ (-q) ∂volume) = K := by
      have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hemb : MeasurableEmbedding (fun y : Pos => x - y) :=
        Homeomorph.measurableEmbedding (Homeomorph.subLeft x)
      have hpre : (fun y : Pos => x - y) ⁻¹' Metric.ball (0 : Pos) 1 = B := by
        ext y
        simp [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      have hchg := hmp.setIntegral_preimage_emb hemb (fun t : Pos => ‖t‖ ^ (-q))
        (Metric.ball (0 : Pos) 1)
      rw [hpre] at hchg
      rw [hchg]
      have h := integral_ball_rpow_norm (q := q) hq0 hq zero_lt_one
      norm_num at h
      simpa [K] using h
    have hKint := integrableOn_ball_rpow_norm_sub hq x
    have hmono : (∫ y in B, f y ∂volume) ≤ ∫ y in B, ‖x - y‖ ^ (-q) ∂volume := by
      refine setIntegral_mono_on hB_int hKint hBmeas fun y _ => ?_
      have hw_le : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
      have hKnonneg : 0 ≤ ‖x - y‖ ^ (-q) := Real.rpow_nonneg (norm_nonneg _) _
      exact mul_le_of_le_one_right hKnonneg hw_le
    exact hmono.trans_eq hraw
  have hBc_le : (∫ y in Bᶜ, f y ∂volume) ≤ W := by
    have hmono : (∫ y in Bᶜ, f y ∂volume) ≤
        ∫ y in Bᶜ, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂volume := by
      refine setIntegral_mono_on hBc_int hw_int.integrableOn hBmeas.compl fun y hy => ?_
      have hdist : 1 ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
        have : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [this] at hnot
        exact le_of_not_gt hnot
      have hKle : ‖x - y‖ ^ (-q) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hdist (by linarith)
      have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      calc ‖x - y‖ ^ (-q) * (1 + ‖y‖) ^ (-(4 : ℝ))
          ≤ 1 * (1 + ‖y‖) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_right hKle hw_nonneg
        _ = (1 + ‖y‖) ^ (-(4 : ℝ)) := one_mul _
    have htail : (∫ y in Bᶜ, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂volume) ≤ W := by
      exact setIntegral_le_integral hw_int
        (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (by positivity) _)
    exact hmono.trans htail
  linarith


lemma phase_bracket_neg8_le_prod (z : Phase) :
    japaneseBracket z ^ (-(8 : ℝ)) ≤
      4 * (1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖ ^ 2) ^ (-(2 : ℝ)) := by
  have hsq : japaneseBracket z ^ (2 : ℕ) = 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
    rw [japaneseBracket_sq]
    simp [phaseNormSq]
    ring
  have hpos : 0 < japaneseBracket z := japaneseBracket_pos z
  set A : ℝ := 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 with hAdef
  set X : ℝ := 1 + ‖z.1‖ ^ 2 with hXdef
  set Y : ℝ := 1 + ‖z.2‖ ^ 2 with hYdef
  set P : ℝ := 1 + ‖z.1‖ with hPdef
  have hA : 0 < A := by positivity
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hP : 0 < P := by positivity
  have hstep : japaneseBracket z ^ (-(8 : ℝ)) = A ^ (-(4 : ℝ)) := by
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hsq]
    rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hA.le,
      Real.rpow_natCast]
  rw [hstep]
  have hXY : X * Y ≤ A ^ 2 := by
    dsimp [X, Y, A]
    nlinarith [sq_nonneg (‖z.1‖ ^ 2), sq_nonneg (‖z.2‖ ^ 2),
      mul_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖),
      sq_nonneg (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2)]
  have h1 : (A ^ (2 : ℕ)) ^ (-(2 : ℝ)) ≤ (X * Y) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hX hY) hXY (by norm_num)
  have hL : (A ^ (2 : ℕ)) ^ (-(2 : ℝ)) = A ^ (-(4 : ℝ)) := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA.le]
    norm_num
  have hR : (X * Y) ^ (-(2 : ℝ)) = X ^ (-(2 : ℝ)) * Y ^ (-(2 : ℝ)) :=
    Real.mul_rpow hX.le hY.le
  rw [hL, hR] at h1
  -- bound X^{-2} by 4 P^{-4}
  have hXbound : X ^ (-(2 : ℝ)) ≤ 4 * P ^ (-(4 : ℝ)) := by
    have hbase : P ^ 2 ≤ 2 * X := by
      dsimp [P, X]
      nlinarith [sq_nonneg (‖z.1‖ - 1), norm_nonneg z.1]
    have hX4 : P ^ 4 ≤ 4 * X ^ 2 := by
      have hp2 : (P ^ 2) ^ 2 ≤ (2 * X) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hbase 2
      have hX2 : 0 < X ^ 2 := by positivity
      nlinarith [hp2, sq_nonneg X]
    -- turn into reciprocal inequality
    have hX2eq : X ^ (-(2 : ℝ)) = (X ^ 2)⁻¹ := by
      rw [Real.rpow_neg hX.le]
      exact congrArg Inv.inv (Real.rpow_natCast X 2)
    have hP4eq : P ^ (-(4 : ℝ)) = (P ^ 4)⁻¹ := by
      rw [Real.rpow_neg hP.le]
      exact congrArg Inv.inv (Real.rpow_natCast P 4)
    rw [hX2eq, hP4eq]
    have hX2 : 0 < X ^ 2 := by positivity
    have hP4 : 0 < P ^ 4 := by positivity
    have hquarter : 0 < P ^ 4 / 4 := by positivity
    have hdiv : P ^ 4 / 4 ≤ X ^ 2 := by linarith
    have htmp : (X ^ 2)⁻¹ ≤ (P ^ 4 / 4)⁻¹ := (inv_le_inv₀ hX2 hquarter).2 hdiv
    have hquarter_eq : (P ^ 4 / 4)⁻¹ = 4 * (P ^ 4)⁻¹ := by
      rw [inv_div, div_eq_mul_inv]
    rw [hquarter_eq] at htmp
    exact htmp
  calc A ^ (-(4 : ℝ)) ≤ X ^ (-(2 : ℝ)) * Y ^ (-(2 : ℝ)) := h1
    _ ≤ (4 * P ^ (-(4 : ℝ))) * Y ^ (-(2 : ℝ)) := by
      gcongr
    _ = 4 * P ^ (-(4 : ℝ)) * Y ^ (-(2 : ℝ)) := by ring



lemma measurable_rieszKernel_geometry (α : ℝ) : Measurable (rieszKernel α) := by
  unfold rieszKernel
  refine Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const ?_
  exact ((measurable_norm.pow_const _).smul measurable_id)

lemma integrable_rpow_norm_sub_mul_weight {q : ℝ} (hq0 : 0 < q) (hq : q < 3) (x : Pos) :
    Integrable (fun y : Pos => ‖x - y‖ ^ (-q) * (1 + ‖y‖) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := by
  have hw_int : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) (volume : Measure Pos) := by
    have := integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    exact this
  let f : Pos → ℝ := fun y => ‖x - y‖ ^ (-q) * (1 + ‖y‖) ^ (-(4 : ℝ))
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun y : Pos => ‖x - y‖ ^ (-q)) :=
      (measurable_const.sub measurable_id).norm.pow_const _
    have h2 : Measurable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
      (measurable_const.add measurable_norm).pow_const _
    exact h1.mul h2
  have hB_int : IntegrableOn f B volume := by
    have hKint := integrableOn_ball_rpow_norm_sub hq x
    refine hKint.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas] with y hy
    have hw_le : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have hKnonneg : 0 ≤ ‖x - y‖ ^ (-q) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg (mul_nonneg hKnonneg (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_of_le_one_right hKnonneg hw_le
  have hBc_int : IntegrableOn f Bᶜ volume := by
    refine hw_int.integrableOn.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
    have hdist : 1 ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
      have : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
      rw [this] at hnot
      exact le_of_not_gt hnot
    have hKle : ‖x - y‖ ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdist (by linarith)
    have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hw_nonneg)]
    exact mul_le_of_le_one_left hw_nonneg hKle
  have h := hB_int.union hBc_int
  have hunion : B ∪ Bᶜ = (univ : Set Pos) := by ext y; simp
  rw [hunion] at h
  simpa only [IntegrableOn, Measure.restrict_univ] using h

/-- Profile-level Gaussian weighted `L^p` row bound for the Coulomb kernel:
for every `0 < p < 3/2`, uniformly in time and spatial point,
`∫_z |K(x-z_x)|^p f_t(z) dz ≤ C`. -/
lemma profile_phase_kernel_pow_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {p : ℝ} (hp0 : 0 < p) (hp : p < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      (∫ y : Phase, ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖
        ∂(volume : Measure Phase)) ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ := RieszChaos.ProofsB.pl_decay_value h
  have hq0 : 0 < 2 * p := by positivity
  have hq : 2 * p < 3 := by linarith
  obtain ⟨Cq, hCq0, hCq⟩ := weighted_rpow_norm_sub_integrable_bound hq0 hq
  have hv_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  let Wv : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)) ∂(volume : Measure Pos)
  have hWv0 : 0 ≤ Wv := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  refine ⟨Cf * 4 * Cq * Wv, by positivity, fun t ht x => ?_⟩
  let S : Pos → ℝ := fun y1 => ‖x - y1‖ ^ (-(2 * p)) * (1 + ‖y1‖) ^ (-(4 : ℝ))
  let V : Pos → ℝ := fun y2 => (1 + ‖y2‖ ^ 2) ^ (-(2 : ℝ))
  have hS_int : Integrable S (volume : Measure Pos) :=
    integrable_rpow_norm_sub_mul_weight hq0 hq x
  have hV_int : Integrable V (volume : Measure Pos) := hv_int
  have hmaj_int : Integrable (fun y : Phase => (Cf * 4) * (S y.1 * V y.2))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact (hS_int.mul_prod hV_int).const_mul (Cf * 4)
  have hmeas_f : Measurable (fun y : Phase => ‖f t y‖) :=
    (h.contDiff_two t ht).continuous.norm.measurable
  have hmeas_K : Measurable (fun y : Phase => ‖rieszKernel 2 (x - position y)‖ ^ p) := by
    have hKmeas : Measurable (fun y : Phase => rieszKernel 2 (x - position y)) :=
      (measurable_rieszKernel_geometry 2).comp
        (measurable_const.sub (measurable_fst : Measurable fun y : Phase => y.1))
    exact hKmeas.norm.pow_const p
  have hint_meas : AEStronglyMeasurable
      (fun y : Phase => ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖)
      (volume : Measure Phase) := (hmeas_K.mul hmeas_f).aestronglyMeasurable
  have hpt : ∀ y : Phase,
      ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖ ≤
        (Cf * 4) * (S y.1 * V y.2) := by
    intro y
    have hK : ‖rieszKernel 2 (x - position y)‖ ^ p = ‖x - y.1‖ ^ (-(2 * p)) := by
      simpa [position] using norm_rieszKernel_two_rpow hp0 (x - y.1)
    have hf : ‖f t y‖ ≤ Cf * japaneseBracket y ^ (-(8 : ℝ)) := hCf t ht y
    have hbr := phase_bracket_neg8_le_prod y
    have hKnn : 0 ≤ ‖x - y.1‖ ^ (-(2 * p)) := Real.rpow_nonneg (norm_nonneg _) _
    have h1 : ‖x - y.1‖ ^ (-(2 * p)) * ‖f t y‖ ≤
        ‖x - y.1‖ ^ (-(2 * p)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) :=
      mul_le_mul_of_nonneg_left hf hKnn
    have h2 : ‖x - y.1‖ ^ (-(2 * p)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) ≤
        ‖x - y.1‖ ^ (-(2 * p)) *
          (Cf * (4 * (1 + ‖y.1‖) ^ (-(4 : ℝ)) * (1 + ‖y.2‖ ^ 2) ^ (-(2 : ℝ)))) := by
      refine mul_le_mul_of_nonneg_left ?_ hKnn
      refine mul_le_mul_of_nonneg_left ?_ hCf0
      exact hbr
    calc ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖
        = ‖x - y.1‖ ^ (-(2 * p)) * ‖f t y‖ := by rw [hK]
      _ ≤ ‖x - y.1‖ ^ (-(2 * p)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) := h1
      _ ≤ ‖x - y.1‖ ^ (-(2 * p)) *
          (Cf * (4 * (1 + ‖y.1‖) ^ (-(4 : ℝ)) * (1 + ‖y.2‖ ^ 2) ^ (-(2 : ℝ)))) := h2
      _ = (Cf * 4) * (S y.1 * V y.2) := by
        dsimp [S, V]
        ring
  have hpt_norm : ∀ y : Phase,
      ‖‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖‖ ≤ (Cf * 4) * (S y.1 * V y.2) := by
    intro y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    exact hpt y
  have hint : Integrable
      (fun y : Phase => ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖)
      (volume : Measure Phase) :=
    hmaj_int.mono' hint_meas (Filter.Eventually.of_forall hpt_norm)
  calc (∫ y : Phase, ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖
        ∂(volume : Measure Phase))
      ≤ ∫ y : Phase, (Cf * 4) * (S y.1 * V y.2) ∂(volume : Measure Phase) :=
        integral_mono hint hmaj_int hpt
    _ = (Cf * 4) * ((∫ y1 : Pos, S y1 ∂(volume : Measure Pos)) *
          (∫ y2 : Pos, V y2 ∂(volume : Measure Pos))) := by
        rw [Measure.volume_eq_prod Pos Pos, integral_const_mul, integral_prod_mul]
    _ = (Cf * 4) * ((∫ y1 : Pos, S y1 ∂(volume : Measure Pos)) * Wv) := rfl
    _ ≤ (Cf * 4) * (Cq * Wv) := by
        gcongr
        exact hCq x
    _ = Cf * 4 * Cq * Wv := by ring


lemma integral_annulus_shift_rpow_norm_three {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c : Pos) :
    (∫ x in {x : Pos | a < ‖x - c‖ ∧ ‖x - c‖ < b},
        ‖x - c‖ ^ (-(3 : ℝ)) ∂(volume : Measure Pos)) =
      4 * Real.pi * Real.log (b / a) := by
  have hmp : MeasurePreserving (fun x : Pos => x + c)
      (volume : Measure Pos) (volume : Measure Pos) :=
    measurePreserving_add_right (volume : Measure Pos) c
  have hemb : MeasurableEmbedding (fun x : Pos => x + c) :=
    Homeomorph.measurableEmbedding (Homeomorph.addRight c)
  have hpre : (fun x : Pos => x + c) ⁻¹'
      {y : Pos | a < ‖y - c‖ ∧ ‖y - c‖ < b} =
      {x : Pos | a < ‖x‖ ∧ ‖x‖ < b} := by
    ext x
    simp
  have hchange := hmp.setIntegral_preimage_emb hemb
    (fun y : Pos => ‖y - c‖ ^ (-(3 : ℝ)))
    {y : Pos | a < ‖y - c‖ ∧ ‖y - c‖ < b}
  rw [hpre] at hchange
  rw [← hchange]
  simpa using integral_annulus_rpow_norm_three (a := a) (b := b) ha hab

lemma weighted_truncated_rpow_norm_three_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x : Pos) :
    (∫ y : Pos, (if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0) *
        (1 + ‖y‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos)) ≤
      4 * Real.pi * Real.log (1 / ε) +
        ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos) := by
  have hw_int : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) (volume : Measure Pos) := by
    have := integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    exact this
  set W : ℝ := ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos) with hWdef
  have hW0 : 0 ≤ W := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  let f : Pos → ℝ := fun y =>
    (if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0) * (1 + ‖y‖) ^ (-(4 : ℝ))
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  haveI hBfin : IsFiniteMeasure (volume.restrict B) := by
    constructor
    simp [B, Measure.restrict_apply_univ, measure_ball_lt_top]
  have hf_meas : Measurable f := by
    have h1 : Measurable (fun y : Pos => if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0) := by
      have hset : MeasurableSet {y : Pos | ε < ‖x - y‖} :=
        measurableSet_lt measurable_const ((measurable_const.sub measurable_id).norm)
      exact Measurable.ite hset ((measurable_const.sub measurable_id).norm.pow_const _)
        measurable_const
    have h2 : Measurable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
      (measurable_const.add measurable_norm).pow_const _
    exact h1.mul h2
  have hB_int : IntegrableOn f B volume := by
    -- bounded by ε^{-3} on the ball
    have hbound : ∀ y ∈ B, ‖f y‖ ≤ ε ^ (-(3 : ℝ)) := by
      intro y hy
      have hw_le : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
      have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have hk_nonneg : 0 ≤ if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0 := by
        split_ifs
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact le_rfl
      rw [Real.norm_of_nonneg (mul_nonneg hk_nonneg hw_nonneg)]
      by_cases h : ε < ‖x - y‖
      · rw [if_pos h]
        have hk_le : ‖x - y‖ ^ (-(3 : ℝ)) ≤ ε ^ (-(3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hε0 h.le (by norm_num)
        calc ‖x - y‖ ^ (-(3 : ℝ)) * (1 + ‖y‖) ^ (-(4 : ℝ))
            ≤ ε ^ (-(3 : ℝ)) * 1 :=
              mul_le_mul hk_le hw_le hw_nonneg (Real.rpow_nonneg hε0.le _)
          _ = ε ^ (-(3 : ℝ)) := mul_one _
      · rw [if_neg h, zero_mul]
        exact Real.rpow_nonneg hε0.le _
    have hconst : Integrable (fun _ : Pos => ε ^ (-(3 : ℝ))) (volume.restrict B) :=
      integrable_const _
    refine hconst.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas] with y hy
    exact hbound y hy
  have hBc_int : IntegrableOn f Bᶜ volume := by
    refine hw_int.integrableOn.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
    have hdist : 1 ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
      have : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
      rw [this] at hnot
      exact le_of_not_gt hnot
    have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hk_nonneg : 0 ≤ if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0 := by
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg _) _
      · exact le_rfl
    rw [Real.norm_of_nonneg (mul_nonneg hk_nonneg hw_nonneg)]
    by_cases h : ε < ‖x - y‖
    · rw [if_pos h]
      have hk_le : ‖x - y‖ ^ (-(3 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
      calc ‖x - y‖ ^ (-(3 : ℝ)) * (1 + ‖y‖) ^ (-(4 : ℝ))
          ≤ 1 * (1 + ‖y‖) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_right hk_le hw_nonneg
        _ = (1 + ‖y‖) ^ (-(4 : ℝ)) := one_mul _
    · rw [if_neg h, zero_mul]
      exact Real.rpow_nonneg (by positivity) _
  have hfull_int : Integrable f volume := by
    have h := hB_int.union hBc_int
    have hunion : B ∪ Bᶜ = (univ : Set Pos) := by ext y; simp
    rw [hunion] at h
    simpa only [IntegrableOn, Measure.restrict_univ] using h
  have hsplit : (∫ y : Pos, f y ∂volume) = (∫ y in B, f y ∂volume) +
      (∫ y in Bᶜ, f y ∂volume) := by
    rw [← integral_add_compl hBmeas hfull_int]
  rw [hsplit]
  have hB_le : (∫ y in B, f y ∂volume) ≤ 4 * Real.pi * Real.log (1 / ε) := by
    have hBm : MeasurableSet B := hBmeas
    have hraw : (∫ y in {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1},
        ‖x - y‖ ^ (-(3 : ℝ)) ∂(volume : Measure Pos)) =
        4 * Real.pi * Real.log (1 / ε) := by
      have h := integral_annulus_shift_rpow_norm_three hε0 hε1 x
      have hset : {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} =
          {y : Pos | ε < ‖y - x‖ ∧ ‖y - x‖ < 1} := by
        ext y; simp [norm_sub_rev]
      have hfun : (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ))) =
          fun y : Pos => ‖y - x‖ ^ (-(3 : ℝ)) := by
        funext y; rw [norm_sub_rev]
      rw [hset, hfun]
      simpa [div_one] using h
    -- f ≤ indicator of the annulus * |x-y|^{-3}
    have hpt : ∀ y ∈ B, f y ≤
        ({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
          (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ))) y := by
      intro y hy
      have hy1 : ‖x - y‖ < 1 := by
        simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      by_cases h : ε < ‖x - y‖
      · have hmem : y ∈ {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} := ⟨h, hy1⟩
        rw [Set.indicator_of_mem hmem]
        dsimp [f]
        rw [if_pos h]
        have hw_le : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
        exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) hw_le
      · have hnot : y ∉ {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} := fun hm => h hm.1
        rw [Set.indicator_of_notMem hnot]
        dsimp [f]
        rw [if_neg h]
        simp
    -- integrability of indicator annulus integrand on B
    have hAnnInt : IntegrableOn
        (({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
          (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ)))) B volume := by
      have hAnn_meas : MeasurableSet {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} := by
        have h1 : MeasurableSet {y : Pos | ε < ‖x - y‖} :=
          measurableSet_lt measurable_const ((measurable_const.sub measurable_id).norm)
        have h2 : MeasurableSet {y : Pos | ‖x - y‖ < 1} :=
          measurableSet_lt ((measurable_const.sub measurable_id).norm) measurable_const
        exact h1.inter h2
      have hbound : ∀ y ∈ B,
          ‖({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
            (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ))) y‖ ≤ ε ^ (-(3 : ℝ)) := by
        intro y hy
        by_cases hm : y ∈ {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}
        · rw [Set.indicator_of_mem hm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow_of_nonpos hε0 hm.1.le (by norm_num)
        · rw [Set.indicator_of_notMem hm, norm_zero]
          exact Real.rpow_nonneg hε0.le _
      have hconst : Integrable (fun _ : Pos => ε ^ (-(3 : ℝ))) (volume.restrict B) :=
        integrable_const _
      have hIndMeas : AEStronglyMeasurable
          (({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
            (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ)))) (volume.restrict B) :=
        (((measurable_const.sub measurable_id).norm.pow_const (-(3 : ℝ))).indicator
          hAnn_meas).aestronglyMeasurable
      refine hconst.mono' hIndMeas ?_
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      exact hbound y hy
    have hmono : (∫ y in B, f y ∂volume) ≤
        ∫ y in B, ({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
          (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ))) y ∂volume :=
      setIntegral_mono_on hB_int hAnnInt hBmeas hpt
    have hsupp : (∫ y in B, ({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
        (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ))) y ∂volume) =
        ∫ y in {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1},
          ‖x - y‖ ^ (-(3 : ℝ)) ∂volume := by
      -- indicator support is inside B (‖x-y‖<1)
      have hsub : {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} ⊆ B := by
        intro y hy
        simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.2
      have hAnn_meas : MeasurableSet {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} := by
        have h1 : MeasurableSet {y : Pos | ε < ‖x - y‖} :=
          measurableSet_lt measurable_const ((measurable_const.sub measurable_id).norm)
        have h2 : MeasurableSet {y : Pos | ‖x - y‖ < 1} :=
          measurableSet_lt ((measurable_const.sub measurable_id).norm) measurable_const
        exact h1.inter h2
      rw [MeasureTheory.setIntegral_indicator hAnn_meas]
      have hinter : B ∩ {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} =
          {y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1} := by
        ext y; constructor
        · intro h; exact h.2
        · intro h; exact ⟨hsub h, h⟩
      rw [hinter]
    calc (∫ y in B, f y ∂volume)
        ≤ ∫ y in B, ({y : Pos | ε < ‖x - y‖ ∧ ‖x - y‖ < 1}).indicator
            (fun y : Pos => ‖x - y‖ ^ (-(3 : ℝ))) y ∂volume := hmono
      _ = 4 * Real.pi * Real.log (1 / ε) := by rw [hsupp, hraw]
  have hBc_le : (∫ y in Bᶜ, f y ∂volume) ≤ W := by
    have hmono : (∫ y in Bᶜ, f y ∂volume) ≤
        ∫ y in Bᶜ, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂volume := by
      refine setIntegral_mono_on hBc_int hw_int.integrableOn hBmeas.compl fun y hy => ?_
      have hdist : 1 ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
        have : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [this] at hnot
        exact le_of_not_gt hnot
      have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      by_cases h : ε < ‖x - y‖
      · dsimp [f]
        rw [if_pos h]
        have hk_le : ‖x - y‖ ^ (-(3 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
        calc ‖x - y‖ ^ (-(3 : ℝ)) * (1 + ‖y‖) ^ (-(4 : ℝ))
            ≤ 1 * (1 + ‖y‖) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_right hk_le hw_nonneg
          _ = (1 + ‖y‖) ^ (-(4 : ℝ)) := one_mul _
      · dsimp [f]
        rw [if_neg h, zero_mul]
        exact hw_nonneg
    have htail : (∫ y in Bᶜ, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂volume) ≤ W := by
      exact setIntegral_le_integral hw_int
        (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (by positivity) _)
    exact hmono.trans htail
  linarith


lemma log_inv_rpow_neg_three (N : ℕ) (hN : 2 ≤ N) :
    Real.log (1 / (N : ℝ) ^ (-(3 : ℝ))) = 3 * Real.log (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (N : ℝ) ^ (-(3 : ℝ)) = ((N : ℝ) ^ 3)⁻¹ := by
    rw [Real.rpow_neg hN0.le]
    exact congrArg Inv.inv (Real.rpow_natCast (N : ℝ) 3)
  have hN3 : ((N : ℝ) ^ 3) ≠ 0 := pow_ne_zero 3 hN0.ne'
  have hval : (1 : ℝ) / (N : ℝ) ^ (-(3 : ℝ)) = (N : ℝ) ^ 3 := by
    rw [hpow]
    field_simp [hN3]
  rw [hval, Real.log_pow]
  norm_num

/-- Profile-level truncated critical (`p = 3/2`) Coulomb weighted row bound:
on the event `|x - z_x| > N^{-3}`, the `L^{3/2}` row norm against the
Gaussian density is at most `C log N`, uniformly in time and spatial point. -/
lemma profile_phase_truncated_kernel_p32_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      (∫ y : Phase,
        (if (N : ℝ) ^ (-(3 : ℝ)) < ‖x - position y‖ then
          ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) * ‖f t y‖
        ∂(volume : Measure Phase)) ≤
      C * Real.log (N : ℝ) := by
  obtain ⟨Cf, hCf0, hCf⟩ := RieszChaos.ProofsB.pl_decay_value h
  have hw_int : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := by
    have := integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    exact this
  let W : ℝ := ∫ y : Pos, (1 + ‖y‖) ^ (-(4 : ℝ)) ∂(volume : Measure Pos)
  have hW0 : 0 ≤ W := integral_nonneg fun y => Real.rpow_nonneg (by positivity) _
  have hv_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  let Wv : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)) ∂(volume : Measure Pos)
  have hWv0 : 0 ≤ Wv := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let C : ℝ := 4 * Cf * Wv * (12 * Real.pi + W / Real.log (2 : ℝ))
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, fun N hN t ht x => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hε0 : 0 < (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hε1 : (N : ℝ) ^ (-(3 : ℝ)) < 1 := by
    have := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by norm_num : -(3 : ℝ) < 0)
    simpa using this
  let ε : ℝ := (N : ℝ) ^ (-(3 : ℝ))
  let S : Pos → ℝ := fun y1 =>
    (if ε < ‖x - y1‖ then ‖x - y1‖ ^ (-(3 : ℝ)) else 0) * (1 + ‖y1‖) ^ (-(4 : ℝ))
  let V : Pos → ℝ := fun y2 => (1 + ‖y2‖ ^ 2) ^ (-(2 : ℝ))
  -- integrability of S
  have hS_int : Integrable S (volume : Measure Pos) := by
    let B : Set Pos := Metric.ball x 1
    have hBmeas : MeasurableSet B := measurableSet_ball
    haveI hBfin : IsFiniteMeasure (volume.restrict B) := by
      constructor
      simp [B, measure_ball_lt_top]
    have hSmeas : Measurable S := by
      have h1 : Measurable (fun y : Pos => if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0) := by
        have hset : MeasurableSet {y : Pos | ε < ‖x - y‖} :=
          measurableSet_lt measurable_const ((measurable_const.sub measurable_id).norm)
        exact Measurable.ite hset ((measurable_const.sub measurable_id).norm.pow_const _)
          measurable_const
      have h2 : Measurable (fun y : Pos => (1 + ‖y‖) ^ (-(4 : ℝ))) :=
        (measurable_const.add measurable_norm).pow_const _
      exact h1.mul h2
    have hB_int : IntegrableOn S B volume := by
      have hbound : ∀ y ∈ B, ‖S y‖ ≤ ε ^ (-(3 : ℝ)) := by
        intro y hy
        have hw_le : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
        have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
        have hk_nonneg : 0 ≤ if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0 := by
          split_ifs
          · exact Real.rpow_nonneg (norm_nonneg _) _
          · exact le_rfl
        rw [Real.norm_of_nonneg (mul_nonneg hk_nonneg hw_nonneg)]
        by_cases hh : ε < ‖x - y‖
        · rw [if_pos hh]
          have hk_le : ‖x - y‖ ^ (-(3 : ℝ)) ≤ ε ^ (-(3 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hε0 hh.le (by norm_num)
          calc ‖x - y‖ ^ (-(3 : ℝ)) * (1 + ‖y‖) ^ (-(4 : ℝ))
              ≤ ε ^ (-(3 : ℝ)) * 1 :=
                mul_le_mul hk_le hw_le hw_nonneg (Real.rpow_nonneg hε0.le _)
            _ = ε ^ (-(3 : ℝ)) := mul_one _
        · rw [if_neg hh, zero_mul]
          exact Real.rpow_nonneg hε0.le _
      have hconst : Integrable (fun _ : Pos => ε ^ (-(3 : ℝ))) (volume.restrict B) :=
        integrable_const _
      refine hconst.mono' hSmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hBmeas] with y hy
      exact hbound y hy
    have hBc_int : IntegrableOn S Bᶜ volume := by
      refine hw_int.integrableOn.mono' hSmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
      have hdist : 1 ≤ ‖x - y‖ := by
        have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
        have : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
        rw [this] at hnot
        exact le_of_not_gt hnot
      have hw_nonneg : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have hk_nonneg : 0 ≤ if ε < ‖x - y‖ then ‖x - y‖ ^ (-(3 : ℝ)) else 0 := by
        split_ifs
        · exact Real.rpow_nonneg (norm_nonneg _) _
        · exact le_rfl
      rw [Real.norm_of_nonneg (mul_nonneg hk_nonneg hw_nonneg)]
      by_cases hh : ε < ‖x - y‖
      · rw [if_pos hh]
        have hk_le : ‖x - y‖ ^ (-(3 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
        calc ‖x - y‖ ^ (-(3 : ℝ)) * (1 + ‖y‖) ^ (-(4 : ℝ))
            ≤ 1 * (1 + ‖y‖) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_right hk_le hw_nonneg
          _ = (1 + ‖y‖) ^ (-(4 : ℝ)) := one_mul _
      · rw [if_neg hh, zero_mul]
        exact hw_nonneg
    have h := hB_int.union hBc_int
    have hunion : B ∪ Bᶜ = (univ : Set Pos) := by ext y; simp
    rw [hunion] at h
    simpa only [IntegrableOn, Measure.restrict_univ] using h
  have hV_int : Integrable V (volume : Measure Pos) := hv_int
  -- majorant integrability
  have hmaj_int : Integrable (fun y : Phase => (Cf * 4) * (S y.1 * V y.2))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact (hS_int.mul_prod hV_int).const_mul (Cf * 4)
  have hmeas_f : Measurable (fun y : Phase => ‖f t y‖) :=
    (h.contDiff_two t ht).continuous.norm.measurable
  have hmeas_K : Measurable (fun y : Phase =>
      ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ)) := by
    have hKmeas : Measurable (fun y : Phase => rieszKernel 2 (x - position y)) :=
      (measurable_rieszKernel_geometry 2).comp
        (measurable_const.sub (measurable_fst : Measurable fun y : Phase => y.1))
    exact hKmeas.norm.pow_const (3 / 2 : ℝ)
  have hmeas_ind : Measurable (fun y : Phase =>
      if ε < ‖x - position y‖ then
        ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) := by
    have hset : MeasurableSet {y : Phase | ε < ‖x - position y‖} :=
      measurableSet_lt measurable_const
        ((measurable_const.sub (measurable_fst : Measurable fun y : Phase => y.1)).norm)
    exact Measurable.ite hset hmeas_K measurable_const
  have hint_meas : AEStronglyMeasurable
      (fun y : Phase =>
        (if ε < ‖x - position y‖ then
          ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) * ‖f t y‖)
      (volume : Measure Phase) := (hmeas_ind.mul hmeas_f).aestronglyMeasurable
  have hpt : ∀ y : Phase,
      (if ε < ‖x - position y‖ then
          ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) * ‖f t y‖ ≤
        (Cf * 4) * (S y.1 * V y.2) := by
    intro y
    by_cases hcut : ε < ‖x - position y‖
    · have hK : ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) =
          ‖x - y.1‖ ^ (-(3 : ℝ)) := by
        have h := norm_rieszKernel_two_rpow (by norm_num : (0 : ℝ) < 3 / 2) (x - y.1)
        have hexp : -(2 * (3 / 2 : ℝ)) = -(3 : ℝ) := by norm_num
        rw [hexp] at h
        simpa [position] using h
      have hf : ‖f t y‖ ≤ Cf * japaneseBracket y ^ (-(8 : ℝ)) := hCf t ht y
      have hbr := phase_bracket_neg8_le_prod y
      have hKnn : 0 ≤ ‖x - y.1‖ ^ (-(3 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
      rw [if_pos hcut, hK]
      have h1 : ‖x - y.1‖ ^ (-(3 : ℝ)) * ‖f t y‖ ≤
          ‖x - y.1‖ ^ (-(3 : ℝ)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hf hKnn
      have h2 : ‖x - y.1‖ ^ (-(3 : ℝ)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) ≤
          ‖x - y.1‖ ^ (-(3 : ℝ)) *
            (Cf * (4 * (1 + ‖y.1‖) ^ (-(4 : ℝ)) * (1 + ‖y.2‖ ^ 2) ^ (-(2 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hKnn
        refine mul_le_mul_of_nonneg_left ?_ hCf0
        exact hbr
      calc ‖x - y.1‖ ^ (-(3 : ℝ)) * ‖f t y‖
          ≤ ‖x - y.1‖ ^ (-(3 : ℝ)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) := h1
        _ ≤ ‖x - y.1‖ ^ (-(3 : ℝ)) *
            (Cf * (4 * (1 + ‖y.1‖) ^ (-(4 : ℝ)) * (1 + ‖y.2‖ ^ 2) ^ (-(2 : ℝ)))) := h2
        _ = (Cf * 4) * (S y.1 * V y.2) := by
          dsimp [S, V]
          have hcut1 : ε < ‖x - y.1‖ := by simpa [position] using hcut
          rw [if_pos hcut1]
          ring
    · rw [if_neg hcut, zero_mul]
      have hSnn : 0 ≤ S y.1 := by
        dsimp [S]
        split_ifs
        · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (by positivity) _)
        · exact mul_nonneg le_rfl (Real.rpow_nonneg (by positivity) _)
      have hVnn : 0 ≤ V y.2 := Real.rpow_nonneg (by positivity) _
      exact mul_nonneg (mul_nonneg hCf0 (by norm_num)) (mul_nonneg hSnn hVnn)
  have hpt_norm : ∀ y : Phase,
      ‖(if ε < ‖x - position y‖ then
          ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) * ‖f t y‖‖ ≤
        (Cf * 4) * (S y.1 * V y.2) := by
    intro y
    rw [Real.norm_of_nonneg]
    · exact hpt y
    · split_ifs
      · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
      · exact mul_nonneg le_rfl (norm_nonneg _)
  have hint : Integrable
      (fun y : Phase =>
        (if ε < ‖x - position y‖ then
          ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) * ‖f t y‖)
      (volume : Measure Phase) :=
    hmaj_int.mono' hint_meas (Filter.Eventually.of_forall hpt_norm)
  have hS_bound : (∫ y : Pos, S y ∂(volume : Measure Pos)) ≤
      4 * Real.pi * Real.log (1 / ε) + W :=
    weighted_truncated_rpow_norm_three_le hε0 hε1 x
  have hlogN_ge : Real.log (2 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hW_absorb : W ≤ (W / Real.log (2 : ℝ)) * Real.log (N : ℝ) := by
    have hWdiv : 0 ≤ W / Real.log (2 : ℝ) := div_nonneg hW0 hlog2.le
    calc W = (W / Real.log (2 : ℝ)) * Real.log (2 : ℝ) := by
          field_simp [hlog2.ne']
      _ ≤ (W / Real.log (2 : ℝ)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlogN_ge hWdiv
  have hlog_eq : Real.log (1 / ε) = 3 * Real.log (N : ℝ) := by
    dsimp [ε]
    exact log_inv_rpow_neg_three N hN
  have hfinal_spatial : (∫ y : Pos, S y ∂(volume : Measure Pos)) ≤
      (12 * Real.pi + W / Real.log (2 : ℝ)) * Real.log (N : ℝ) := by
    calc (∫ y : Pos, S y ∂(volume : Measure Pos))
        ≤ 4 * Real.pi * Real.log (1 / ε) + W := hS_bound
      _ = 12 * Real.pi * Real.log (N : ℝ) + W := by rw [hlog_eq]; ring
      _ ≤ 12 * Real.pi * Real.log (N : ℝ) +
            (W / Real.log (2 : ℝ)) * Real.log (N : ℝ) := by linarith
      _ = (12 * Real.pi + W / Real.log (2 : ℝ)) * Real.log (N : ℝ) := by ring
  calc (∫ y : Phase,
        (if ε < ‖x - position y‖ then
          ‖rieszKernel 2 (x - position y)‖ ^ (3 / 2 : ℝ) else 0) * ‖f t y‖
        ∂(volume : Measure Phase))
      ≤ ∫ y : Phase, (Cf * 4) * (S y.1 * V y.2) ∂(volume : Measure Phase) :=
        integral_mono hint hmaj_int hpt
    _ = (Cf * 4) * ((∫ y1 : Pos, S y1 ∂(volume : Measure Pos)) *
          (∫ y2 : Pos, V y2 ∂(volume : Measure Pos))) := by
        rw [Measure.volume_eq_prod Pos Pos, integral_const_mul, integral_prod_mul]
    _ = (Cf * 4) * ((∫ y1 : Pos, S y1 ∂(volume : Measure Pos)) * Wv) := rfl
    _ ≤ (Cf * 4) * (((12 * Real.pi + W / Real.log (2 : ℝ)) * Real.log (N : ℝ)) * Wv) := by
        have hWv0' : 0 ≤ Wv := hWv0
        have hmain : 0 ≤ 12 * Real.pi + W / Real.log (2 : ℝ) := by positivity
        gcongr
    _ = C * Real.log (N : ℝ) := by
        dsimp [C]
        ring


lemma profile_phase_kernel_pow_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {p : ℝ} (hp0 : 0 < p) (hp : p < 3 / 2)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Phase => ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖)
      (volume : Measure Phase) := by
  obtain ⟨Cf, hCf0, hCf⟩ := RieszChaos.ProofsB.pl_decay_value h
  have hq0 : 0 < 2 * p := by positivity
  have hq : 2 * p < 3 := by linarith
  have hv_int : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(2 : ℝ)))
      (volume : Measure Pos) :=
    RieszChaos.ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  let S : Pos → ℝ := fun y1 => ‖x - y1‖ ^ (-(2 * p)) * (1 + ‖y1‖) ^ (-(4 : ℝ))
  let V : Pos → ℝ := fun y2 => (1 + ‖y2‖ ^ 2) ^ (-(2 : ℝ))
  have hS_int : Integrable S (volume : Measure Pos) :=
    integrable_rpow_norm_sub_mul_weight hq0 hq x
  have hmaj_int : Integrable (fun y : Phase => (Cf * 4) * (S y.1 * V y.2))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod Pos Pos]
    exact (hS_int.mul_prod hv_int).const_mul (Cf * 4)
  have hmeas_f : Measurable (fun y : Phase => ‖f t y‖) :=
    (h.contDiff_two t ht).continuous.norm.measurable
  have hmeas_K : Measurable (fun y : Phase => ‖rieszKernel 2 (x - position y)‖ ^ p) := by
    have hKmeas : Measurable (fun y : Phase => rieszKernel 2 (x - position y)) :=
      (measurable_rieszKernel_geometry 2).comp
        (measurable_const.sub (measurable_fst : Measurable fun y : Phase => y.1))
    exact hKmeas.norm.pow_const p
  have hint_meas : AEStronglyMeasurable
      (fun y : Phase => ‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖)
      (volume : Measure Phase) := (hmeas_K.mul hmeas_f).aestronglyMeasurable
  have hpt_norm : ∀ y : Phase,
      ‖‖rieszKernel 2 (x - position y)‖ ^ p * ‖f t y‖‖ ≤
        (Cf * 4) * (S y.1 * V y.2) := by
    intro y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    have hK : ‖rieszKernel 2 (x - position y)‖ ^ p = ‖x - y.1‖ ^ (-(2 * p)) := by
      simpa [position] using norm_rieszKernel_two_rpow hp0 (x - y.1)
    have hf : ‖f t y‖ ≤ Cf * japaneseBracket y ^ (-(8 : ℝ)) := hCf t ht y
    have hbr := phase_bracket_neg8_le_prod y
    have hKnn : 0 ≤ ‖x - y.1‖ ^ (-(2 * p)) := Real.rpow_nonneg (norm_nonneg _) _
    rw [hK]
    calc ‖x - y.1‖ ^ (-(2 * p)) * ‖f t y‖
        ≤ ‖x - y.1‖ ^ (-(2 * p)) * (Cf * japaneseBracket y ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_left hf hKnn
      _ ≤ ‖x - y.1‖ ^ (-(2 * p)) *
          (Cf * (4 * (1 + ‖y.1‖) ^ (-(4 : ℝ)) * (1 + ‖y.2‖ ^ 2) ^ (-(2 : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hKnn
          refine mul_le_mul_of_nonneg_left ?_ hCf0
          exact hbr
      _ = (Cf * 4) * (S y.1 * V y.2) := by
          dsimp [S, V]
          ring
  exact hmaj_int.mono' hint_meas (Filter.Eventually.of_forall hpt_norm)

/-- Gaussian pair-kernel `L^p` bound: for `0 < p < 3/2`, the double integral
of `|K(x-x')|^p` against the Gaussian product density `f_t ⊗ f_t` is uniformly
bounded in time. -/
lemma profile_pair_kernel_pow_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {p : ℝ} (hp0 : 0 < p) (hp : p < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      (∫ z : Phase, ∫ z' : Phase,
        ‖rieszKernel 2 (position z - position z')‖ ^ p * ‖f t z‖ * ‖f t z'‖
        ∂(volume : Measure Phase) ∂(volume : Measure Phase)) ≤ C := by
  obtain ⟨Cr, hCr0, hCr⟩ := profile_phase_kernel_pow_bound h hp0 hp
  refine ⟨Cr, hCr0, fun t ht => ?_⟩
  let F : Phase × Phase → ℝ := fun q =>
    ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p * ‖f t q.1‖ * ‖f t q.2‖
  have hF_meas : AEStronglyMeasurable F
      ((volume : Measure Phase).prod (volume : Measure Phase)) := by
    have hKmeas : Measurable (fun q : Phase × Phase =>
        ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ p) := by
      have hK : Measurable (fun q : Phase × Phase =>
          rieszKernel 2 (position q.1 - position q.2)) := by
        have h1 : Measurable (fun q : Phase × Phase => position q.1) :=
          (measurable_fst.comp measurable_fst : Measurable fun q : Phase × Phase => q.1.1)
        have h2 : Measurable (fun q : Phase × Phase => position q.2) :=
          (measurable_fst.comp measurable_snd : Measurable fun q : Phase × Phase => q.2.1)
        exact (measurable_rieszKernel_geometry 2).comp (h1.sub h2)
      exact hK.norm.pow_const p
    have hf_meas : Measurable (fun y : Phase => ‖f t y‖) :=
      (h.contDiff_two t ht).continuous.norm.measurable
    have h1 : Measurable (fun q : Phase × Phase => ‖f t q.1‖) :=
      hf_meas.comp measurable_fst
    have h2 : Measurable (fun q : Phase × Phase => ‖f t q.2‖) :=
      hf_meas.comp measurable_snd
    exact (hKmeas.mul h1).mul h2 |>.aestronglyMeasurable
  have hinner_int : ∀ z : Phase, Integrable (fun z' : Phase => F (z, z'))
      (volume : Measure Phase) := by
    intro z
    have hrow := profile_phase_kernel_pow_integrable h hp0 hp ht (position z)
    have hEq : (fun z' : Phase => F (z, z')) =
        fun z' : Phase => ‖f t z‖ *
          (‖rieszKernel 2 (position z - position z')‖ ^ p * ‖f t z'‖) := by
      funext z'
      dsimp [F]
      ring
    rw [hEq]
    exact hrow.const_mul (‖f t z‖)
  have hinner_bound : ∀ z : Phase,
      (∫ z' : Phase, ‖F (z, z')‖ ∂(volume : Measure Phase)) ≤ Cr * ‖f t z‖ := by
    intro z
    have hrow := hCr t ht (position z)
    have hEq : (fun z' : Phase => ‖F (z, z')‖) =
        fun z' : Phase => ‖f t z‖ *
          (‖rieszKernel 2 (position z - position z')‖ ^ p * ‖f t z'‖) := by
      funext z'
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
      dsimp [F]
      ring
    rw [hEq, integral_const_mul]
    rw [mul_comm Cr (‖f t z‖)]
    exact mul_le_mul_of_nonneg_left hrow (norm_nonneg _)
  have houter_ae : AEStronglyMeasurable
      (fun z : Phase => ∫ z' : Phase, ‖F (z, z')‖ ∂(volume : Measure Phase))
      (volume : Measure Phase) :=
    hF_meas.norm.integral_prod_right'
  have houter_int : Integrable
      (fun z : Phase => ∫ z' : Phase, ‖F (z, z')‖ ∂(volume : Measure Phase))
      (volume : Measure Phase) := by
    have hf_int : Integrable (fun z : Phase => ‖f t z‖) (volume : Measure Phase) :=
      (h.classical.integrable t ht).norm
    have hbdd : Integrable (fun z : Phase => Cr * ‖f t z‖) (volume : Measure Phase) :=
      hf_int.const_mul Cr
    refine hbdd.mono' houter_ae ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun z' => norm_nonneg _)]
    exact hinner_bound z
  have hF_int : Integrable F ((volume : Measure Phase).prod (volume : Measure Phase)) :=
    (integrable_prod_iff hF_meas).2 ⟨Filter.Eventually.of_forall hinner_int, houter_int⟩
  have hinner_int' : Integrable
      (fun z : Phase => ∫ z' : Phase, F (z, z') ∂(volume : Measure Phase))
      (volume : Measure Phase) := hF_int.integral_prod_left
  have hf_int : Integrable (fun z : Phase => ‖f t z‖) (volume : Measure Phase) :=
    (h.classical.integrable t ht).norm
  have hmono : (∫ z : Phase, ∫ z' : Phase, F (z, z')
        ∂(volume : Measure Phase) ∂(volume : Measure Phase)) ≤
      ∫ z : Phase, Cr * ‖f t z‖ ∂(volume : Measure Phase) := by
    refine integral_mono hinner_int' (hf_int.const_mul Cr) fun z => ?_
    have hinner_eq : (∫ z' : Phase, F (z, z') ∂(volume : Measure Phase)) =
        ∫ z' : Phase, ‖F (z, z')‖ ∂(volume : Measure Phase) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      have hnn : 0 ≤ F (z, z') := by
        dsimp [F]
        positivity
      exact (Real.norm_of_nonneg hnn).symm
    rw [hinner_eq]
    exact hinner_bound z
  have hmass : (∫ z : Phase, ‖f t z‖ ∂(volume : Measure Phase)) = 1 := by
    have hnorm : (fun z : Phase => ‖f t z‖) = fun z => f t z := by
      funext z
      exact Real.norm_of_nonneg (h.positive t ht z).le
    rw [hnorm]
    exact RieszChaos.ProofsB.pathLoss_integral_one_proof h ht
  calc (∫ z : Phase, ∫ z' : Phase, F (z, z')
        ∂(volume : Measure Phase) ∂(volume : Measure Phase))
      ≤ ∫ z : Phase, Cr * ‖f t z‖ ∂(volume : Measure Phase) := hmono
    _ = Cr * (∫ z : Phase, ‖f t z‖ ∂(volume : Measure Phase)) := by
        rw [integral_const_mul]
    _ = Cr := by rw [hmass, mul_one]



private lemma norm_rpow_fderiv_off_geom (x : Pos) (p : ℝ) (hx : x ≠ 0) :
    HasFDerivAt (fun x : Pos => ‖x‖ ^ p) ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x) x := by
  apply HasStrictFDerivAt.hasFDerivAt
  convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p / 2) (by simp [hx]) using 0
  simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- The Riesz kernel is minus the gradient of the Riesz potential
`V_α(x) = |x|^{1-α}/(α-1)`: `∇V_α(x) = -K_α(x)` (so `K_α` is curl-free). -/
lemma hasFDerivAt_rieszPotential {α : ℝ} (hα : 1 < α) {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖ ^ (1 - α) / (α - 1))
      (-(innerSL ℝ (rieszKernel α x))) x := by
  have h := (norm_rpow_fderiv_off_geom x (1 - α) hx).const_mul ((α - 1)⁻¹)
  have hfun : (fun y : Pos => (α - 1)⁻¹ * ‖y‖ ^ (1 - α)) =
      fun y : Pos => ‖y‖ ^ (1 - α) / (α - 1) := by
    funext y
    rw [div_eq_mul_inv, mul_comm]
  rw [hfun] at h
  convert h using 1
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hα1 : α - 1 ≠ 0 := by linarith
  have hxpow : (1 - α) - 2 = -(1 + α) := by ring
  have hscalar : (α - 1)⁻¹ * ((1 - α) * ‖x‖ ^ ((1 - α) - 2)) = -‖x‖ ^ (-(1 + α)) := by
    rw [hxpow]
    field_simp [hα1]
    ring
  have hinner : innerSL ℝ (rieszKernel α x) = ‖x‖ ^ (-(1 + α)) • innerSL ℝ x := by
    rw [rieszKernel_of_ne_zero α hx]
    exact (innerSL ℝ).map_smul _ _
  rw [hinner]
  rw [smul_smul, ← neg_smul]
  congr 1
  exact hscalar.symm

/-- Singularity order of the first derivative at the Coulomb exponent:
`∫_{a<|x|<b} ‖DK_2(x)‖ = 8π log(b/a)`. -/
lemma integral_annulus_norm_fderiv_rieszKernel_two {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        ‖fderiv ℝ (rieszKernel 2) x‖ ∂(volume : Measure Pos)) =
      8 * Real.pi * Real.log (b / a) := by
  have hcongr : (∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        ‖fderiv ℝ (rieszKernel 2) x‖ ∂(volume : Measure Pos)) =
      ∫ x in {x : Pos | a < ‖x‖ ∧ ‖x‖ < b},
        2 * ‖x‖ ^ (-(3 : ℝ)) ∂(volume : Measure Pos) := by
    refine setIntegral_congr_fun ?_ fun x hx => ?_
    · have h1 : MeasurableSet {x : Pos | a < ‖x‖} :=
        measurableSet_lt measurable_const measurable_norm
      have h2 : MeasurableSet {x : Pos | ‖x‖ < b} :=
        measurableSet_lt measurable_norm measurable_const
      exact h1.inter h2
    · have hx0 : x ≠ 0 := by
        intro hzero
        have hn : ‖x‖ = 0 := by simp [hzero]
        linarith [hx.1]
      have hnorm := norm_fderiv_rieszKernel_eq_of_one_le (α := 2) (by norm_num) hx0
      rw [hnorm]
      norm_num
  rw [hcongr, integral_const_mul]
  rw [integral_annulus_rpow_norm_three ha hab]
  ring


lemma add_rpow_le_two_pow {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < p) :
    (u + v) ^ p ≤ 2 ^ p * (u ^ p + v ^ p) := by
  have hsum : u + v ≤ 2 * max u v := by
    have h1 : u ≤ max u v := le_max_left _ _
    have h2 : v ≤ max u v := le_max_right _ _
    linarith
  have h2nonneg : 0 ≤ 2 * max u v := by positivity
  have hstep : (u + v) ^ p ≤ (2 * max u v) ^ p :=
    Real.rpow_le_rpow (by positivity) hsum hp.le
  have hmul : (2 * max u v) ^ p = 2 ^ p * (max u v) ^ p :=
    Real.mul_rpow (by norm_num) (le_max_of_le_left hu)
  have hmax : (max u v) ^ p ≤ u ^ p + v ^ p := by
    rcases le_total u v with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hu p)
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hv p)
  calc (u + v) ^ p ≤ (2 * max u v) ^ p := hstep
    _ = 2 ^ p * (max u v) ^ p := hmul
    _ ≤ 2 ^ p * (u ^ p + v ^ p) :=
      mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) p)


end

end RieszChaos.Geometry
