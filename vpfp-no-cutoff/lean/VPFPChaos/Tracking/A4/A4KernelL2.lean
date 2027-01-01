module

public import VPFPChaos.Tracking.A4.PreimageConst
public import VPFPChaos.Tracking.A4.Measurability
public import VPFPChaos.Tracking.A4.KernelGlobal
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A4 support: the `L²` norm of the mollified Coulomb kernel

This module proves the explicit bound `‖J_a‖₂² ≤ C a⁻¹` used by the weighted
backward-energy estimate.  The pointwise bounds `‖K * φ_a‖ ≤ C a⁻²` and
`‖K * φ_a x‖ ≤ 4 |x|⁻²` for `a ≤ |x|` combine into the global domination
`‖K * φ_a x‖ ≤ C (a + |x|)⁻²`, whose square is integrated in polar coordinates.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Elementary scaling for the inverse-square rpow. -/
lemma trkA4_rpow_neg_two_le_add (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) :
    (if r ≤ a then a ^ (-(2 : ℝ)) else r ^ (-(2 : ℝ))) ≤
      4 * (a + r) ^ (-(2 : ℝ)) := by
  have hpos : 0 < a + r := by linarith
  by_cases h : r ≤ a
  · rw [if_pos h]
    have hle : a + r ≤ 2 * a := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : (-(2 : ℝ)) ≤ 0)
    have h2 : (2 * a) ^ (-(2 : ℝ)) = (1 / 4) * a ^ (-(2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
      have h4 : (2 : ℝ) ^ (-(2 : ℝ)) = (1 / 4 : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h4]
    rw [h2] at hpow
    linarith
  · rw [if_neg h]
    have hrpos : 0 < r := lt_of_lt_of_le ha (le_of_not_ge h)
    have hle : a + r ≤ 2 * r := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : (-(2 : ℝ)) ≤ 0)
    have h2 : (2 * r) ^ (-(2 : ℝ)) = (1 / 4) * r ^ (-(2 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrpos.le]
      have h4 : (2 : ℝ) ^ (-(2 : ℝ)) = (1 / 4 : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h4]
    rw [h2] at hpow
    linarith

/-- Global `(a+|x|)⁻²` bound for the mollified Coulomb field. -/
lemma trkA4_convK_global_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x : Pos,
      ‖trkA4_convK φ a x‖ ≤ C * (a + ‖x‖) ^ (-(2 : ℝ)) := by
  obtain ⟨C1, hC10, hC1⟩ := trkA4_convK_bound hφ
  refine ⟨max (4 * C1) 16, ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ 4 * C1 := by positivity
    exact h1.trans (le_max_left _ _)
  intro a ha x
  have hpow_nn : 0 ≤ (a + ‖x‖) ^ (-(2 : ℝ)) :=
    Real.rpow_nonneg (by linarith [norm_nonneg x]) _
  by_cases hxa : ‖x‖ ≤ a
  · have h1 := hC1 a ha x
    have hscale := trkA4_rpow_neg_two_le_add a ‖x‖ ha (norm_nonneg x)
    rw [if_pos hxa] at hscale
    have hC1nn : 0 ≤ C1 := hC10
    have hcoef : C1 * a ^ (-(2 : ℝ)) ≤ C1 * (4 * (a + ‖x‖) ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hscale hC1nn
    have hfinal : C1 * (4 * (a + ‖x‖) ^ (-(2 : ℝ))) ≤
        max (4 * C1) 16 * (a + ‖x‖) ^ (-(2 : ℝ)) := by
      have hle : 4 * C1 ≤ max (4 * C1) 16 := le_max_left _ _
      calc C1 * (4 * (a + ‖x‖) ^ (-(2 : ℝ)))
          = (4 * C1) * (a + ‖x‖) ^ (-(2 : ℝ)) := by ring
        _ ≤ max (4 * C1) 16 * (a + ‖x‖) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hle hpow_nn
    exact h1.trans (hcoef.trans hfinal)
  · have hlt : a < ‖x‖ := lt_of_not_ge hxa
    have hax : a ≤ ‖x‖ := hlt.le
    have h1 := trkA4_convK_decay hφ ha hax
    have hscale := trkA4_rpow_neg_two_le_add a ‖x‖ ha (norm_nonneg x)
    rw [if_neg (not_le.mpr hlt)] at hscale
    have hcoef : 4 * ‖x‖ ^ (-(2 : ℝ)) ≤ 4 * (4 * (a + ‖x‖) ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hscale (by norm_num)
    have hfinal : 4 * (4 * (a + ‖x‖) ^ (-(2 : ℝ))) =
        16 * (a + ‖x‖) ^ (-(2 : ℝ)) := by ring
    have hle16 : (16 : ℝ) ≤ max (4 * C1) 16 := le_max_right _ _
    calc ‖trkA4_convK φ a x‖ ≤ 4 * ‖x‖ ^ (-(2 : ℝ)) := h1
      _ ≤ 4 * (4 * (a + ‖x‖) ^ (-(2 : ℝ))) := hcoef
      _ = 16 * (a + ‖x‖) ^ (-(2 : ℝ)) := hfinal
      _ ≤ max (4 * C1) 16 * (a + ‖x‖) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hle16 hpow_nn

/-- Derivative of `-(a+r)⁻¹` is `(a+r)⁻²`. -/
lemma trkA4_deriv_neg_inv_add (a : ℝ) (ha : 0 < a) :
    ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r : ℝ => -((a + r)⁻¹)) ((a + r) ^ (-(2 : ℝ))) r := by
  intro r hr
  have hpos : 0 < a + r := by linarith [show (0 : ℝ) < r from hr]
  have hlin : HasDerivAt (fun r : ℝ => a + r) 1 r := by
    simpa using (hasDerivAt_id r).const_add a
  have hd : HasDerivAt (fun r : ℝ => (a + r)⁻¹) (-((a + r) ^ 2)⁻¹) r := by
    have hinv := (hasDerivAt_inv (x := a + r) hpos.ne').comp r hlin
    simpa [Function.comp_def] using hinv
  have hneg := hd.neg
  have heq : -(-((a + r) ^ 2)⁻¹) = (a + r) ^ (-(2 : ℝ)) := by
    rw [neg_neg, Real.rpow_neg hpos.le]
    norm_num
  simpa [Pi.neg_def, heq] using hneg

/-- The improper integral `∫₀^∞ (a+r)⁻² dr` equals `a⁻¹`. -/
lemma trkA4_Ioi_add_rpow_neg_two (a : ℝ) (ha : 0 < a) :
    ∫ r in Set.Ioi (0 : ℝ), (a + r) ^ (-(2 : ℝ)) = a⁻¹ := by
  have hcont : ContinuousWithinAt (fun r : ℝ => -((a + r)⁻¹)) (Set.Ici (0 : ℝ)) 0 := by
    have hc : ContinuousOn (fun r : ℝ => -((a + r)⁻¹)) (Set.Ici (0 : ℝ)) := by
      refine continuous_neg.comp_continuousOn ?_
      refine ((continuous_const.add continuous_id).continuousOn).inv₀ ?_
      intro r hr
      have hr0 : (0 : ℝ) ≤ r := hr
      exact (by linarith : 0 < a + r).ne'
    exact hc.continuousWithinAt (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
  have hpos_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ (a + r) ^ (-(2 : ℝ)) := by
    intro r hr
    exact Real.rpow_nonneg (by linarith [show (0 : ℝ) < r from hr]) _
  have hg : Tendsto (fun r : ℝ => -((a + r)⁻¹)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun r : ℝ => a + r) atTop atTop :=
      tendsto_atTop_add_const_left atTop a tendsto_id
    have hinv : Tendsto (fun r : ℝ => (a + r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hshift
    simpa using hinv.neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (a := (0 : ℝ)) (l := (0 : ℝ))
    (g := fun r : ℝ => -((a + r)⁻¹))
    (g' := fun r : ℝ => (a + r) ^ (-(2 : ℝ)))
    hcont (trkA4_deriv_neg_inv_add a ha) hpos_deriv hg
  simpa using h

/-- Integrability of `(a + |x|)⁻⁴` on `ℝ³`. -/
lemma trkA4_integrable_add_norm_rpow_neg_four (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : Pos => (a + ‖x‖) ^ (-(4 : ℝ))) volume := by
  have hcont : Continuous (fun x : Pos => (a + ‖x‖) ^ (-(4 : ℝ))) := by
    have hnorm : Continuous (fun x : Pos => a + ‖x‖) :=
      continuous_const.add continuous_norm
    exact hnorm.rpow_const (fun x => Or.inl (by linarith [norm_nonneg x]))
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun r : ℝ => -((a + r)⁻¹)) ((a + r) ^ (-(2 : ℝ))) r :=
    trkA4_deriv_neg_inv_add a ha
  have hpos_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ (a + r) ^ (-(2 : ℝ)) := by
    intro r hr
    exact Real.rpow_nonneg (by linarith [show (0 : ℝ) < r from hr]) _
  have hg : Tendsto (fun r : ℝ => -((a + r)⁻¹)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun r : ℝ => a + r) atTop atTop :=
      tendsto_atTop_add_const_left atTop a tendsto_id
    have hinv : Tendsto (fun r : ℝ => (a + r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hshift
    simpa using hinv.neg
  have hint2 : IntegrableOn (fun r : ℝ => (a + r) ^ (-(2 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (g := fun r : ℝ => -((a + r)⁻¹))
      (g' := fun r : ℝ => (a + r) ^ (-(2 : ℝ)))
      (by
        exact (by
          have hc : ContinuousOn (fun r : ℝ => -((a + r)⁻¹)) (Set.Ici (0 : ℝ)) := by
            refine continuous_neg.comp_continuousOn ?_
            refine ((continuous_const.add continuous_id).continuousOn).inv₀ ?_
            intro r hr
            exact (by linarith [show (0 : ℝ) ≤ r from hr] : 0 < a + r).ne'
          exact hc.continuousWithinAt (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)))
      hderiv hpos_deriv hg
  have hint_left : IntegrableOn (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)))
      (Set.Ioi (0 : ℝ)) := by
    refine hint2.mono' ?_ ?_
    · have hc : ContinuousOn (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)))
          (Set.Ioi (0 : ℝ)) := by
        have hpow : ContinuousOn (fun y : ℝ => (a + y) ^ (-(4 : ℝ))) (Set.Ioi (0 : ℝ)) := by
          refine ((continuous_const.add continuous_id).continuousOn).rpow_const ?_
          intro y hy
          left
          have hy0 : (0 : ℝ) < y := hy
          change a + y ≠ 0
          linarith
        exact (continuous_id.pow 2).continuousOn.mul hpow
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : (0 : ℝ) < y := hy
      have hpos : 0 < a + y := by linarith
      have hnn : 0 ≤ y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)) := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hsq : y ^ (2 : ℕ) ≤ (a + y) ^ 2 := by
        have : y ≤ a + y := by linarith
        exact pow_le_pow_left₀ hy0.le this 2
      have hpow4 : 0 < (a + y) ^ (4 : ℝ) := Real.rpow_pos_of_pos hpos _
      calc y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ))
          ≤ (a + y) ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)
        _ = (a + y) ^ (-(2 : ℝ)) := by
              have h2 : (a + y) ^ (2 : ℕ) = (a + y) ^ (2 : ℝ) :=
                (Real.rpow_natCast (a + y) 2).symm
              rw [h2, ← Real.rpow_add hpos]
              norm_num
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hint_smul : IntegrableOn
      (fun y : ℝ => y ^ (Module.finrank ℝ Pos - 1) • (a + y) ^ (-(4 : ℝ)))
      (Set.Ioi (0 : ℝ)) := by
    simpa [hfin, smul_eq_mul] using hint_left
  exact (MeasureTheory.integrable_fun_norm_addHaar (μ := (volume : Measure Pos))
    (f := fun r : ℝ => (a + r) ^ (-(4 : ℝ)))).mpr hint_smul

/-- The radial `L¹` bound `∫_{ℝ³} (a+|x|)⁻⁴ dx ≤ 4π a⁻¹`. -/
lemma trkA4_lintegral_add_norm_rpow_neg_four_le (a : ℝ) (ha : 0 < a) :
    ∫⁻ x : Pos, ENNReal.ofReal ((a + ‖x‖) ^ (-(4 : ℝ))) ≤
      ENNReal.ofReal (4 * Real.pi * a⁻¹) := by
  have hint := trkA4_integrable_add_norm_rpow_neg_four a ha
  have hreal_eq : ∫ x : Pos, (a + ‖x‖) ^ (-(4 : ℝ)) =
      4 * Real.pi * (∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ))) := by
    rw [integral_fun_norm_addHaar (μ := (volume : Measure Pos))
      (f := fun r : ℝ => (a + r) ^ (-(4 : ℝ)))]
    have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
    rw [hfin]
    rw [trkA4_volume_real_ball]
    simp only [nsmul_eq_mul, smul_eq_mul]
    have hcast : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [hcast]
    norm_num
    ring
  have hmono : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ)) ≤
      ∫ r in Set.Ioi (0 : ℝ), (a + r) ^ (-(2 : ℝ)) := by
    have hint2 : IntegrableOn (fun r : ℝ => (a + r) ^ (-(2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
      have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
          HasDerivAt (fun r : ℝ => -((a + r)⁻¹)) ((a + r) ^ (-(2 : ℝ))) r :=
        trkA4_deriv_neg_inv_add a ha
      have hpos_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ (a + r) ^ (-(2 : ℝ)) := by
        intro r hr; exact Real.rpow_nonneg (by linarith [show (0 : ℝ) < r from hr]) _
      have hg : Tendsto (fun r : ℝ => -((a + r)⁻¹)) atTop (𝓝 0) := by
        have hshift : Tendsto (fun r : ℝ => a + r) atTop atTop :=
          tendsto_atTop_add_const_left atTop a tendsto_id
        simpa using (tendsto_inv_atTop_zero.comp hshift).neg
      have hc : ContinuousWithinAt (fun r : ℝ => -((a + r)⁻¹)) (Set.Ici (0 : ℝ)) 0 := by
        have hcont : ContinuousOn (fun r : ℝ => -((a + r)⁻¹)) (Set.Ici (0 : ℝ)) := by
          refine continuous_neg.comp_continuousOn ?_
          refine ((continuous_const.add continuous_id).continuousOn).inv₀ ?_
          intro r hr
          exact (by linarith [show (0 : ℝ) ≤ r from hr] : 0 < a + r).ne'
        exact hcont.continuousWithinAt (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl)
      exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hc hderiv hpos_deriv hg
    have hint_left : IntegrableOn
        (fun r : ℝ => r ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ))) (Set.Ioi (0 : ℝ)) := by
      refine hint2.mono' ?_ ?_
      · have hc : ContinuousOn (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)))
            (Set.Ioi (0 : ℝ)) := by
          have hpow : ContinuousOn (fun y : ℝ => (a + y) ^ (-(4 : ℝ))) (Set.Ioi (0 : ℝ)) := by
            refine ((continuous_const.add continuous_id).continuousOn).rpow_const ?_
            intro y hy
            left
            have hy0 : (0 : ℝ) < y := hy
            change a + y ≠ 0
            linarith
          exact (continuous_id.pow 2).continuousOn.mul hpow
        exact hc.aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : (0 : ℝ) < y := hy
        have hpos : 0 < a + y := by linarith
        have hnn : 0 ≤ y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)) := by positivity
        rw [Real.norm_of_nonneg hnn]
        have hsq : y ^ (2 : ℕ) ≤ (a + y) ^ 2 := by
          exact pow_le_pow_left₀ hy0.le (by linarith : y ≤ a + y) 2
        calc y ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ))
            ≤ (a + y) ^ (2 : ℕ) * (a + y) ^ (-(4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)
          _ = (a + y) ^ (-(2 : ℝ)) := by
              have h2 : (a + y) ^ (2 : ℕ) = (a + y) ^ (2 : ℝ) :=
                (Real.rpow_natCast (a + y) 2).symm
              rw [h2, ← Real.rpow_add hpos]
              norm_num
    exact MeasureTheory.setIntegral_mono_on hint_left hint2 measurableSet_Ioi
      (fun r hr => by
        have hr0 : (0 : ℝ) < r := hr
        have hpos : 0 < a + r := by linarith
        have hnn : 0 ≤ r ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ)) := by positivity
        have hsq : r ^ (2 : ℕ) ≤ (a + r) ^ 2 :=
          pow_le_pow_left₀ hr0.le (by linarith : r ≤ a + r) 2
        calc r ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ))
            ≤ (a + r) ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)
          _ = (a + r) ^ (-(2 : ℝ)) := by
              have h2 : (a + r) ^ (2 : ℕ) = (a + r) ^ (2 : ℝ) :=
                (Real.rpow_natCast (a + r) 2).symm
              rw [h2, ← Real.rpow_add hpos]
              norm_num)
  have hreal_le : ∫ x : Pos, (a + ‖x‖) ^ (-(4 : ℝ)) ≤ 4 * Real.pi * a⁻¹ := by
    rw [hreal_eq]
    have h4pi : 0 ≤ 4 * Real.pi := by positivity
    calc 4 * Real.pi * (∫ r in Set.Ioi (0 : ℝ), r ^ (2 : ℕ) * (a + r) ^ (-(4 : ℝ)))
        ≤ 4 * Real.pi * (∫ r in Set.Ioi (0 : ℝ), (a + r) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono h4pi
      _ = 4 * Real.pi * a⁻¹ := by rw [trkA4_Ioi_add_rpow_neg_two a ha]
  calc ∫⁻ x : Pos, ENNReal.ofReal ((a + ‖x‖) ^ (-(4 : ℝ)))
      = ENNReal.ofReal (∫ x : Pos, (a + ‖x‖) ^ (-(4 : ℝ))) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => Real.rpow_nonneg (by linarith [norm_nonneg x]) _)
    _ ≤ ENNReal.ofReal (4 * Real.pi * a⁻¹) := ENNReal.ofReal_le_ofReal hreal_le

/-- The squared `L²` norm of a component `J_a` is bounded by `C a⁻¹`. -/
theorem trkA4_lintegral_Ja_sq_le {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (k : Fin 3),
      (∫⁻ x : Pos, ENNReal.ofReal (‖trkA4_Ja φ a y x k‖ ^ 2) ∂volume) ≤
        ENNReal.ofReal (C * a⁻¹) := by
  obtain ⟨C0, hC00, hC0⟩ := trkA4_convK_global_bound hφ
  refine ⟨C0 ^ 2 * (4 * Real.pi), by positivity, ?_⟩
  intro a ha y k
  let f : Pos → ℝ := fun x => ‖trkA4_Ja φ a y x k‖ ^ 2
  have hf_cont : Continuous f := by
    have hJa : Continuous (fun x : Pos => trkA4_Ja φ a y x k) :=
      trkA4_Ja_continuous hφ ha y k
    exact hJa.norm.pow 2
  have hbound : ∀ x : Pos, f x ≤ C0 ^ 2 * (a + ‖y - x‖) ^ (-(4 : ℝ)) := by
    intro x
    have hcomp : ‖trkA4_Ja φ a y x k‖ ≤ ‖trkA4_convK φ a (y - x)‖ :=
      PiLp.norm_apply_le (trkA4_convK φ a (y - x)) k
    have hglob := hC0 a ha (y - x)
    have hsum_nn : 0 ≤ a + ‖y - x‖ := by linarith [norm_nonneg (y - x)]
    have hsq : ‖trkA4_Ja φ a y x k‖ ^ 2 ≤
        (C0 * (a + ‖y - x‖) ^ (-(2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hcomp.trans hglob) 2
    have hC0sq : (C0 * (a + ‖y - x‖) ^ (-(2 : ℝ))) ^ 2 =
        C0 ^ 2 * (a + ‖y - x‖) ^ (-(4 : ℝ)) := by
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast ((a + ‖y - x‖) ^ (-(2 : ℝ))) 2,
        ← Real.rpow_mul hsum_nn]
      norm_num
    exact hsq.trans_eq hC0sq
  have hdom : Integrable (fun x : Pos => C0 ^ 2 * (a + ‖y - x‖) ^ (-(4 : ℝ))) volume := by
    have hbase := trkA4_integrable_add_norm_rpow_neg_four a ha
    have hshift : Integrable (fun x : Pos => (a + ‖y - x‖) ^ (-(4 : ℝ))) volume := by
      simpa [norm_sub_rev] using hbase.comp_sub_left y
    exact hshift.const_mul (C0 ^ 2)
  have hf_int : Integrable f volume := by
    refine Integrable.mono' hdom hf_cont.aestronglyMeasurable ?_
    filter_upwards with x
    have hnn : 0 ≤ f x := sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hbound x
  have hint_le : ∫ x : Pos, f x ≤ C0 ^ 2 * (4 * Real.pi * a⁻¹) := by
    have hmono : ∫ x : Pos, f x ≤
        ∫ x : Pos, C0 ^ 2 * (a + ‖y - x‖) ^ (-(4 : ℝ)) :=
      integral_mono hf_int hdom hbound
    have hshift_int : ∫ x : Pos, (a + ‖y - x‖) ^ (-(4 : ℝ)) =
        ∫ z : Pos, (a + ‖z‖) ^ (-(4 : ℝ)) := by
      exact integral_sub_left_eq_self (μ := (volume : Measure Pos))
        (fun z : Pos => (a + ‖z‖) ^ (-(4 : ℝ))) y
    have hbase_le : ∫ z : Pos, (a + ‖z‖) ^ (-(4 : ℝ)) ≤ 4 * Real.pi * a⁻¹ := by
      have hlint := trkA4_lintegral_add_norm_rpow_neg_four_le a ha
      have hint := trkA4_integrable_add_norm_rpow_neg_four a ha
      have heq := ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun z : Pos =>
          Real.rpow_nonneg (by linarith [norm_nonneg z]) _)
      rw [← heq] at hlint
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
    calc ∫ x : Pos, f x
        ≤ ∫ x : Pos, C0 ^ 2 * (a + ‖y - x‖) ^ (-(4 : ℝ)) := hmono
      _ = C0 ^ 2 * ∫ x : Pos, (a + ‖y - x‖) ^ (-(4 : ℝ)) := integral_const_mul _ _
      _ = C0 ^ 2 * ∫ z : Pos, (a + ‖z‖) ^ (-(4 : ℝ)) := by rw [hshift_int]
      _ ≤ C0 ^ 2 * (4 * Real.pi * a⁻¹) :=
          mul_le_mul_of_nonneg_left hbase_le (by positivity)
  calc ∫⁻ x : Pos, ENNReal.ofReal (‖trkA4_Ja φ a y x k‖ ^ 2)
      = ENNReal.ofReal (∫ x : Pos, f x) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal hf_int
          (Eventually.of_forall fun x => sq_nonneg _)
    _ ≤ ENNReal.ofReal (C0 ^ 2 * (4 * Real.pi * a⁻¹)) := ENNReal.ofReal_le_ofReal hint_le
    _ = ENNReal.ofReal ((C0 ^ 2 * (4 * Real.pi)) * a⁻¹) := by ring_nf

end VPFPChaos.Tracking.A4
