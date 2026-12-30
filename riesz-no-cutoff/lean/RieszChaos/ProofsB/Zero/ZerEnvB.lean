module

public import RieszChaos.ProofsB.Zero.ZerEnvA
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology

namespace RieszChaos.ProofsB

/-! # Smoothing of the envelope by a unit bump (plan Z2, envelope step 2)

`ρ` is a normalised bump supported in the unit ball of phase space, and
`g1 = zerEnv s ⋆ ρ`.  Because `zerEnv s` is unit-scale log-Lipschitz, the
convolution satisfies `e^{-1} zerEnv s z ≤ g1 z ≤ e zerEnv s z`, and `g1` is
smooth. -/

/-! ## Translation and reflection invariance of phase-space Lebesgue measure -/

lemma zer_pos_neg : (volume : Measure Pos).IsNegInvariant := by
  have : (volume : Measure Pos).InnerRegular := inferInstance
  infer_instance

instance zer_phase_neg_inst : (volume : Measure Phase).IsNegInvariant := by
  have h1 := zer_pos_neg
  constructor
  show Measure.map (fun x : Phase => -x) (Measure.prod (volume : Measure Pos) (volume : Measure Pos))
    = Measure.prod (volume : Measure Pos) (volume : Measure Pos)
  have hfun : (fun x : Phase => -x) = Prod.map Neg.neg Neg.neg := rfl
  rw [hfun, ← Measure.map_prod_map (volume : Measure Pos) (volume : Measure Pos) measurable_neg measurable_neg]
  have h2 : Measure.map (Neg.neg : Pos → Pos) volume = volume := Measure.IsNegInvariant.neg_eq_self
  rw [h2]

instance zer_phase_addLeft_inst : (volume : Measure Phase).IsAddLeftInvariant := by
  rw [show (volume : Measure Phase) = Measure.prod (volume : Measure Pos) (volume : Measure Pos) from rfl]
  infer_instance

lemma zer_integral_sub_left {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Phase → V) (x : Phase) : ∫ t, f (x - t) = ∫ t, f t := by
  have := zer_phase_neg_inst
  have := zer_phase_addLeft_inst
  exact integral_sub_left_eq_self f volume x

/-- The bump base with inner radius `1/2` and outer radius `1`. -/
noncomputable def zerRhoBump : ContDiffBump (0 : Phase) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The normalised bump `ρ` (nonnegative, smooth, support in the unit ball, `∫ ρ = 1`). -/
noncomputable def zerRho : Phase → ℝ := zerRhoBump.normed volume

lemma zerRho_contDiff : ContDiff ℝ (⊤ : ℕ∞) zerRho := zerRhoBump.contDiff_normed

lemma zerRho_cs : HasCompactSupport zerRho := zerRhoBump.hasCompactSupport_normed

lemma zerRho_nonneg (y : Phase) : 0 ≤ zerRho y := zerRhoBump.nonneg_normed y

lemma zerRho_integral : ∫ y, zerRho y = 1 := zerRhoBump.integral_normed

lemma zerRho_zero {y : Phase} (hy : 1 ≤ ‖y‖) : zerRho y = 0 := by
  by_contra h
  have hm : y ∈ Function.support zerRho := h
  unfold zerRho at hm
  rw [zerRhoBump.support_normed_eq] at hm
  have hr : zerRhoBump.rOut = 1 := rfl
  rw [Metric.mem_ball, dist_zero_right, hr] at hm
  linarith

/-- Derivatives of `ρ` of any order vanish outside the unit ball. -/
lemma zerRho_iter_zero (n : ℕ) {y : Phase} (hy : 1 < ‖y‖) :
    iteratedFDeriv ℝ n zerRho y = 0 := by
  by_contra hne
  have h1 := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := zerRho) n
    (Function.mem_support.mpr hne)
  unfold zerRho at h1
  rw [zerRhoBump.tsupport_normed_eq] at h1
  have hr : zerRhoBump.rOut = 1 := rfl
  rw [Metric.mem_closedBall, dist_zero_right, hr] at h1
  linarith

/-- The smoothed envelope `g1 = zerEnv s ⋆ ρ`. -/
noncomputable def zerG1 (s : Phase → ℝ) : Phase → ℝ :=
  convolution (zerEnv s) zerRho (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma zerG1_apply (s : Phase → ℝ) (z : Phase) :
    zerG1 s z = ∫ t, zerEnv s t * zerRho (z - t) := by
  simp only [zerG1, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

lemma zerG1_contDiff {s : Phase → ℝ} (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M) :
    ContDiff ℝ (⊤ : ℕ∞) (zerG1 s) := by
  have hloc : LocallyIntegrable (zerEnv s) volume :=
    (zerEnv_continuous hs0 hM).locallyIntegrable
  exact HasCompactSupport.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := volume) zerRho_cs hloc zerRho_contDiff

/-- The sandwich `e^{-1} zerEnv s z ≤ zerG1 s z ≤ e zerEnv s z`. -/
lemma zerG1_bounds {s : Phase → ℝ} (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M)
    (z : Phase) :
    Real.exp (-1) * zerEnv s z ≤ zerG1 s z ∧ zerG1 s z ≤ Real.exp 1 * zerEnv s z := by
  have hint_one : ∫ t, zerRho (z - t) = 1 := by
    rw [zer_integral_sub_left]
    exact zerRho_integral
  have hcs0 : HasCompactSupport fun t : Phase => zerRho (z - t) :=
    zerRho_cs.comp_homeomorph (Homeomorph.subLeft z)
  have hcont0 : Continuous fun t : Phase => zerRho (z - t) :=
    zerRho_contDiff.continuous.comp (continuous_const.sub continuous_id)
  have hI0 : Integrable fun t : Phase => zerRho (z - t) :=
    hcont0.integrable_of_hasCompactSupport hcs0
  have hcont : Continuous fun t : Phase => zerEnv s t * zerRho (z - t) :=
    (zerEnv_continuous hs0 hM).mul hcont0
  have hcs : HasCompactSupport fun t : Phase => zerEnv s t * zerRho (z - t) :=
    hcs0.mul_left
  have hI : Integrable fun t : Phase => zerEnv s t * zerRho (z - t) :=
    hcont.integrable_of_hasCompactSupport hcs
  have hLow : ∫ t, Real.exp (-1) * zerEnv s z * zerRho (z - t)
      ≤ ∫ t, zerEnv s t * zerRho (z - t) := by
    apply integral_mono (hI0.const_mul _) hI
    intro t
    dsimp only
    by_cases ht : 1 ≤ ‖z - t‖
    · rw [zerRho_zero ht]
      simp
    · push_neg at ht
      have h1 : Real.exp (-1) * zerEnv s z ≤ zerEnv s t := by
        have h2 := zerEnv_lower hs0 hM t z
        have he : Real.exp (-1) ≤ Real.exp (-‖z - t‖) := Real.exp_le_exp.mpr (by linarith)
        calc Real.exp (-1) * zerEnv s z ≤ Real.exp (-‖z - t‖) * zerEnv s z :=
              mul_le_mul_of_nonneg_right he (zerEnv_nonneg hs0 hM z)
          _ ≤ zerEnv s t := h2
      exact mul_le_mul_of_nonneg_right h1 (zerRho_nonneg _)
  have hUp : ∫ t, zerEnv s t * zerRho (z - t)
      ≤ ∫ t, Real.exp 1 * zerEnv s z * zerRho (z - t) := by
    apply integral_mono hI (hI0.const_mul _)
    intro t
    dsimp only
    by_cases ht : 1 ≤ ‖z - t‖
    · rw [zerRho_zero ht]
      simp
    · push_neg at ht
      have h1 : zerEnv s t ≤ Real.exp 1 * zerEnv s z := by
        have h2 := zerEnv_le_mul hs0 hM t z
        rw [norm_sub_rev] at h2
        have he : Real.exp ‖z - t‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.le
        calc zerEnv s t ≤ Real.exp ‖z - t‖ * zerEnv s z := h2
          _ ≤ Real.exp 1 * zerEnv s z :=
              mul_le_mul_of_nonneg_right he (zerEnv_nonneg hs0 hM z)
      exact mul_le_mul_of_nonneg_right h1 (zerRho_nonneg _)
  have hL : ∫ t, Real.exp (-1) * zerEnv s z * zerRho (z - t) = Real.exp (-1) * zerEnv s z := by
    rw [integral_const_mul, hint_one, mul_one]
  have hU : ∫ t, Real.exp 1 * zerEnv s z * zerRho (z - t) = Real.exp 1 * zerEnv s z := by
    rw [integral_const_mul, hint_one, mul_one]
  rw [zerG1_apply]
  constructor
  · linarith [hL, hLow]
  · linarith [hU, hUp]

end RieszChaos.ProofsB
