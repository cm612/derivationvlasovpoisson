module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadDecomp
public import RieszChaos.ProofsB.E4Free.E4FreeTimePhys
public import RieszChaos.ProofsB.E4Inc.E4PairResidualSharp
public import RieszChaos.ProofsB.E4Inc.E4IncPhysFinal
public import RieszChaos.ProofsB.E4Inc.E4QuadBlockEstimate
public import RieszChaos.ProofsB.E4Inc.E4IncProjectionEmpirical
public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair
public import RieszChaos.ProofsB.E4Inc.E4IncPhysBounds
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import RieszChaos.ProofsB.E3Grad.E3GradClosing
public import RieszChaos.ProofsB.E3.RowPkernel
public import RieszChaos.ProofsB.E4Free.E4FreeQuadBoundA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform-in-time Hilbert–Schmidt bound for the regularised linearised
kernel: `‖T_s^R‖_HS² ≤ C R⁻¹` for every time `s` in the soft interval and
every cutoff `R ∈ (0,1]`. -/
theorem kernelHSSq_regularisedLinearisedKernel_uniform
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ s ∈ softTimeInterval T0,
        kernelHSSq (vlasovMeasure f s) (regularisedLinearisedKernel 2 χ R f s) ≤
          C * R ^ (-1 : ℝ) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  obtain ⟨Bψ, hBψ0, hBψ⟩ := ecm1_score_bound hf
  obtain ⟨C0, hC00, hrow⟩ := regularisedForceKernel_row_sq_le hf hT0 hχ
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  refine ⟨Bψ ^ 2 * C0, by positivity, fun R hR hR1 s hs => ?_⟩
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := e4_phys_prob D hs
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hBψ s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  let T : Phase → Phase → ℝ := regularisedLinearisedKernel 2 χ R f s
  let L : Phase → Phase → Pos := fun x y : Phase => regularisedForceKernel 2 χ R f s x y
  have hTm : Measurable (Function.uncurry T) := by
    have h := measurable_regularisedLinearisedKernel_soft hχ hf hs hR.le
    have hfun : Function.uncurry T =
        Function.uncurry (fun z z' : Phase => regularisedLinearisedKernel 2 χ R f s z z') := by
      rfl
    rw [hfun]
    exact h
  have hL_bd : ∀ x y : Phase, ‖L x y‖ ≤ 2 * R ^ (-2 : ℝ) := by
    intro x y
    exact regularisedForceKernel_norm_le D hs hR x y
  have hT_bd : ∀ x y : Phase, |T x y| ≤ Bψ * (2 * R ^ (-2 : ℝ)) := by
    intro x y
    exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hR hCρ0 hρs
      hBψ0 hψs hρint x y
  have hT2_int : Integrable (fun p : Phase × Phase => (T p.1 p.2) ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine Integrable.of_bound (hTm.pow_const 2).aestronglyMeasurable
      ((Bψ * (2 * R ^ (-2 : ℝ))) ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT_bd p.1 p.2) 2
  have hL2_int : Integrable (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    have hLm : Measurable (Function.uncurry L) := by
      simpa only [L] using regularisedForceKernel_measurable D hs hR
    refine Integrable.of_bound ((hLm.norm).pow_const 2).aestronglyMeasurable
      ((2 * R ^ (-2 : ℝ)) ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd p.1 p.2) 2
  have hpt : ∀ x y : Phase, (T x y) ^ 2 ≤ Bψ ^ 2 * ‖L x y‖ ^ 2 := by
    intro x y
    have hinner : T x y = inner ℝ (velocityScore f s x) (L x y) := rfl
    rw [hinner]
    have h1 := abs_real_inner_le_norm (velocityScore f s x) (L x y)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at hsq
    have hb : ‖velocityScore f s x‖ ^ 2 ≤ Bψ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hψs x) 2
    exact hsq.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hmono : ∫ p : Phase × Phase, (T p.1 p.2) ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
      ∫ p : Phase × Phase, Bψ ^ 2 * ‖L p.1 p.2‖ ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    integral_mono hT2_int (hL2_int.const_mul (Bψ ^ 2)) (fun p => hpt p.1 p.2)
  have houter_int : Integrable (fun x : Phase =>
      ∫ y : Phase, ‖L x y‖ ^ 2 ∂(vlasovMeasure f s)) (vlasovMeasure f s) :=
    hL2_int.integral_prod_left
  have houter_le : ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2
      ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤ C0 * R ^ (-1 : ℝ) := by
    have h := integral_mono houter_int (integrable_const (C0 * R ^ (-1 : ℝ)))
      (fun x => by simpa only [L] using hrow R hR hR1 s hs x)
    simpa [integral_const, probReal_univ] using h
  have hLval : ∫ p : Phase × Phase, ‖L p.1 p.2‖ ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) =
      ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) :=
    integral_prod (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2) hL2_int
  have hTprod : kernelHSSq (vlasovMeasure f s) T =
      ∫ p : Phase × Phase, (T p.1 p.2) ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    (integral_prod (fun p : Phase × Phase => (T p.1 p.2) ^ 2) hT2_int).symm
  rw [show regularisedLinearisedKernel 2 χ R f s = T from rfl, hTprod]
  calc ∫ p : Phase × Phase, (T p.1 p.2) ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      ≤ ∫ p : Phase × Phase, Bψ ^ 2 * ‖L p.1 p.2‖ ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := hmono
    _ = Bψ ^ 2 * ∫ p : Phase × Phase, ‖L p.1 p.2‖ ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
        rw [integral_const_mul]
    _ = Bψ ^ 2 * ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by rw [hLval]
    _ ≤ Bψ ^ 2 * (C0 * R ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left houter_le (sq_nonneg Bψ)
    _ = Bψ ^ 2 * C0 * R ^ (-1 : ℝ) := by ring

lemma exactTruncationScale_cube {N : ℕ} (hN : 0 < N) :
    exactTruncationScale N ^ 3 = (N : ℝ) ^ (-2 : ℝ) := by
  unfold exactTruncationScale
  have hx : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmul : (N : ℝ) ^ (-(2 / 3 : ℝ) * 3) = ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 :=
    Real.rpow_mul_natCast hx (-(2 / 3 : ℝ)) 3
  rw [← hmul]
  congr 1
  norm_num

lemma exactTruncationScale_cube_le {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ 2 * exactTruncationScale N ^ 3 = 1 := by
  rw [exactTruncationScale_cube hN]
  have hx : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx.le]
    norm_num
  rw [hp]
  field_simp

lemma exactCoulombErrorFactor_sq_ge_first (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-2 : ℝ) *
      (exactTruncationScale N) ^ (-1 : ℝ) ≤
      (exactCoulombErrorFactor σ N) ^ 2 := by
  have hN0 : 0 < N := by omega
  have hx0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN0
  have ha0 : 0 < exactTruncationScale N := exactTruncationScale_pos hN0
  let t1 : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) *
    (exactTruncationScale N) ^ (-(1 / 2 : ℝ))
  let t2 : ℝ := (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
    (exactTruncationScale N) ^ (-(1 / 2 : ℝ))
  have hE : exactCoulombErrorFactor σ N = t1 + t2 := rfl
  have ht1n : 0 ≤ t1 := by
    dsimp [t1]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hd0.le _)) (Real.rpow_nonneg ha0.le _)
  have ht2n : 0 ≤ t2 := by
    dsimp [t2]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hd0.le _)) (Real.rpow_nonneg ha0.le _)
  have ht1sq : t1 ^ 2 = (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-2 : ℝ) *
      (exactTruncationScale N) ^ (-1 : ℝ) := by
    dsimp [t1]
    rw [mul_pow, mul_pow]
    rw [rpow_neg_half_sq hx0]
    rw [rpow_neg_one_sq hd0]
    rw [rpow_neg_half_sq ha0]
  have hcross : 0 ≤ 2 * t1 * t2 := by positivity
  have ht2sq : 0 ≤ t2 ^ 2 := sq_nonneg _
  rw [hE, sq]
  nlinarith [ht1sq, ht1n, ht2n, hcross, ht2sq]

lemma exactCoulombErrorFactor_sq_ge_second (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-6 : ℝ) *
      (exactTruncationScale N) ^ (-1 : ℝ) ≤
      (exactCoulombErrorFactor σ N) ^ 2 := by
  have hN0 : 0 < N := by omega
  have hx0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN0
  have ha0 : 0 < exactTruncationScale N := exactTruncationScale_pos hN0
  let t1 : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) * (softCutoffScale σ N) ^ (-1 : ℝ) *
    (exactTruncationScale N) ^ (-(1 / 2 : ℝ))
  let t2 : ℝ := (N : ℝ) ^ (-1 : ℝ) * (softCutoffScale σ N) ^ (-3 : ℝ) *
    (exactTruncationScale N) ^ (-(1 / 2 : ℝ))
  have hE : exactCoulombErrorFactor σ N = t1 + t2 := rfl
  have ht1n : 0 ≤ t1 := by
    dsimp [t1]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hd0.le _)) (Real.rpow_nonneg ha0.le _)
  have ht2n : 0 ≤ t2 := by
    dsimp [t2]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _)
      (Real.rpow_nonneg hd0.le _)) (Real.rpow_nonneg ha0.le _)
  have ht2sq : t2 ^ 2 = (N : ℝ) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-6 : ℝ) *
      (exactTruncationScale N) ^ (-1 : ℝ) := by
    dsimp [t2]
    rw [mul_pow, mul_pow]
    rw [rpow_sq_eq' (p := -(1 : ℝ)) hx0]
    rw [rpow_sq_eq' (p := -(3 : ℝ)) hd0]
    rw [rpow_neg_half_sq ha0]
    norm_num
  have hcross : 0 ≤ 2 * t1 * t2 := by positivity
  have ht1sq : 0 ≤ t1 ^ 2 := sq_nonneg _
  rw [hE, sq]
  nlinarith [ht2sq, ht1n, ht2n, hcross, ht1sq]

lemma mul_exactTruncationScale_sq_eq (σ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * exactTruncationScale N ^ 2 =
      (N : ℝ) ^ (-1 : ℝ) * (exactTruncationScale N) ^ (-1 : ℝ) := by
  have hN0 : 0 < N := by omega
  have hx : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hN0
  have hcube : exactTruncationScale N ^ 3 = (N : ℝ) ^ (-2 : ℝ) :=
    exactTruncationScale_cube hN0
  have hN2 : (N : ℝ) ^ 2 * exactTruncationScale N ^ 3 = 1 := by
    rw [hcube]
    rw [show (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ by
      rw [Real.rpow_neg hx.le]
      norm_num]
    field_simp
  rw [Real.rpow_neg_one, Real.rpow_neg_one]
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hx
  have hane : exactTruncationScale N ≠ 0 := ne_of_gt ha
  field_simp [hNne, hane]
  -- goal likely N^2 * a^3 = 1
  nlinarith [hN2]


end RieszChaos.ProofsB.E4Inc
