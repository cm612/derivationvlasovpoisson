module

public import RieszChaos.ProofsB.MaxwellLayer.MxrF1
public import RieszChaos.ProofsB.S5.Regularity.S5FieldJets

/-! # Riesz fields of a density with weighted decay

For a smooth `ρ : Pos → ℝ` whose derivatives of order `m` decay like `C_m (1+|x|²)^{-4}`, the
field `x ↦ ∫ ρ(x-z) K(z) dz` is smooth, its derivatives are the convolutions of the derivatives
of `ρ` with the kernel, and they are bounded by `C_m` times a fixed constant. This is the generic
form of `MxfB2`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- The Taylor expansion of the convolution of a decaying density with the Riesz kernel, on a
unit ball. -/
theorem mxr_field_taylor_ball {α : ℝ} (hα : IsRieszExponent α) {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (C : ℕ → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ (i : ℕ) (x : Pos), ‖iteratedFDeriv ℝ i ρ x‖ ≤
      C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)))
    (N : ℕ) (x₀ : Pos) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => ∫ z : Pos, ρ (x - z) • rieszKernel α z)
      (fun x i => ∫ z : Pos, (iteratedFDeriv ℝ i ρ (x - z)).smulRight (rieszKernel α z))
      (Metric.ball x₀ 1) := by
  have hρN : ContDiff ℝ (N : WithTop ℕ∞) ρ := hρ.of_le (by exact_mod_cast le_top)
  let bd : ℕ → Pos → ℝ := fun i z =>
    (C i * 81) * ((1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖)
  have hbdint : ∀ i : ℕ, Integrable (bd i) (volume : Measure Pos) := fun i =>
    ((integrable_kernel_decay hα x₀).const_mul (C i * 81))
  have hKmeas : Measurable (fun z : Pos => rieszKernel α z) := measurable_rieszKernel α
  have hFT : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => ∫ z : Pos, ρ (x - z) • rieszKernel α z)
      (fun x i => ∫ z : Pos, (iteratedFDeriv ℝ i ρ (x - z)).smulRight (rieszKernel α z))
      (Metric.ball x₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := (volume : Measure Pos)) (s := Metric.ball x₀ 1) Metric.isOpen_ball
      (bound := bd) ?_ ?_ ?_ ?_
    · intro x hx i hi
      have hiN : i ≤ N := by exact_mod_cast hi
      have hcont1 : Continuous (fun z : Pos => iteratedFDeriv ℝ i ρ (x - z)) :=
        (hρN.continuous_iteratedFDeriv (m := i) hi).comp (continuous_const.sub continuous_id)
      let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin i => Pos) Pos
      have hprod : AEStronglyMeasurable (fun z : Pos =>
          (iteratedFDeriv ℝ i ρ (x - z), rieszKernel α z)) (volume : Measure Pos) :=
        hcont1.aestronglyMeasurable.prodMk hKmeas.aestronglyMeasurable
      have hmeas2 : AEStronglyMeasurable (fun z : Pos =>
          (iteratedFDeriv ℝ i ρ (x - z)).smulRight (rieszKernel α z))
          (volume : Measure Pos) := by
        have h := L.continuous₂.comp_aestronglyMeasurable hprod
        simpa [L, Function.uncurry, ContinuousMultilinearMap.smulRightL_apply] using h
      exact hmeas2
    · refine Filter.Eventually.of_forall fun z x hx i hi => ?_
      have hdist : ‖x₀ - z‖ ≤ ‖x - z‖ + 1 := by
        have hx1 : ‖x - x₀‖ < 1 := by
          simpa [Metric.mem_ball, dist_eq_norm] using hx
        have hx1' : ‖x₀ - x‖ < 1 := by rwa [norm_sub_rev]
        calc ‖x₀ - z‖ = ‖(x₀ - x) + (x - z)‖ := by congr 1; abel
          _ ≤ ‖x₀ - x‖ + ‖x - z‖ := norm_add_le _ _
          _ ≤ ‖x - z‖ + 1 := by linarith
      have hfac : (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) ≤
          81 * (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) := by
        set a := ‖x - z‖
        set b := ‖x₀ - z‖
        have ha : 0 ≤ a := norm_nonneg _
        have hb : 0 ≤ b := norm_nonneg _
        have hle : 1 + b ^ 2 ≤ 3 * (1 + a ^ 2) := by nlinarith [sq_nonneg (a - 1), sq_nonneg a]
        have hposB : 0 < 1 + b ^ 2 := by positivity
        have hposA : 0 < 1 + a ^ 2 := by positivity
        have h1 : (3 * (1 + a ^ 2)) ^ (-(4 : ℝ)) ≤ (1 + b ^ 2) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hposB hle (by norm_num)
        have h2 : (3 * (1 + a ^ 2)) ^ (-(4 : ℝ)) =
            3 ^ (-(4 : ℝ)) * (1 + a ^ 2) ^ (-(4 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hposA.le]
        have h3 : (3 : ℝ) ^ (-(4 : ℝ)) = (1 / 81 : ℝ) := by
          rw [show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        rw [h2, h3] at h1
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 81 by norm_num)
        calc (1 + a ^ 2) ^ (-(4 : ℝ))
            = 81 * ((1 / 81 : ℝ) * (1 + a ^ 2) ^ (-(4 : ℝ))) := by field_simp
          _ ≤ 81 * (1 + b ^ 2) ^ (-(4 : ℝ)) := this
      have hnorm := ContinuousMultilinearMap.norm_smulRight
        (iteratedFDeriv ℝ i ρ (x - z)) (rieszKernel α z)
      calc ‖(iteratedFDeriv ℝ i ρ (x - z)).smulRight (rieszKernel α z)‖
          = ‖iteratedFDeriv ℝ i ρ (x - z)‖ * ‖rieszKernel α z‖ := hnorm
        _ ≤ (C i * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ := by
            exact mul_le_mul_of_nonneg_right (hC i (x - z)) (norm_nonneg _)
        _ ≤ (C i * (81 * (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)))) * ‖rieszKernel α z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hfac (hC0 i)
        _ = bd i z := by dsimp [bd]; ring
    · intro i hi
      exact hbdint i
    · refine Filter.Eventually.of_forall fun z => ?_
      exact (hasFTaylorSeries_smul_const (α := α) (hρ := hρN) z).mono (Set.subset_univ _)
  exact hFT

/-- The convolution field of a decaying density is smooth. -/
theorem mxr_field_contDiff {α : ℝ} (hα : IsRieszExponent α) {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (C : ℕ → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ (i : ℕ) (x : Pos), ‖iteratedFDeriv ℝ i ρ x‖ ≤
      C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => ∫ z : Pos, ρ (x - z) • rieszKernel α z) := by
  rw [contDiff_infty]
  intro N
  rw [contDiff_iff_contDiffAt]
  intro x₀
  exact ((mxr_field_taylor_ball hα hρ C hC0 hC N x₀).contDiffOn).contDiffAt
    (Metric.ball_mem_nhds x₀ zero_lt_one)

/-- The derivatives of the convolution field are the convolutions of the derivatives. -/
theorem mxr_field_iteratedFDeriv_eq {α : ℝ} (hα : IsRieszExponent α) {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (C : ℕ → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ (i : ℕ) (x : Pos), ‖iteratedFDeriv ℝ i ρ x‖ ≤
      C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) (m : ℕ) (x : Pos) :
    iteratedFDeriv ℝ m (fun y : Pos => ∫ z : Pos, ρ (y - z) • rieszKernel α z) x =
      ∫ z : Pos, (iteratedFDeriv ℝ m ρ (x - z)).smulRight (rieszKernel α z) := by
  have h := mxr_field_taylor_ball hα hρ C hC0 hC m x
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
  have hcoef := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (le_rfl : (m : WithTop ℕ∞) ≤ m)
    Metric.isOpen_ball.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hx] at hcoef
  exact hcoef.symm

/-- Uniform bound of the derivatives of the convolution field, linear in the decay constants. -/
theorem mxr_field_iteratedFDeriv_bound {α : ℝ} (hα : IsRieszExponent α) {ρ : Pos → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (C : ℕ → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ (i : ℕ) (x : Pos), ‖iteratedFDeriv ℝ i ρ x‖ ≤
      C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ))) (m : ℕ) (x : Pos) :
    ‖iteratedFDeriv ℝ m (fun y : Pos => ∫ z : Pos, ρ (y - z) • rieszKernel α z) x‖ ≤
      C m * ((∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)) + ∫ z : Pos, (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ))) := by
  rw [mxr_field_iteratedFDeriv_eq hα hρ C hC0 hC m x]
  have hkern := integral_kernel_decay_le hα x
  have hmeas : AEStronglyMeasurable (fun z : Pos =>
      (iteratedFDeriv ℝ m ρ (x - z)).smulRight (rieszKernel α z)) (volume : Measure Pos) := by
    have hcont1 : Continuous (fun z : Pos => iteratedFDeriv ℝ m ρ (x - z)) :=
      (hρ.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).comp
        (continuous_const.sub continuous_id)
    have hprod : AEStronglyMeasurable (fun z : Pos =>
        (iteratedFDeriv ℝ m ρ (x - z), rieszKernel α z)) (volume : Measure Pos) :=
      hcont1.aestronglyMeasurable.prodMk (measurable_rieszKernel α).aestronglyMeasurable
    let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Pos) Pos
    have h := L.continuous₂.comp_aestronglyMeasurable hprod
    simpa [L, Function.uncurry, ContinuousMultilinearMap.smulRightL_apply] using h
  have hint : Integrable (fun z : Pos =>
      (iteratedFDeriv ℝ m ρ (x - z)).smulRight (rieszKernel α z)) (volume : Measure Pos) := by
    refine ((integrable_kernel_decay hα x).const_mul (C m)).mono' hmeas ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [ContinuousMultilinearMap.norm_smulRight]
    calc ‖iteratedFDeriv ℝ m ρ (x - z)‖ * ‖rieszKernel α z‖
        ≤ (C m * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ :=
          mul_le_mul_of_nonneg_right (hC m (x - z)) (norm_nonneg _)
      _ = C m * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by ring
  calc ‖∫ z : Pos, (iteratedFDeriv ℝ m ρ (x - z)).smulRight (rieszKernel α z)‖
      ≤ ∫ z : Pos, C m * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono hint.norm ((integrable_kernel_decay hα x).const_mul (C m)) ?_
        intro z
        dsimp only
        rw [ContinuousMultilinearMap.norm_smulRight]
        calc ‖iteratedFDeriv ℝ m ρ (x - z)‖ * ‖rieszKernel α z‖
            ≤ (C m * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ :=
              mul_le_mul_of_nonneg_right (hC m (x - z)) (norm_nonneg _)
          _ = C m * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by ring
    _ = C m * ∫ z : Pos, (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ :=
        integral_const_mul _ _
    _ ≤ C m * ((∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)) + ∫ z : Pos, (1 + ‖z‖ ^ 2) ^ (-(4 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (hC0 m)
        exact hkern

end RieszChaos.ProofsB.Mxw
