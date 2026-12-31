module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Regularity.S5FieldJets
public import RieszChaos.ProofsB.TwoLaw.S5RegularityS5SpatialDensity

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Regularity.S5FieldJets`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

open RieszChaos.ProofsB

lemma hasFTaylorSeries_rieszField_ball_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) (x₀ : Pos) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => rieszField α f t x)
      (fun x i => rieszFieldIter α (spatialDensity f t) i x) (Metric.ball x₀ 1) := by
  have hbase : GPath α T f := hf
  have hρ : ContDiff ℝ (N : WithTop ℕ∞) (spatialDensity f t) :=
    contDiff_spatialDensity_gen hf ht N
  
  have hρbound : ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (i : ℕ) (x : Pos), ‖iteratedFDeriv ℝ i (spatialDensity f t) x‖ ≤
        C i * (1 + ‖x‖ ^ 2) ^ (-(4 : ℝ)) := by
    choose B hB0 hB using fun i => exists_spatialDensityIter_bound_gen hf i
    refine ⟨B, hB0, fun i x => ?_⟩
    rw [iteratedFDeriv_spatialDensity_gen hf ht i x]
    exact hB i t ht x
  choose C hC0 hC using hρbound
  let bd : ℕ → Pos → ℝ := fun i z =>
    (C i * 81) * ((1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖)
  have hbdint : ∀ i : ℕ, Integrable (bd i) (volume : Measure Pos) := fun i =>
    ((integrable_kernel_decay hα x₀).const_mul (C i * 81))
  have hKmeas : Measurable (fun z : Pos => rieszKernel α z) := measurable_rieszKernel α
  have hFT : HasFTaylorSeriesUpToOn (N : WithTop ℕ∞)
      (fun x : Pos => ∫ z : Pos, spatialDensity f t (x - z) • rieszKernel α z)
      (fun x i => ∫ z : Pos,
        (iteratedFDeriv ℝ i (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
      (Metric.ball x₀ 1) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := (volume : Measure Pos)) (s := Metric.ball x₀ 1) Metric.isOpen_ball
      (bound := bd) ?_ ?_ ?_ ?_
    · intro x hx i hi
      have hiN : i ≤ N := by exact_mod_cast hi
      have hcont1 : Continuous (fun z : Pos =>
          iteratedFDeriv ℝ i (spatialDensity f t) (x - z)) :=
        (hρ.continuous_iteratedFDeriv (m := i) hi).comp
          (continuous_const.sub continuous_id)
      let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin i => Pos) Pos
      have hprod : AEStronglyMeasurable (fun z : Pos =>
          (iteratedFDeriv ℝ i (spatialDensity f t) (x - z), rieszKernel α z))
          (volume : Measure Pos) :=
        hcont1.aestronglyMeasurable.prodMk hKmeas.aestronglyMeasurable
      have hmeas2 : AEStronglyMeasurable (fun z : Pos =>
          (iteratedFDeriv ℝ i (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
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
        (iteratedFDeriv ℝ i (spatialDensity f t) (x - z)) (rieszKernel α z)
      calc ‖(iteratedFDeriv ℝ i (spatialDensity f t) (x - z)).smulRight
              (rieszKernel α z)‖
          = ‖iteratedFDeriv ℝ i (spatialDensity f t) (x - z)‖ * ‖rieszKernel α z‖ := hnorm
        _ ≤ (C i * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ := by
            exact mul_le_mul_of_nonneg_right (hC i (x - z)) (norm_nonneg _)
        _ ≤ (C i * (81 * (1 + ‖x₀ - z‖ ^ 2) ^ (-(4 : ℝ)))) * ‖rieszKernel α z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hfac (hC0 i)
        _ = bd i z := by dsimp [bd]; ring
    · intro i hi
      exact hbdint i
    · refine Filter.Eventually.of_forall fun z => ?_
      exact (hasFTaylorSeries_smul_const (α := α) (hρ := hρ) z).mono (Set.subset_univ _)
  have hfun : (fun x : Pos => ∫ z : Pos,
      spatialDensity f t (x - z) • rieszKernel α z) =
      fun x : Pos => rieszField α f t x := by
    funext x
    exact (rieszField_eq_conv t x).symm
  rw [hfun] at hFT
  exact hFT

lemma contDiff_rieszField_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    ContDiff ℝ (N : WithTop ℕ∞) (fun x : Pos => rieszField α f t x) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  have h := (hasFTaylorSeries_rieszField_ball_gen hα hf ht N x₀).contDiffOn
  exact h.contDiffAt (Metric.ball_mem_nhds x₀ zero_lt_one)

lemma iteratedFDeriv_rieszField_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (m : ℕ) (x : Pos) :
    iteratedFDeriv ℝ m (fun y : Pos => rieszField α f t y) x =
      rieszFieldIter α (spatialDensity f t) m x := by
  have h := hasFTaylorSeries_rieszField_ball_gen hα hf ht m x
  have hx : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
  have hcoef := h.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (le_rfl : (m : WithTop ℕ∞) ≤ (m : WithTop ℕ∞))
    Metric.isOpen_ball.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen m Metric.isOpen_ball hx] at hcoef
  exact hcoef.symm

lemma exists_rieszFieldIter_bound_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPath α T f)
    (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖iteratedFDeriv ℝ m (fun y : Pos => rieszField α f t y) x‖ ≤ K := by
  obtain ⟨C, hC0, hC⟩ := exists_spatialDensityIter_bound_gen hf m
  let Iα : ℝ := ∫ z in Metric.ball (0 : Pos) 1, ‖z‖ ^ (-α)
  let I₄ : ℝ := ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ))
  have hIα0 : 0 ≤ Iα := by
    refine integral_nonneg ?_
    intro z
    exact Real.rpow_nonneg (norm_nonneg _) _
  have hI40 : 0 ≤ I₄ := integral_nonneg fun w => by positivity
  let K : ℝ := C * (Iα + I₄)
  have hK0 : 0 ≤ K := mul_nonneg hC0 (add_nonneg hIα0 hI40)
  refine ⟨K, hK0, fun t ht x => ?_⟩
  rw [iteratedFDeriv_rieszField_gen hα hf ht m x]
  have hρcd : ContDiff ℝ (m : WithTop ℕ∞) (spatialDensity f t) :=
    contDiff_spatialDensity_gen hf ht m
  have hcont1 : Continuous (fun z : Pos => iteratedFDeriv ℝ m (spatialDensity f t) (x - z)) :=
    (hρcd.continuous_iteratedFDeriv le_rfl).comp (continuous_const.sub continuous_id)
  have hKmeas : Measurable (fun z : Pos => rieszKernel α z) := measurable_rieszKernel α
  have hmeas : AEStronglyMeasurable (fun z : Pos =>
      (iteratedFDeriv ℝ m (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
      (volume : Measure Pos) := by
    let L := ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin m => Pos) Pos
    have hprod : AEStronglyMeasurable (fun z : Pos =>
        (iteratedFDeriv ℝ m (spatialDensity f t) (x - z), rieszKernel α z))
        (volume : Measure Pos) :=
      hcont1.aestronglyMeasurable.prodMk hKmeas.aestronglyMeasurable
    have h := L.continuous₂.comp_aestronglyMeasurable hprod
    simpa [L, Function.uncurry, ContinuousMultilinearMap.smulRightL_apply] using h
  have hint : Integrable (fun z : Pos =>
      (iteratedFDeriv ℝ m (spatialDensity f t) (x - z)).smulRight (rieszKernel α z))
      (volume : Measure Pos) := by
    refine ((integrable_kernel_decay hα x).const_mul C).mono' hmeas ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [ContinuousMultilinearMap.norm_smulRight]
    have hb : ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ ≤
        C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) := by
      rw [iteratedFDeriv_spatialDensity_gen hf ht m (x - z)]
      exact hC t ht (x - z)
    calc ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ * ‖rieszKernel α z‖
        ≤ (C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by ring
  have hmain : ‖rieszFieldIter α (spatialDensity f t) m x‖ ≤
      ∫ z : Pos, C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by
    unfold rieszFieldIter
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono hint.norm ((integrable_kernel_decay hα x).const_mul C) ?_
    intro z
    dsimp only
    rw [ContinuousMultilinearMap.norm_smulRight]
    have hb : ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ ≤
        C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) := by
      rw [iteratedFDeriv_spatialDensity_gen hf ht m (x - z)]
      exact hC t ht (x - z)
    calc ‖iteratedFDeriv ℝ m (spatialDensity f t) (x - z)‖ * ‖rieszKernel α z‖
        ≤ (C * (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ))) * ‖rieszKernel α z‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := by ring
  calc ‖rieszFieldIter α (spatialDensity f t) m x‖
      ≤ ∫ z : Pos, C * ((1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖) := hmain
    _ = C * ∫ z : Pos, (1 + ‖x - z‖ ^ 2) ^ (-(4 : ℝ)) * ‖rieszKernel α z‖ :=
        integral_const_mul _ _
    _ ≤ C * (Iα + I₄) := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        have h := integral_kernel_decay_le hα x
        simpa [Iα, I₄] using h
    _ = K := rfl

end RieszChaos
