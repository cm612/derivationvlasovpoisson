module

public import RieszChaos.Setting.Measures
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace RieszChaos.ProofsB

/-- A convolution against a phase-dependent linear form. -/
noncomputable def varSupConv (μ : Measure Phase) (W : Phase → Pos →L[ℝ] ℝ)
    (K : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y, W y (K (y.1 - x)) ∂μ

/-- The integral of the spatial derivative of the convolution integrand. -/
noncomputable def varSupConvD (μ : Measure Phase) (W : Phase → Pos →L[ℝ] ℝ)
    (J : Pos → Pos →L[ℝ] Pos) (x : Pos) : Pos →L[ℝ] ℝ :=
  ∫ y, -(W y ∘L J (y.1 - x)) ∂μ

/-- A smooth kernel with uniformly bounded derivative can be differentiated
under the convolution integral. The resulting derivative is continuous. -/
theorem varSup_smooth_conv {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : Phase → Pos →L[ℝ] ℝ} (hm : Measurable W)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ y, ‖W y‖ ≤ B)
    {K : Pos → Pos} (hc : ContDiff ℝ 1 K)
    {C : ℝ} (hC : 0 ≤ C) (hk : ∀ x, ‖fderiv ℝ K x‖ ≤ C)
    (hi : ∀ x : Pos, Integrable (fun y : Phase => ‖K (y.1 - x)‖) μ) :
    (∀ x, HasFDerivAt (varSupConv μ W K) (varSupConvD μ W (fderiv ℝ K) x) x) ∧
      Continuous (varSupConvD μ W (fderiv ℝ K)) := by
  let J := fderiv ℝ K
  let F (x : Pos) (y : Phase) := W y (K (y.1 - x))
  let G (x : Pos) (y : Phase) := -(W y ∘L J (y.1 - x))
  have hJ : Continuous J := hc.continuous_fderiv (by norm_num)
  have hF (x : Pos) : Measurable (F x) := by
    have hEval : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hEval.measurable.comp (hm.prodMk (hc.continuous.measurable.comp
      (measurable_fst.sub measurable_const)))
  have hG (x : Pos) : Measurable (G x) := by
    have hComp : Continuous (fun p : (Pos →L[ℝ] ℝ) × (Pos →L[ℝ] Pos) => -(p.1 ∘L p.2)) :=
      (continuous_fst.clm_comp continuous_snd).neg
    exact hComp.measurable.comp (hm.prodMk (hJ.measurable.comp
      (measurable_fst.sub measurable_const)))
  have hFint (x : Pos) : Integrable (F x) μ := by
    refine ((hi x).const_mul B).mono' (hF x).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    exact ((W y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hw y) (norm_nonneg _))
  have hGbound (x : Pos) (y : Phase) : ‖G x y‖ ≤ B * C := by
    dsimp only [G]
    rw [norm_neg]
    exact ((W y).opNorm_comp_le _).trans (mul_le_mul (hw y) (hk _) (norm_nonneg _) hB)
  have hderiv (x : Pos) (y : Phase) : HasFDerivAt (fun u => F u y) (G x y) x := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y.1
    have hK := ((hc.differentiable (by norm_num)) (y.1 - x)).hasFDerivAt
    have hcomp := (W y).hasFDerivAt.comp x (hK.comp x hsub)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id, F, G, J] using hcomp
  refine ⟨?_, ?_⟩
  · intro x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (F := F) (F' := G)
      (s := univ) (x₀ := x) (bound := fun _ => B * C) univ_mem
      (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
      (hFint x) (hG x).aestronglyMeasurable
      (ae_of_all _ fun y u _ => hGbound u y) (integrable_const _)
      (ae_of_all _ fun y u _ => hderiv u y)
  · exact continuous_of_dominated (F := G) (bound := fun _ => B * C)
      (fun x => (hG x).aestronglyMeasurable) (fun x => ae_of_all _ (hGbound x))
      (integrable_const _) (ae_of_all _ fun y =>
        (continuous_const.clm_comp (hJ.comp (continuous_const.sub continuous_id))).neg)

end RieszChaos.ProofsB
