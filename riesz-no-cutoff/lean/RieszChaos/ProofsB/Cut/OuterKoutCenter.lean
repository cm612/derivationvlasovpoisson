module

public import RieszChaos.ProofsB.Cut.OuterAnnulusTarget
public import RieszChaos.ProofsB.VarSup.ProcessOuter
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

theorem cut_outer_kout_center {α s b : ℝ} {f : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hα : IsRieszExponent α) (hb : 0 < b) :
    let μ := vlasovMeasure f s
    let K := ind_kout α f b s
    let B := b^(-α)
    Measurable (Function.uncurry K) ∧ (∀ x z, ‖K x z‖ ≤ B+B) ∧
      (∀ x, Integrable (K x) μ ∧ (∫ z, K x z ∂μ) = 0) := by
  intro μ K B
  let F (x z : Phase) := ind_Kout α b (position x-position z)
  have hF (x z : Phase) : ‖F x z‖ ≤ B := by
    unfold F ind_Kout ind_Kin
    split_ifs with hz
    · rw [sub_self, norm_zero]
      exact Real.rpow_nonneg hb.le _
    · rw [sub_zero, norm_rieszKernel α (norm_pos_iff.mp (hb.trans (lt_of_not_ge hz)))]
      exact Real.rpow_le_rpow_of_nonpos hb (le_of_not_ge hz) (by linarith [hα.one_lt])
  have hFi (x : Phase) : Integrable (F x) μ := by
    have hm : Measurable (F x) :=
      (inddb_Kout_meas α b).comp (measurable_const.sub measurable_fst)
    exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ (hF x))
  have hKmeas : Measurable (Function.uncurry K) := inddb_ind_kout_meas α b
  have hK (x z : Phase) : ‖K x z‖ ≤ B + B := by
    have havg : ‖∫ w, F x w ∂μ‖ ≤ B := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := integral_mono (hFi x).norm (integrable_const B) (hF x)
      simpa only [integral_const, probReal_univ, one_smul] using hle
    exact (norm_sub_le (F x z) (∫ w, F x w ∂μ)).trans (add_le_add (hF x z) havg)
  refine ⟨hKmeas,hK,fun x => ⟨(hFi x).sub (integrable_const (∫ w, F x w ∂μ)),?_⟩⟩
  change (∫ z, F x z - (∫ w, F x w ∂μ) ∂μ) = 0
  rw [integral_sub (hFi x) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

theorem cut_outer_kout_pairing {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → Pos} {B : ℝ} (hm : Measurable (Function.uncurry K))
    (hb : ∀ x z, ‖K x z‖ ≤ B) (hk : ∀ x, Integrable (K x) μ ∧ (∫ z, K x z ∂μ) = 0)
    (G : Phase → Phase → Pos →L[ℝ] ℝ) :
    (∀ z, Integrable (fun x => ‖K x z‖) μ) ∧
    ∀ x y, (∫ z, G x y (K x z) ∂μ) = 0 := by
  constructor
  · intro z
    refine Integrable.of_bound hm.of_uncurry_right.norm.aestronglyMeasurable B
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hb x z
  · intro x y
    rw [(G x y).integral_comp_comm (hk x).1,(hk x).2,map_zero]

end RieszChaos.ProofsB
