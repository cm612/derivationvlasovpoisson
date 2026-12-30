module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import RieszChaos.ProofsB.VarSup.ProcessPhysData
public import RieszChaos.ProofsB.VarSup.Uniform

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem varSup_comp_integral_cont {μ : Measure Phase} {I : Set ℝ}
    {F : ℝ → Phase → ℝ} {q : Phase → ℝ} {C : ℝ}
    (hq : Integrable q μ) (hm : ∀ t ∈ I, Measurable (F t))
    (hb : ∀ t ∈ I, ∀ w, ‖F t w‖ ≤ C)
    (hc : ∀ w, ContinuousOn (fun t => F t w) I) :
    ContinuousOn (fun t => ∫ w, F t w * q w ∂μ) I := by
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun w => C * ‖q w‖)
  · exact eventually_mem_nhdsWithin.mono fun u hu =>
      (hm u hu).aestronglyMeasurable.mul hq.aestronglyMeasurable
  · exact eventually_mem_nhdsWithin.mono fun u hu => ae_of_all _ fun w => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb u hu w) (norm_nonneg _)
  · exact hq.norm.const_mul C
  · exact ae_of_all _ fun w => (hc w t ht).mul tendsto_const_nhds

private theorem varSup_comp_integral_meas {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q)) :
    Measurable (Function.uncurry (kernelComposition μ P Q)) := by
  have hm : Measurable
      (fun p : (Phase × Phase) × Phase => P p.1.1 p.2 * Q p.2 p.1.2) :=
    (hP.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hQ.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R s t : ℝ} {M : ℝ≥0∞}

/-- The quadratic composition is pointwise continuous in the terminal time. -/
theorem varSup_process_comp_cont (_hf : BaseProfile α T f)
    (D : RegularisedBackwardData α T f χ R)
    (hs : s ∈ profileTimeInterval T)
    (hQ : VarSupUniform (vlasovMeasure f s)
      (fun x y => regularisedLinearisedKernel α χ R f s x y - linearisedKernel α f s x y) M)
    (x y : Phase) :
    ContinuousOn (fun t => backwardQuadraticKernel D s t x y) (profileTimeInterval T) := by
  let Q (v w : Phase) := regularisedLinearisedKernel α χ R f s v w -
    linearisedKernel α f s v w
  let P := backwardPhysicalKernel D s
  change VarSupUniform (vlasovMeasure f s) Q M at hQ
  have hQi (w : Phase) : Integrable (fun v => Q v w) (vlasovMeasure f s) :=
    ⟨hQ.meas.of_uncurry_right.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ((hQ.col w).trans_lt hQ.fin)⟩
  obtain ⟨C, _, hb⟩ := D.bounded
  have hPmeas (t : ℝ) (ht : t ∈ profileTimeInterval T) :
      Measurable (Function.uncurry (P t)) := varSup_process_p_meas D hs ht
  have hPb (t : ℝ) (ht : t ∈ profileTimeInterval T) (v w : Phase) : ‖P t v w‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact hb s hs t ht _ _
  have hPc (v w : Phase) : ContinuousOn (fun t => P t v w) (profileTimeInterval T) := by
    let pair (t : ℝ) := ((s, t), (D.base.Φ 0 s v, D.base.Φ 0 s w))
    have hc : Continuous pair :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    exact D.joint_continuous.comp hc.continuousOn (fun t ht => ⟨⟨hs, ht⟩, mem_univ _⟩)
  have hleft := varSup_comp_integral_cont (F := fun t w => P t x w) (hQi y)
    (fun t ht => (hPmeas t ht).of_uncurry_left) (fun t ht w => hPb t ht x w) (hPc x)
  have hright := varSup_comp_integral_cont (F := fun t w => P t w y) (hQi x)
    (fun t ht => (hPmeas t ht).of_uncurry_right) (fun t ht w => hPb t ht w y)
    (fun w => hPc w y)
  change ContinuousOn (fun t => (∫ w, P t x w * Q w y ∂vlasovMeasure f s) +
    ∫ w, Q w x * P t w y ∂vlasovMeasure f s) (profileTimeInterval T)
  refine (hleft.add hright).congr (fun t _ => ?_)
  change (∫ w, P t x w * Q w y ∂vlasovMeasure f s) +
    (∫ w, Q w x * P t w y ∂vlasovMeasure f s) =
    (∫ w, P t x w * Q w y ∂vlasovMeasure f s) +
    (∫ w, P t w y * Q w x ∂vlasovMeasure f s)
  simp only [mul_comm (Q _ x)]

/-- The quadratic composition is jointly measurable in the two phase variables. -/
theorem varSup_process_comp_meas (hf : BaseProfile α T f)
    (D : RegularisedBackwardData α T f χ R)
    (hs : s ∈ profileTimeInterval T)
    (hQ : VarSupUniform (vlasovMeasure f s)
      (fun x y => regularisedLinearisedKernel α χ R f s x y - linearisedKernel α f s x y) M)
    (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (backwardQuadraticKernel D s t)) := by
  let : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.isProbabilityMeasure_vlasovMeasure D.base.frame hs
  have hp := varSup_process_p_meas D hs ht
  exact (varSup_comp_integral_meas (μ := vlasovMeasure f s) hp hQ.meas).add
    (varSup_comp_integral_meas (μ := vlasovMeasure f s) hQ.flip.meas hp)

end RieszChaos.ProofsB
