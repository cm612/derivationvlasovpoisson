module

public import RieszChaos.ProofsB.VarSup.ProcessRegSchur
public import RieszChaos.Proofs.BackwardPairing

/-! # Uniform physical bounds on the generator difference (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

private theorem varSup_q_domination {β : ℝ} (hf : BaseProfile α T f)
    (hβ : IsRieszExponent β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ [IsProbabilityMeasure (vlasovMeasure f s)],
      ∀ (K : Phase → Phase → ℝ), Measurable (Function.uncurry K) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ x y : Phase, |K x y| ≤ A * (1 + ‖rieszKernel β (x.1 - y.1)‖)) →
      VarSupUniform (vlasovMeasure f s) K (ENNReal.ofReal (A * C)) := by
  obtain ⟨M, hM, hrow⟩ := varSup_aux_row hf hβ
  refine ⟨1 + M, by positivity, ?_⟩
  intro s hs hprob K hm A hA hb
  let μ := vlasovMeasure f s
  have hbound (x : Phase) :
      (∫⁻ y : Phase, ENNReal.ofReal (A * (1 + ‖rieszKernel β (y.1 - x.1)‖)) ∂μ) ≤
        ENNReal.ofReal (A * (1 + M)) := by
    obtain ⟨hi, hle⟩ := hrow s hs x.1
    have hg : Integrable (fun y : Phase => A * (1 + ‖rieszKernel β (y.1 - x.1)‖)) μ :=
      ((integrable_const (1 : ℝ)).add hi).const_mul A
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun y => by positivity),
      integral_const_mul, integral_add (integrable_const _) hi, integral_const, probReal_univ,
      one_smul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add_right hle _) hA)
  refine ⟨hm, ENNReal.ofReal_lt_top, ?_, ?_⟩
  · intro x
    refine (lintegral_mono (fun y => ?_)).trans (hbound x)
    rw [Real.eNorm_eq_ofReal_abs, be_K_norm_comm β y.1 x.1]
    exact ENNReal.ofReal_le_ofReal (hb x y)
  · intro y
    refine (lintegral_mono (fun x => ?_)).trans (hbound y)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hb x y)

/-- The loss from removing the cutoff has small physical Schur bounds and
remains separately centered under the instantaneous product measure. -/
theorem varSup_process_q_small (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {β : ℝ} (hβ : IsRieszExponent β) (hab : α < β)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T,
      let Q := fun x y => regularisedLinearisedKernel α χ R f s x y -
        linearisedKernel α f s x y
      VarSupUniform (vlasovMeasure f s) Q (ENNReal.ofReal (M * (2 * R) ^ (β - α))) ∧
        IsSeparatelyCentred (vlasovMeasure f s) Q := by
  obtain ⟨C, hC, hc⟩ := varSup_q_domination hf hβ
  obtain ⟨B, hB, hb⟩ := varSup_force_diff hf hα hβ hab hχ
  obtain ⟨Ca, hCa, hca⟩ := varSup_q_domination hf hα
  obtain ⟨U, hU, hu⟩ := pr_score_bound hf.toC2
  obtain ⟨E, hE, he⟩ := pr_field_bounded hf.toC2
  refine ⟨B * C, mul_nonneg hB hC, ?_⟩
  intro R hR s hs Q
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs
  let L := linearisedKernel α f s
  let J := regularisedLinearisedKernel α χ R f s
  let d := (2 * R) ^ (β - α)
  have hd : 0 ≤ d := Real.rpow_nonneg (by positivity) _
  have hmL : Measurable (Function.uncurry L) := pr_linK_measurable hf.toC2 hs
  have hmJ : Measurable (Function.uncurry J) := bp_regLin_measurable hf hχ hR hs
  have hq : VarSupUniform μ Q (ENNReal.ofReal (B * d * C)) :=
    hc s hs Q (hmJ.sub hmL) (B * d) (mul_nonneg hB hd) (fun x y => by
      change |J x y - L x y| ≤ _
      rw [abs_sub_comm]
      exact hb R hR s hs x y)
  have hl : VarSupUniform μ L (ENNReal.ofReal (U * (1 + E) * Ca)) := by
    apply hca s hs L hmL _ (by positivity)
    intro x y
    rw [← Real.norm_eq_abs]
    refine (pr_linK_norm_le (hu s hs) (he s hs) x y).trans ?_
    let w := ‖rieszKernel α (x.1 - y.1)‖
    change U * (w + E) ≤ U * (1 + E) * (1 + w)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hE (norm_nonneg (rieszKernel α (x.1-y.1)))]) hU
  have hj : VarSupUniform μ J (ENNReal.ofReal (B * d * C) +
      ENNReal.ofReal (U * (1 + E) * Ca)) := by
    have h := hq.add hl
    have eq : (fun x y => Q x y + L x y) = J := by
      funext x y
      change J x y - L x y + L x y = J x y
      exact sub_add_cancel _ _
    rwa [eq] at h
  have hLc := linearisedKernel_separatelyCentred_proof hf.toC2 hα hs
  have hJc := regularisedLinearisedKernel_separatelyCentred_proof hf.toC2 hα hχ hR hs
  refine ⟨by simpa only [d, mul_right_comm B _ C] using hq, ?_⟩
  constructor
  · intro x
    have hiJ : Integrable (J x) μ :=
      ⟨hj.meas.of_uncurry_left.aestronglyMeasurable, (hj.row x).trans_lt hj.fin⟩
    have hiL : Integrable (L x) μ :=
      ⟨hl.meas.of_uncurry_left.aestronglyMeasurable, (hl.row x).trans_lt hl.fin⟩
    change (∫ y, J x y - L x y ∂μ) = 0
    rw [integral_sub hiJ hiL, hJc.1 x, hLc.1 x, sub_self]
  · intro y
    have hiJ : Integrable (fun x => J x y) μ :=
      ⟨hj.meas.of_uncurry_right.aestronglyMeasurable, (hj.col y).trans_lt hj.fin⟩
    have hiL : Integrable (fun x => L x y) μ :=
      ⟨hl.meas.of_uncurry_right.aestronglyMeasurable, (hl.col y).trans_lt hl.fin⟩
    change (∫ x, J x y - L x y ∂μ) = 0
    rw [integral_sub hiJ hiL, hJc.2 y, hLc.2 y, sub_self]

end RieszChaos.ProofsB
