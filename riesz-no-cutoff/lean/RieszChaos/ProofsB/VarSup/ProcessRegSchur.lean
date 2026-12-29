module

public import RieszChaos.ProofsB.VarSup.ProcessFieldDifference
public import RieszChaos.ProofsB.VarSup.ProcessPowerSchur

@[expose] public section

open Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

/-- The regularized pulled-back kernel has uniform Schur bounds, and every
operator representing it has a uniformly bounded norm. -/
theorem varSup_reg_schur {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    let μ := vlasovMeasure f 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T,
      VarSupUniform μ (regularisedPulledBackKernel α χ R f Φ s) (ENNReal.ofReal C) ∧
      ∀ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
        RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f Φ s) A → ‖A‖ ≤ C := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨B, hB, hb⟩ := varSup_reg_field_bound hf hα hχ
  obtain ⟨M, hM, hbound⟩ := varSup_frame_uniform hf hΦ hα
  let Q := ENNReal.ofReal B * M
  have hQ : Q ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne
  let C := Q.toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal C = Q := ENNReal.ofReal_toReal hQ
  refine ⟨C, hC, fun R hR s hs => ?_⟩
  let K := regularisedPulledBackKernel α χ R f Φ s
  have hm : Measurable (Function.uncurry K) := pr_reg_pulled_measurable hf.toC2 hχ hR hΦ hs
  have hK : VarSupUniform μ K (ENNReal.ofReal C) := by
    rw [heq]
    exact hbound s hs B hB K hm (fun x y => hb R hR s hs (Φ s 0 x) (Φ s 0 y))
  refine ⟨hK, fun A hA => ?_⟩
  let c : ℝ≥0 := ⟨C, hC⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.ofReal_coe_nnreal.symm
  have hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ c := by
    rw [hc]
    exact Eventually.of_forall hK.row
  have hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ c := by
    rw [hc]
    exact Eventually.of_forall hK.col
  apply A.opNorm_le_bound hC
  intro g
  have hSchur : pr_schurLinear hm hrow hcol g = A g := by
    apply Lp.ext
    have hcoe : (pr_schurLinear hm hrow hcol g : Phase → ℝ) =ᵐ[μ] pr_schurFun K g :=
      MemLp.coeFn_toLp (pr_schurFun_memLp hm hrow hcol g)
    filter_upwards [hcoe, hA g] with x hx ha
    exact hx.trans ha.symm
  have hnorm := pr_schurLinear_bound hm hrow hcol g
  rw [hSchur] at hnorm
  change ‖A g‖ ≤ Real.sqrt (C*C) * ‖g‖ at hnorm
  rwa [← pow_two, Real.sqrt_sq hC] at hnorm

end RieszChaos.ProofsB
