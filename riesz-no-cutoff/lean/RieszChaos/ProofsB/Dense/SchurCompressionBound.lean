module

public import RieszChaos.ProofsB.Dense.IntegratedSchur
public import RieszChaos.ProofsB.Dense.CutoffCompression

/-! # A two-sided Schur error gives the compressed operator budget -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- The Schur operator exists with its sharp common row/column bound. -/
theorem dense_schur_op_bound {E : Type*} [MeasurableSpace E] (μ : Measure E) [SFinite μ]
    {K : E→E→ℝ} (hm : Measurable (Function.uncurry K)) {C : ℝ} (hC : 0≤C)
    (hr : ∀ᵐ x ∂μ,(∫⁻ y,‖K x y‖ₑ ∂μ)≤ENNReal.ofReal C)
    (hc : ∀ᵐ y ∂μ,(∫⁻ x,‖K x y‖ₑ ∂μ)≤ENNReal.ofReal C) :
    ∃ S : Lp ℝ 2 μ→L[ℝ] Lp ℝ 2 μ, ‖S‖≤C ∧
      ∀ f : Lp ℝ 2 μ,∀ᵐ x ∂μ,(S f : E→ℝ) x=∫ y,K x y*(f : E→ℝ) y ∂μ := by
  let C' : NNReal := ⟨C,hC⟩
  have he : (C' : ℝ≥0∞)=ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC).symm
  rw [← he] at hr hc
  let S := RieszChaos.Proofs.pr_schurOp hm hr hc
  refine ⟨S,?_ ,fun f=>?_⟩
  · have H := LinearMap.mkContinuous_norm_le
      (RieszChaos.Proofs.pr_schurLinear hm hr hc)
      (Real.sqrt_nonneg ((C':ℝ)*C')) (fun f=>RieszChaos.Proofs.pr_schurLinear_bound hm hr hc f)
    change ‖S‖≤Real.sqrt (C*C) at H
    simpa only [← sq,Real.sqrt_sq hC] using H
  · exact MemLp.coeFn_toLp (RieszChaos.Proofs.pr_schurFun_memLp hm hr hc f)

/-- A time-integrated core with instantaneous Schur size (O(d))
has operator error (O(td)), before applying the finite-grid bound. -/
theorem dense_integrated_schur_operator {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (K : ℝ→E→E→ℝ)
    (hm : Measurable (fun p : ℝ×(E×E)=>K p.1 p.2.1 p.2.2))
    {t C : ℝ} (ht : 0≤t) (hC : 0≤C)
    (hrow : ∀ s∈Set.Ioc (0:ℝ) t,∀ x,(∫⁻ y,‖K s x y‖ₑ ∂μ)≤ENNReal.ofReal C)
    (hcol : ∀ s∈Set.Ioc (0:ℝ) t,∀ y,(∫⁻ x,‖K s x y‖ₑ ∂μ)≤ENNReal.ofReal C) :
    ∃ S : Lp ℝ 2 μ→L[ℝ] Lp ℝ 2 μ, ‖S‖≤C*t ∧
      ∀ f : Lp ℝ 2 μ,∀ᵐ x ∂μ,(S f : E→ℝ) x=∫ y,
        (∫ s in (0:ℝ)..t,K s x y)*(f : E→ℝ) y ∂μ := by
  obtain ⟨hQ,hr,hc⟩ := dense_integrated_schur μ K hm ht hrow hcol
  refine dense_schur_op_bound μ hQ (mul_nonneg hC ht) ?_ ?_
  · exact Filter.Eventually.of_forall fun x=>(hr x).trans_eq (ENNReal.ofReal_mul hC).symm
  · exact Filter.Eventually.of_forall fun y=>(hc y).trans_eq (ENNReal.ofReal_mul hC).symm

end RieszChaos.ProofsB
