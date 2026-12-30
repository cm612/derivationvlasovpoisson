module

public import RieszChaos.ProofsB.Dense.CutoffRows
public import RieszChaos.Proofs.SchurOperator

/-! # The actual linearised cutoff difference has operator norm O(d) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- In the physical frame both Schur integrals are (O(d)), including
the difference of the centring fields. -/
theorem dense_cutoff_physical_schur {T : ℝ} {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s d F B : ℝ} (hs : s∈softTimeInterval T)
    (hd : 0<d) (hF : 0≤F) (hB : 0≤B)
    (hρ : ∀ x, |spatialDensity f s x|≤F) (hψ : ∀ p,‖velocityScore f s p‖≤B)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    let A (p q : Phase) := linearisedKernel 2 f s p q-regularisedLinearisedKernel 2 χ d f s p q
    let M := ENNReal.ofReal (2*B*F*tailBallR d)
    (∀ p,∫⁻ q,ENNReal.ofReal |A p q| ∂(vlasovMeasure f s) ≤ M) ∧
      (∀ q,∫⁻ p,ENNReal.ofReal |A p q| ∂(vlasovMeasure f s) ≤ M) := by
  let A (p q : Phase) := linearisedKernel 2 f s p q-regularisedLinearisedKernel 2 χ d f s p q
  let S (p q : Phase) := ENNReal.ofReal
    ‖rieszKernel 2 (p.1-q.1)-regularisedKernel 2 χ d (p.1-q.1)‖
  let C := F*tailBallR d
  have hC : 0≤C := mul_nonneg hF (tailBallR_nonneg _)
  have hpt (p q : Phase) : ENNReal.ofReal |A p q| ≤
      ENNReal.ofReal B*(S p q+ENNReal.ofReal C) := by
    have H := abs_linearisedKernel_sub_le hχ hf hs hd hF hρ hB hψ p q
    apply (ENNReal.ofReal_le_ofReal H).trans_eq
    rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_add (norm_nonneg _) hC]
    rfl
  have hSm : Measurable (Function.uncurry S) := by
    have hK := RieszChaos.Proofs.pr_rieszKernel_measurable 2
    have hK' := (continuous_regularisedKernel_two hχ hd).measurable
    exact (ENNReal.measurable_ofReal.comp ((hK.sub hK').norm)).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hc (g : Phase→ℝ≥0∞) (hg : Measurable g)
      (h : (∫⁻ p,g p ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal C) :
      (∫⁻ p,ENNReal.ofReal B*(g p+ENNReal.ofReal C) ∂(vlasovMeasure f s)) ≤
        ENNReal.ofReal (2*B*F*tailBallR d) := by
    have hm : Measurable (fun p=>g p+ENNReal.ofReal C) := hg.add measurable_const
    rw [lintegral_const_mul _ hm,lintegral_add_left hg,
      lintegral_const,measure_univ,mul_one]
    exact (mul_le_mul' le_rfl (add_le_add h le_rfl)).trans_eq (by
      rw [← ENNReal.ofReal_add hC hC,← ENNReal.ofReal_mul hB]
      congr 1
      dsimp [C]
      ring)
  change (∀ p, (∫⁻ q,ENNReal.ofReal |A p q| ∂(vlasovMeasure f s)) ≤ _) ∧
    (∀ q, (∫⁻ p,ENNReal.ofReal |A p q| ∂(vlasovMeasure f s)) ≤ _)
  constructor
  · intro p
    have hm : Measurable (S p) := by
      change Measurable (Function.uncurry S ∘ (fun q : Phase=>(p,q)))
      exact hSm.comp (measurable_const.prodMk measurable_id)
    have hrow : (∫⁻ q,S p q ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal C :=
      dense_cutoff_force_row hf hχ hs hd hF hρ p.1
    exact (lintegral_mono (μ:=vlasovMeasure f s) (hpt p)).trans (hc (S p) hm hrow)
  · intro q
    have hm : Measurable (fun p=>S p q) := by
      change Measurable (Function.uncurry S ∘ (fun p : Phase=>(p,q)))
      exact hSm.comp (measurable_id.prodMk measurable_const)
    have hcol : (∫⁻ p,S p q ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal C :=
      dense_cutoff_force_col hf hχ hs hd hF hρ q.1
    exact (lintegral_mono (μ:=vlasovMeasure f s) (fun p=>hpt p q)).trans (hc (fun p=>S p q) hm hcol)

end RieszChaos.ProofsB
