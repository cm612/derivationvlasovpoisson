module

public import RieszChaos.ProofsB.InfoGram.ShortFramePullback
public import RieszChaos.ProofsB.InfoGram.ParameterMassZero

/-! # Convert the parameter field derivative to the centred pulled-back kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

/-- A zero-mass density derivative paired with the velocity score
is precisely the centred linearized Vlasov operator on the
corresponding log score, in the fixed initial phase measure. -/
theorem infoGram_short_centered_parameter_row {T t : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0≤T) (ht : t∈softTimeInterval T) (g : Phase→ℝ) (z : Phase)
    (hg : Integrable g) (hzero : (∫ p,g p)=0)
    (hK : Integrable (fun p : Phase=>g p • rieszKernel 2 ((Φ t 0 z).1-p.1))) :
    (∫ p,pulledBackKernel 2 f Φ t z p * (g (Φ t 0 p)/f t (Φ t 0 p))
      ∂(vlasovMeasure f 0)) =
      inner ℝ (velocityScore f t (Φ t 0 z))
        (∫ p : Phase,g p • rieszKernel 2 ((Φ t 0 z).1-p.1)) := by
  let e := infoGram_shortFrameEquiv H hT ht
  let q₀ := Φ t 0 z
  let A := velocityScore f t q₀
  let K (p : Phase) := rieszKernel 2 (q₀.1-p.1)
  let E := rieszField 2 f t q₀.1
  let F (q : Phase) := linearisedKernel 2 f t q₀ q * (g q/f t q)
  have hm : MeasurePreserving e (vlasovMeasure f 0) (vlasovMeasure f t) :=
    H.pushes_measure t ht
  change (∫ p,F (e p) ∂(vlasovMeasure f 0)) = _
  rw [hm.integral_comp' F,ecm1_vlasov_integral hf ht]
  have he (p : Phase) : f t p • F p = inner ℝ A (g p • (K p-E)) := by
    have hpos := (SoftProfileCoulomb.positive_at hf ht p).ne'
    change f t p * (inner ℝ A (K p-E)*(g p/f t p)) = _
    rw [real_inner_smul_right]
    field_simp
  simp_rw [he]
  let L : Pos→L[ℝ]ℝ := innerSL ℝ A
  change (∫ p,L (g p • (K p-E))) = L (∫ p,g p • K p)
  have hi : Integrable (fun p=>g p • (K p-E)) := by
    simp_rw [smul_sub]
    exact hK.sub (hg.smul_const E)
  rw [L.integral_comp_comm hi]
  simp_rw [smul_sub]
  rw [integral_sub hK (hg.smul_const E),integral_smul_const,hzero,zero_smul,sub_zero]

end RieszChaos.ProofsB
