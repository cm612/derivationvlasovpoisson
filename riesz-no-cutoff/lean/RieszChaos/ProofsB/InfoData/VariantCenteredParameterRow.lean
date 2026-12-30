module
public import RieszChaos.ProofsB.InfoData.VariantCentring

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace

theorem w1_variant_centered_parameter_row {α ρ t : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hm : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hemb : MeasurableEmbedding (Φ t 0)) (hp : ∀ z,0<f t z) (hfm : Measurable (f t)) (g : Phase→ℝ) (z : Phase)
    (hg : Integrable g) (hzero : (∫ p,g p)=0)
    (hK : Integrable (fun p : Phase=>g p • variantKernel α ρ χ ((Φ t 0 z).1-p.1))) :
    (∫ p,w1VariantPulledKernel α ρ χ f Φ t z p * (g (Φ t 0 p)/f t (Φ t 0 p))
      ∂(vlasovMeasure f 0)) =
      inner ℝ (velocityScore f t (Φ t 0 z))
        (∫ p : Phase,g p • variantKernel α ρ χ ((Φ t 0 z).1-p.1)) := by
  let q₀ := Φ t 0 z
  let A := velocityScore f t q₀
  let K (p : Phase) := variantKernel α ρ χ (q₀.1-p.1)
  let E := variantRieszField α ρ χ f t q₀.1
  let F (q : Phase) := w1VariantLinearisedKernel α ρ χ f t q₀ q * (g q/f t q)
  change (∫ p,F (Φ t 0 p) ∂(vlasovMeasure f 0)) = _
  rw [hm.integral_comp hemb F,w1_variant_vlasov_integral (fun z=>(hp z).le) hfm]
  have he (p : Phase) : f t p • F p = inner ℝ A (g p • (K p-E)) := by
    have hpos := (hp p).ne'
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
