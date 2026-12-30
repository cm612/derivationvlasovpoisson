module

public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.ProofsB.VarSup.Square

/-! # Joint integrability of time-dependent kernel pairings -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function
open scoped ENNReal

/-- An integrable Schur or Hilbert–Schmidt majorant controls the joint pairing in time and space. -/
theorem varSup_joint {μ : Measure Phase} [IsProbabilityMeasure μ] {Y : Type}
    [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (K : Y → Phase → Phase → ℝ)
    (hm : Measurable (fun p : Y × Phase × Phase => K p.1 p.2.1 p.2.2))
    (G : Phase → Phase → ℝ≥0∞) (hg : Measurable (uncurry G))
    (hle : ∀ x z, (∫⁻ s, ‖K s x z‖ₑ ∂ν) ≤ G x z)
    (hfin : ∀ᵐ p ∂μ.prod μ, G p.1 p.2 < ⊤)
    (hb : IsSchurKernel μ (fun x z => (G x z).toReal) ∨
      IsHilbertSchmidtKernel μ (fun x z => (G x z).toReal))
    (f g : Lp ℝ 2 μ) :
    Integrable (fun p : Y × Phase × Phase => K p.1 p.2.1 p.2.2 * f p.2.2 * g p.2.1)
      (ν.prod (μ.prod μ)) := by
  have hG : Integrable (fun p : Phase × Phase => (G p.1 p.2).toReal * f p.2 * g p.1) (μ.prod μ) := by
    rcases hb with hb | hb
    · exact Proofs.op_integrable_schur_mul hb.measurable hb.row hb.column f g
    · exact Proofs.op_integrable_kernel_mul hb f g
  have hmeas : AEStronglyMeasurable
      (fun p : Y × Phase × Phase => K p.1 p.2.1 p.2.2 * f p.2.2 * g p.2.1)
      (ν.prod (μ.prod μ)) :=
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd.comp_snd).mul
      (Lp.aestronglyMeasurable g).comp_fst.comp_snd
  refine ⟨hmeas, ?_⟩
  change (∫⁻ p : Y × Phase × Phase,
    ‖K p.1 p.2.1 p.2.2 * f p.2.2 * g p.2.1‖ₑ ∂ν.prod (μ.prod μ)) < ⊤
  rw [lintegral_prod_symm _ hmeas.eNorm]
  refine (lintegral_mono_ae ?_).trans_lt hG.hasFiniteIntegral
  filter_upwards [hfin] with p hp
  have ht : Measurable (fun s => ‖K s p.1 p.2‖ₑ) :=
    (hm.comp (measurable_id.prodMk (measurable_const (a := p)))).eNorm
  have he : ‖(G p.1 p.2).toReal‖ₑ = G p.1 p.2 := by
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp.ne]
  simp only [eNorm_mul, he]
  simp only [mul_assoc, lintegral_mul_const _ ht]
  exact mul_le_mul_left (hle p.1 p.2) _

end RieszChaos.ProofsB
