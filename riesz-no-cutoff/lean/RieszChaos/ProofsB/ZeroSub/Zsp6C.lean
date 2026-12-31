module

public import RieszChaos.ProofsB.ZeroSub.Zsp6B4
public import RieszChaos.Proofs.BeIdentityB
public import RieszChaos.ProofsB.ZeroSub.Zsp6Chain

/-! # zsp_6, part C: measurability, change of variables to the physical frame, and the chain rule
for the physical kernel. Everything is stated for generic kernels and flows, with the
inverse-flow identity and the measure-preservation as hypotheses. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Composition of a two-variable measurable kernel with a measurable map in both slots. -/
theorem zsp6_comp2_meas {K : Phase → Phase → ℝ} (hK : Measurable (fun p : Phase × Phase => K p.1 p.2))
    {Ψ : Phase → Phase} (hΨ : Measurable Ψ) :
    Measurable (fun p : Phase × Phase => K (Ψ p.1) (Ψ p.2)) :=
  hK.comp ((hΨ.comp measurable_fst).prodMk (hΨ.comp measurable_snd))

/-- Measurability of the two-variable linearised kernel from the measurability of the score and
of the field. -/
theorem zsp6_lin_meas {α : ℝ} {g : ℝ → Phase → ℝ} {t : ℝ}
    (hsc : Measurable (fun z : Phase => velocityScore g t z))
    (hfl : Measurable (fun x : Pos => rieszField α g t x)) :
    Measurable (fun p : Phase × Phase => linearisedKernel α g t p.1 p.2) := by
  unfold linearisedKernel linearisedForceKernel
  have h1 : Measurable (fun p : Phase × Phase => rieszKernel α (position p.1 - position p.2)) :=
    (pr_rieszKernel_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : Phase × Phase => rieszField α g t (position p.1)) :=
    hfl.comp (measurable_fst.comp measurable_fst)
  have h3 : Measurable (fun p : Phase × Phase => velocityScore g t p.1) := hsc.comp measurable_fst
  exact (continuous_inner.measurable).comp (h3.prodMk (h1.sub h2))

/-- Measurability of the two-variable regularised linearised kernel. -/
theorem zsp6_reglin_meas {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {g : ℝ → Phase → ℝ} {t : ℝ} (hsc : Measurable (fun z : Phase => velocityScore g t z))
    (hρ : Measurable (spatialDensity g t)) :
    Measurable (fun p : Phase × Phase => regularisedLinearisedKernel α χ R g t p.1 p.2) := by
  unfold regularisedLinearisedKernel regularisedForceKernel
  have hK := pr_regKernel_measurable (α := α) hχ hR
  have h1 : Measurable (fun p : Phase × Phase =>
      regularisedKernel α χ R (position p.1 - position p.2)) :=
    hK.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun p : Phase × Phase => regularisedRieszField α χ R g t (position p.1)) :=
    (zsp6_regField_meas hχ hR hρ).comp (measurable_fst.comp measurable_fst)
  have h3 : Measurable (fun p : Phase × Phase => velocityScore g t p.1) := hsc.comp measurable_fst
  exact (continuous_inner.measurable).comp (h3.prodMk (h1.sub h2))

/-- **Change of variables for the initial-time term.** Transport of the pair integrals of
`zspG` from the initial frame to the physical frame at time `s`. -/
theorem zsp6_G_transport {μs μ0 : Measure Phase} {Ψ Ψ' : Phase → Phase}
    (hmp : MeasurePreserving Ψ μs μ0) (hinv : ∀ u, Ψ' (Ψ u) = u)
    (Kl P0 : Phase → Phase → ℝ) (hKm : Measurable (fun p : Phase × Phase => Kl p.1 p.2))
    (hPm : Measurable (fun p : Phase × Phase => P0 p.1 p.2)) (hΨ' : Measurable Ψ')
    (x x' : Phase) :
    (∫ u, Kl (Ψ' u) (Ψ' (Ψ x)) * P0 u (Ψ x') ∂μ0)
      + (∫ u, Kl (Ψ' u) (Ψ' (Ψ x')) * P0 u (Ψ x) ∂μ0)
      - (Kl (Ψ' (Ψ x)) (Ψ' (Ψ x')) + Kl (Ψ' (Ψ x')) (Ψ' (Ψ x)))
    = (∫ v, Kl v x * P0 (Ψ v) (Ψ x') ∂μs) + (∫ v, Kl v x' * P0 (Ψ v) (Ψ x) ∂μs)
      - (Kl x x' + Kl x' x) := by
  have hG1 : Measurable (fun u => Kl (Ψ' u) x * P0 u (Ψ x')) :=
    (hKm.comp (hΨ'.prodMk measurable_const)).mul (hPm.comp (measurable_id.prodMk measurable_const))
  have hG2 : Measurable (fun u => Kl (Ψ' u) x' * P0 u (Ψ x)) :=
    (hKm.comp (hΨ'.prodMk measurable_const)).mul (hPm.comp (measurable_id.prodMk measurable_const))
  have e1 := bi_cov1 hmp hG1
  have e2 := bi_cov1 hmp hG2
  simp only [hinv] at e1 e2 ⊢
  rw [e1, e2]

/-- **Pairing transport.** The initial-frame pairing equals the physical pairing on the product
of the physical measure. -/
theorem zsp6_pair_transport {μs μ0 : Measure Phase} [SFinite μs] [SFinite μ0] {Ψ Ψ' : Phase → Phase}
    (hmp : MeasurePreserving Ψ μs μ0) (hinv : ∀ u, Ψ' (Ψ u) = u)
    (Lin P0 : Phase → Phase → ℝ) (hLm : Measurable (fun p : Phase × Phase => Lin p.1 p.2))
    (hPm : Measurable (fun p : Phase × Phase => P0 p.1 p.2)) (hΨ' : Measurable Ψ')
    (hint : Integrable (fun p : Phase × Phase => P0 p.1 p.2 * Lin (Ψ' p.1) (Ψ' p.2))
      (μ0.prod μ0)) :
    kernelPairing μ0 P0 (fun z z' => Lin (Ψ' z) (Ψ' z')) =
      ∫ p : Phase × Phase, P0 (Ψ p.1) (Ψ p.2) * Lin p.1 p.2 ∂(μs.prod μs) := by
  have hG : Measurable (fun q : Phase × Phase => P0 q.1 q.2 * Lin (Ψ' q.1) (Ψ' q.2)) :=
    hPm.mul (zsp6_comp2_meas hLm hΨ')
  have e := integral_prod (μ := μ0) (ν := μ0)
    (fun p : Phase × Phase => P0 p.1 p.2 * Lin (Ψ' p.1) (Ψ' p.2)) hint
  have e2 := bi_cov2 hmp hG
  simp only [Prod.map_fst, Prod.map_snd, hinv] at e2
  unfold kernelPairing
  rw [← e, e2]

end RieszChaos.ProofsB
