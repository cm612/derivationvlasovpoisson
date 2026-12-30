module

public import RieszChaos.ProofsB.VarSup.OverlapData
public import RieszChaos.ProofsB.VarSup.LikelihoodLaw
public import RieszChaos.Setting.Linearised

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Weighting on the reference space and integrating after transport
agrees with integration against the transported law. -/
theorem varSup_overlap_density {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : Ω → ℝ} (hL : Measurable L) (hl : ∀ z, 0 < L z)
    {Y : Ω → Z} (hY : Measurable Y)
    (h : (μ.withDensity (fun z => ENNReal.ofReal (L z))).map Y = ν)
    {g : Z → ℝ} (hg : Integrable g ν) :
    Integrable (fun z => L z * g (Y z)) μ ∧
      (∫ z, L z * g (Y z) ∂μ) = ∫ y, g y ∂ν := by
  let ρ := μ.withDensity (fun z => ENNReal.ofReal (L z))
  have hmap : ρ.map Y = ν := h
  have hi : Integrable g (ρ.map Y) := hmap.symm ▸ hg
  have hcomp := hi.comp_measurable hY
  have hDm : AEMeasurable (fun z => ENNReal.ofReal (L z)) μ :=
    (ENNReal.measurable_ofReal.comp hL).aemeasurable
  have hfin : ∀ᵐ z ∂μ, ENNReal.ofReal (L z) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hEq (z : Ω) : (ENNReal.ofReal (L z)).toReal • g (Y z) = L z * g (Y z) := by
    rw [ENNReal.toReal_ofReal (hl z).le, smul_eq_mul]
  have hweight := (integrable_withDensity_iff_integrable_smul₀' hDm hfin).mp hcomp
  constructor
  · exact hweight.congr (Eventually.of_forall hEq)
  · calc
      (∫ z, L z * g (Y z) ∂μ) = ∫ z, (ENNReal.ofReal (L z)).toReal • g (Y z) ∂μ :=
        (integral_congr_ae (Eventually.of_forall hEq)).symm
      _ = ∫ z, g (Y z) ∂ρ :=
        (integral_withDensity_eq_integral_toReal_smul₀ hDm hfin (g ∘ Y)).symm
      _ = ∫ y, g y ∂ν := by
        rw [← integral_map hY.aemeasurable hi.aestronglyMeasurable, hmap]

/-- The reference likelihood along the particle flow transports integrable
observables to the time-dependent product law. -/
theorem varSup_overlap_weighted {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw f r N)]
    {g : Config N → ℝ} (hg : Integrable g (productLaw f r N)) :
    let μ := initialProductLaw (f 0) N
    Integrable (fun z => varSupOverlapWeight f S r z * g (S r z)) μ ∧
      (∫ z, varSupOverlapWeight f S r z * g (S r z) ∂μ) = ∫ y, g y ∂productLaw f r N := by
  let _ : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    isProbabilityMeasure_initialProductLaw (isProbabilityMeasure_vlasovMeasure_zero hf)
  exact varSup_overlap_density (varSup_weight_measurable hf hS hr) (fun _ => Real.exp_pos _)
    (hS.measurable r) (varSup_likelihood_law hf hS hr) hg

end RieszChaos.ProofsB
