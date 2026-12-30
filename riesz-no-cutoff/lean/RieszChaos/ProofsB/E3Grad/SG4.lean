module

public import RieszChaos.ProofsB.E3Grad.SG3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma lintegral_sq_le_of_kernelHSNorm_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hK : IsHilbertSchmidtKernel μ K) (hbound : kernelHSNorm μ K ≤ C) :
    (∫⁻ p : Phase × Phase, ENNReal.ofReal ((K p.1 p.2) ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal (C ^ 2) := by
  have hint : Integrable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ) := by
    have h := hK.integrable_sq
    -- h : Integrable (fun p => ‖Function.uncurry K p‖ ^ 2) (μ.prod μ)
    simpa [Function.uncurry, Real.norm_eq_abs, sq_abs] using h
  have hlin : (∫⁻ p : Phase × Phase, ENNReal.ofReal ((K p.1 p.2) ^ 2) ∂(μ.prod μ)) =
      ENNReal.ofReal (∫ p : Phase × Phase, (K p.1 p.2) ^ 2 ∂(μ.prod μ)) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun p => sq_nonneg (K p.1 p.2))).symm
  rw [hlin]
  have hsq : kernelHSNormSq μ K = ∫ p : Phase × Phase, (K p.1 p.2) ^ 2 ∂(μ.prod μ) := rfl
  have hnormSq : kernelHSNorm μ K ^ 2 = kernelHSNormSq μ K := kernelHSNorm_sq μ K
  have hle : kernelHSNormSq μ K ≤ C ^ 2 := by
    rw [← hnormSq]
    exact pow_le_pow_left₀ (kernelHSNorm_nonneg μ K) hbound 2
  rw [← hsq]
  exact ENNReal.ofReal_le_ofReal hle

set_option maxHeartbeats 790000 in
lemma rawGradShell_timeIntegral_aemeasurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) (a : ℝ) :
    AEMeasurable (fun p : Phase × Phase =>
      ∫ v in a0..b0, rawGradShell χ d f Φ a v p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  set μ : Measure Phase := vlasovMeasure f 0 with hμ
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  set ν : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hν
  have hmeas_clamp := rawGradShell_clamped_measurable hb hΦ (d := d) hd
    (a := a) ha0 hab hbT
  have hmeas_g : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      rawGradShell χ d f Φ a (kpProj a0 b0 q.1) q.2.1 q.2.2) (ν.prod ρ) :=
    hmeas_clamp.aestronglyMeasurable
  have hae_time : ∀ᵐ q : ℝ × (Phase × Phase) ∂(ν.prod ρ), q.1 ∈ Set.Icc a0 b0 := by
    have hsm : MeasurableSet {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc a0 b0} :=
      measurableSet_Icc.preimage measurable_fst
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hsm).2 ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0)
      measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le hab] at hs
    exact ae_of_all _ fun _ => ⟨le_of_lt hs.1, hs.2⟩
  have hmeas_unclamped : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      rawGradShell χ d f Φ a q.1 q.2.1 q.2.2) (ν.prod ρ) := by
    refine hmeas_g.congr ?_
    filter_upwards [hae_time] with q hq
    simp [kpProj_of_mem hq]
  -- swap the two variables
  have hswap : AEStronglyMeasurable (fun pv : (Phase × Phase) × ℝ =>
      rawGradShell χ d f Φ a pv.2 pv.1.1 pv.1.2) (ρ.prod ν) := by
    have hcomp := hmeas_unclamped.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := ρ) (ν := ν))
    simpa [Function.comp_def] using hcomp
  have hint_meas := hswap.integral_prod_right'
  have hνeq : ν = volume.restrict (Set.Ioc a0 b0) := by
    rw [hν, Set.uIoc_of_le hab]
  have hint_meas' : AEStronglyMeasurable (fun p : Phase × Phase =>
      ∫ v in a0..b0, rawGradShell χ d f Φ a v p.1 p.2) ρ := by
    refine hint_meas.congr (Filter.Eventually.of_forall fun p => ?_)
    change (∫ y : ℝ, rawGradShell χ d f Φ a y p.1 p.2 ∂ν) =
      ∫ v in a0..b0, rawGradShell χ d f Φ a v p.1 p.2
    rw [intervalIntegral.integral_of_le hab, ← hνeq]
  exact hint_meas'.aemeasurable
