module

public import RieszChaos.ProofsB.Cut.SwcFreeze
public import RieszChaos.ProofsB.S11.Fields.SoftSupport

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Finset S11
open scoped ENNReal BigOperators

set_option maxHeartbeats 500000 in
/-- Insert the fixed-mark force budget into an actual configuration integral
on the profile law. The weight depends only on the source and partner, so
this applies to the switch velocity derivative with a velocity cutoff. -/
theorem cut_swc_soft_product {α T d : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα : IsRieszExponent α) (hd : 0 ≤ d)
    (hdhalf : d < 1 / 2) (hαd : α ≤ 2 - d)
    (hf : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (N : ℕ), 1 ≤ N →
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      ∀ G : Phase × Phase → ℝ≥0∞, Measurable G →
      let ρ := productLaw f s N
      (∫⁻ Z : Config N, G (Z i, Z k) * ENNReal.ofReal ‖predictionDeltaNoJ α f s N j Z i‖ ∂ρ) ≤
        (∫⁻ Z : Config N, G (Z i, Z k) * ENNReal.ofReal
          (C * (N : ℝ) ^ (-(1 + d) / 3) +
            ‖rieszKernel α (position (Z i) - position (Z k))‖ / (N : ℝ)) ∂ρ) := by
  classical
  obtain ⟨C, hC, hcond⟩ := cut_swc_frozen_profile_mean hα hd hdhalf hαd hf hframe
  obtain ⟨L, hL, hkn⟩ := inddb_mu_kernel_unif hα hf hframe
  refine ⟨C,hC,?_⟩
  intro s hs N hN i j k hij hik hjk G hG ρ
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  let : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hframe hs'
  let S : Finset (Fin N) := Finset.univ \ {i,j,k}
  let A (Z : Config N) := ENNReal.ofReal ‖predictionDeltaNoJ α f s N j Z i‖
  let B (Z : Config N) := ENNReal.ofReal (C * (N : ℝ) ^ (-(1 + d) / 3) +
    ‖rieszKernel α (position (Z i) - position (Z k))‖ / (N : ℝ))
  let Q (Z : Config N) := G (Z i, Z k)
  have hiS : i ∉ S := by simp [S]
  have hkS : k ∉ S := by simp [S]
  have hA : Measurable A := (m2_measurable_predictionDeltaNoJ_norm hf hs N j i).ennreal_ofReal
  have hBi (Z : Config N) (W : ↥S → Phase) :
      Function.updateFinset Z S W i = Z i := by simp [Function.updateFinset, hiS]
  have hBk (Z : Config N) (W : ↥S → Phase) :
      Function.updateFinset Z S W k = Z k := by simp [Function.updateFinset, hkS]
  have hKm : Measurable (fun Z : Config N => ‖rieszKernel α (position (Z i) - position (Z k))‖) :=
    ((measurable_rieszKernel α).comp (((measurable_pi_apply i).fst).sub (measurable_pi_apply k).fst)).norm
  have hB : Measurable B := (measurable_const.add (hKm.div_const (N : ℝ))).ennreal_ofReal
  have hQ : Measurable Q := hG.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  apply cut_swc_freeze_lintegral (μ := μ) S hA hQ hB
    (fun Z W => by simp only [Q, hBi, hBk]) (fun Z W => by simp only [B, hBi, hBk])
  intro Z
  let x := position (Z i)
  let y := position (Z k)
  let E := rieszField α f s x
  let U (W : Config N) := cut_swc_frozen_force α i j k x y E W
  have hEq (W : Config N) : A (Function.updateFinset Z S (S.restrict W)) = ENNReal.ofReal ‖U W‖ := by
    unfold A
    rw [cut_swc_frozen_force_eq i j k hik hjk, hBi, hBk]
    unfold U cut_swc_frozen_force
    change ENNReal.ofReal ‖(N : ℝ)⁻¹ • ((∑ l ∈ S, rieszKernel α
      (x - position (Function.updateFinset Z S (S.restrict W) l))) + _) - E‖ = _
    have hsum : (∑ l ∈ S, rieszKernel α
        (x - position (Function.updateFinset Z S (S.restrict W) l))) =
        ∑ l ∈ S, rieszKernel α (x - position (W l)) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      simp [Function.updateFinset, hl, Finset.restrict]
    rw [hsum]
  have hK : Integrable (fun z : Phase => rieszKernel α (x - position z)) μ := by
    refine ⟨((measurable_rieszKernel α).comp (measurable_const.sub measurable_fst)).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp_rw [← ofReal_norm]
    exact (hkn s hs' x).trans_lt ENNReal.ofReal_lt_top
  have hU : Integrable U ρ := by
    unfold U cut_swc_frozen_force
    exact ((integrable_finsetSum S fun l _ =>
      (measurePreserving_eval (fun _ : Fin N => μ) l).integrable_comp_of_integrable hK).add
        (integrable_const _)).smul (N : ℝ)⁻¹ |>.sub (integrable_const E)
  simp_rw [hEq]
  change (∫⁻ W : Config N, ENNReal.ofReal ‖U W‖ ∂ρ) ≤ B Z
  rw [← ofReal_integral_eq_lintegral_ofReal hU.norm (ae_of_all _ fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hcond s hs N hN i j k hij hik hjk x y)

end RieszChaos.ProofsB
