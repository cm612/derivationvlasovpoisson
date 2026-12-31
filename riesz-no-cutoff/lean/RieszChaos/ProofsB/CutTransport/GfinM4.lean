module

public import RieszChaos.ProofsB.CutTransport.GfinM3
public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.Proofs.RegKernelVelocity

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.CutAssembly

/-- The velocity score of a positive `C²` density is `C¹` in the phase variable. -/
theorem gfm_velocityScore_contDiff (f : ℝ → Phase → ℝ) (t : ℝ)
    (hC2 : ContDiff ℝ 2 (f t)) (hpos : ∀ w : Phase, 0 < f t w) :
    ContDiff ℝ 1 (velocityScore f t) := by
  have hC1 : ContDiff ℝ 1 (f t) := hC2.of_le (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ (f t)) := hC2.fderiv_right (m := 1) (by norm_num)
  have hfun : velocityScore f t =
      fun w => RieszChaos.Proofs.rkTheta ((f t w)⁻¹ • RieszChaos.Proofs.rkVelRestr (fderiv ℝ (f t) w)) :=
    funext fun w => RieszChaos.Proofs.rk_velocityScore_eq hC1 hpos w
  rw [hfun]
  exact RieszChaos.Proofs.rkTheta.contDiff.comp
    ((hC1.inv (fun w => (hpos w).ne')).smul (RieszChaos.Proofs.rkVelRestr.contDiff.comp hfd))

/-- Item M4: the mixture case. The mixture score is `C¹` and has the required
`N^ε` bounds from `cut_mix_score_phase_growth`, so the general-trial bound applies. -/
theorem gfm_good_bound_mixture (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (K : ℕ → ℝ) (n : ℕ)
    (hstar : ∀ symA : ℕ → ℝ → Phase → Pos,
      GLT symA D.α D.T D.g D.χ D.row D.flow n →
        GStar D.F symA D.α D.T D.g D.χ D.row D.flow n) :
    ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T,
        cutGoodPart D n s N ≤
          c * (K N + 1) ^ k * (N : ℝ) ^ η * transcostBound D.row N +
            cutTinyPart D n s N := by
  refine gfm_good_bound D n K ?_ hstar
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := cut_mix_score_phase_growth D hm ha hε
  obtain ⟨A, hA0, hD⟩ := cut_mix_density_ratios D hm (by norm_num : (0 : ℝ) < 1)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, hD, eventually_ge_atTop (1 : ℕ)] with N hN hDN hN1
  intro t ht
  refine ⟨?_, (hN t ht).1, (hN t ht).2⟩
  rcases ha with ha | ⟨_, ha⟩
  · obtain ⟨hC2, hpos, -, -⟩ := hDN t ht
    rw [ha N]
    exact gfm_velocityScore_contDiff (D.F N) t hC2 hpos
  · obtain ⟨_, _, h⟩ := ha.jets 1 one_pos
    exact (h N hN1 t ht).1

end RieszChaos.ProofsB.S11
