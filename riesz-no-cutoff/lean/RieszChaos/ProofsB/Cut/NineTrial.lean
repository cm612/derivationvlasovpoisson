module

public import RieszChaos.ProofsB.Cut.NineSlice
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.ProofsB.Cut.MixScoreTrial

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The score in velocity integration by parts is that of the sampling
density, even for a trial with a distinct symbol. -/
theorem cut_nine_trial (D : CutTrial) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ profileTimeInterval D.T,
      cut_nine_slice (D.F N) s (C*(N:ℝ)^ε) := by
  rcases D.regime with ⟨hF,hb,_⟩|⟨hm,_⟩
  · obtain ⟨C,hC,HC⟩ := RieszChaos.Proofs.pr_score_bound hb.toC2
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn s hs
    have hprob := D.prob N hn s hs
    rw [hF N] at hprob ⊢
    refine ⟨hprob,(hb.schwartz.contDiff s hs).of_le (by simp),hb.positive s hs,
      (RieszChaos.Proofs.pr_score_continuous hb.toC2 hs).measurable,by positivity,fun z => ?_⟩
    exact (HC s hs z).trans (le_mul_of_one_le_right hC
      (Real.one_le_rpow (by exact_mod_cast hn) hε.le))
  · obtain ⟨C,hC,HC⟩ := cut_mix_score_growth (cut_score_trial D hm) hm
      (cut_score_trial_symbol D hm) hε
    refine ⟨C,hC,?_⟩
    filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N H hn s hs
    obtain ⟨_,_,hcd,hpos,_⟩ := cut_mix_slice_ratios D hm N hn s hs
    refine ⟨D.prob N hn s hs,hcd,hpos,?_,by positivity,?_⟩
    · exact cut_mix_trial_score_meas (cut_score_trial D hm) N hn hs
    · exact (H s hs).1

end RieszChaos.ProofsB
