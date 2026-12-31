module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetPMoment
public import RieszChaos.ProofsB.Mid.MidPhysicalData

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory

set_option maxHeartbeats 580000 in
theorem cut_mix_P_tail_cutoff (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα : D.α ≤ 2)
    {K : Set ℝ} {sc : ℝ → MidScales} (h : ShellMidScaleData K sc)
    (hd : ∀ z ∈ K, (sc z).d ≤ 2-D.α)
    (a : ℝ) (ha' : 0<a) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      (productLaw (D.F N) s N).real {X : Config N | midCutoffLam h.delta N/2<
        |cut_mix_P D (sc z) s X|} ≤ C*(N:ℝ)^(-a) := by
  obtain ⟨C,hC,HC⟩ := cut_mix_P_tail D hm ha hα h hd a ha'
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,eventually_ge_atTop (1:ℕ)] with N hN hn z hz s hs
  unfold cut_mix_P midCutoffLam
  rw [max_eq_left hn]
  exact hN z hz s hs

end RieszChaos.ProofsB
