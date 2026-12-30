module

public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.MixRadial
public import RieszChaos.ProofsB.Cut.MixMarkedTail
public import RieszChaos.ProofsB.Cut.PathLip
public import RieszChaos.ProofsB.Cut.RowCases

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

def cut_path_score_at (D : CutTrial) : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      (∀ z, ‖D.a N t z‖ ≤ C*(N:ℝ)^ε) ∧
      (∀ z w, ‖D.a N t z - D.a N t w‖ ≤ C*(N:ℝ)^ε * phaseDist z w)

/-- The five chart inputs obtained from growth and the good-row probability. -/
theorem cut_path_inputs (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hg : cut_mix_good_at D) (hb : cut_path_score_at D) :
    cut_path_envelope_at D ∧ cut_path_local_at D ∧ cut_path_lip_at D ∧
      cut_path_amplitude_at D ∧ cut_path_tail_at D := by
  refine ⟨cut_mix_forest_envelope D hm,?_,?_,?_,fun hδ P =>
    cut_mix_marked_tail_probability D hm hg hδ P⟩
  · intro η hη
    obtain ⟨C,hC,H⟩ := hb hη
    exact cut_mix_marked_local_of_bound D hη hC
      (H.mono fun _ h t ht => (h t ht).1)
  · intro η hη
    obtain ⟨C,hC,H⟩ := hb hη
    exact ⟨C,hC,H.mono fun _ h t ht => (h t ht).2⟩
  · obtain ⟨C,hC,H⟩ := hb zero_lt_one
    obtain ⟨K,hK,HK⟩ := cut_mix_raw_amplitude_of_bound D (η := 1) hC
      (H.mono fun _ h t ht => (h t ht).1)
    exact ⟨K,_,hK,HK⟩

end RieszChaos.ProofsB
