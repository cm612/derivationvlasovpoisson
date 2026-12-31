module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetClose
public import RieszChaos.ProofsB.Cut.MixJetScore
public import RieszChaos.ProofsB.Cut.MixJetPrimitive

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem cut_mix_canonical_field_jet (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {m : ℕ} (hn : 1 ≤ m) :
    JetH unitW 0 m Phase (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)) :=
  zfl_jetH_vlasovField D.hα (cut_mix_flat D hm) hn

theorem cut_mix_canonical_score_jet (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ (m : ℕ∞ω) (D.a N t) ∧
      ∀ i, i ≤ m → ∀ z, ‖iteratedFDeriv ℝ i (D.a N t) z‖ ≤ C*(N:ℝ)^ε :=
  by
  rcases ha with ha | ⟨_, ha⟩
  · exact cut_mix_score_jet_from_log D m ha
      (fun _ h => cut_mix_log_jet_growth D hm (m+1) (by omega) h) hε
  · obtain ⟨C,hC,H⟩ := ha.jets m hε
    exact ⟨C,hC,fun N hN => H N (by omega)⟩

theorem cut_mix_canonical_measure_preserving (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :
    MeasurePreserving (D.flow.Φ t s) (vlasovMeasure (D.F N) s) (vlasovMeasure (D.F N) t) :=
  RieszChaos.FlatM4.pr_mp_withDensity
    (RieszChaos.FlatM4.pr_flow_measurePreserving D.hα (cut_mix_flat D hm) D.clamped t s)
    ((D.meas N hN t ht).ennreal_ofReal) (fun z => by rw [cut_mix_transport_density D hm N hs ht])

theorem cut_mix_canonical_primitive_jets (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N ≥ 2, ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 D.T →
      mthree_primitive_jets (cut_mix_p D h r N s)
        (mthree_moment_envelope D.α (C*(N:ℝ)^η) r h D.flow.Φ s) (2 * (h / r)) := by
  exact cut_mix_primitive_jets D hm ha
    (cut_mix_canonical_field_jet D hm (m := 4) (by omega))
    (cut_mix_canonical_score_jet D hm ha 3 hη)

end RieszChaos.ProofsB
