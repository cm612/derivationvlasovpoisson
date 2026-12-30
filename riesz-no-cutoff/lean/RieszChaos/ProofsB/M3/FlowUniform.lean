module

public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity

@[expose] public section

namespace RieszChaos.ProofsB

open Set RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- Uniform phase jets on the whole profile strip, jointly continuous in both
times and the initial mark. -/
theorem mthree_flow_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) {m : ℕ} (hm : 1 ≤ m) :
    (∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ContDiff ℝ m (Φ t s)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
      ∀ k, 1 ≤ k → k ≤ m → ∀ z, ‖iteratedFDeriv ℝ k (Φ t s) z‖ ≤ C) ∧
    (∀ k ≤ m, Continuous (fun p :
      (profileTimeInterval T ×ˢ profileTimeInterval T : Set (ℝ × ℝ)) × Phase =>
        iteratedFDeriv ℝ k (Φ p.1.1.1 p.1.1.2) p.2)) := by
  obtain ⟨φ, hφchar, hφflow⟩ := pr_vlasov_characteristics hα hf.toBaseProfile.toC2
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hJ : JetH unitW 0 m Phase (fun p : S => φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hm (jetH_vlasovField hα hf hm) hφflow S hS
  have heq : (fun p : S => Φ p.1.1 p.1.2) = (fun p : S => φ p.1.1 p.1.2) := by
    funext p z
    exact characteristic_eq_clampedFlow hf.toBaseProfile hΦ.characteristics hφchar hφflow
      p.1.1 p.2.1 p.1.2 p.2.2 z
  rw [← heq] at hJ
  obtain ⟨hcd, ⟨C, hC⟩, hc, -⟩ := jet_to_contDiff m hJ
  refine ⟨fun t ht s hs => hcd ⟨(t,s), ht, hs⟩, ⟨max C 0, le_max_right _ _, ?_⟩, hc⟩
  intro t ht s hs k hk1 hkm z
  exact (by simpa [unitW] using hC (⟨(t,s), ht, hs⟩ : S) z k hk1 hkm :
    ‖iteratedFDeriv ℝ k (Φ t s) z‖ ≤ C).trans (le_max_left _ _)

end RieszChaos.ProofsB
