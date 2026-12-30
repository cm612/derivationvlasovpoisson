module

public import RieszChaos.ProofsB.Zero.ZflFinal

/-! # Setup for the envelope estimates (PLAN-ZERO Z3, Z5): a fixed characteristic flow,
the envelope structure, and the flow bounds for a given flow. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

/-- The envelope `g0` (supplied by the envelope construction): positive, smooth, rapidly
decaying with all derivatives, `‖D^n g0‖ ≤ C g0`, and dominating `f 0` by `C g0^2`. -/
structure ZlgEnvelope (f : ℝ → Phase → ℝ) (g0 : Phase → ℝ) : Prop where
  pos : ∀ z, 0 < g0 z
  smooth : ContDiff ℝ (⊤ : ℕ∞) g0
  integrable : Integrable g0 (volume : Measure Phase)
  mass : ∫ z, g0 z = 1
  decay : ∀ n k : ℕ, ∃ C : ℝ, ∀ z : Phase, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n g0 z‖ ≤ C
  logDeriv : ∀ n : ℕ, ∃ C : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ n g0 z‖ ≤ C * g0 z
  dom : ∃ C : ℝ, ∀ z : Phase, f 0 z ≤ C * g0 z ^ 2

/-- One fixed characteristic flow of the flat profile (chosen once). -/
noncomputable def zlgPhi {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) : ℝ → ℝ → Phase → Phase :=
  Classical.choose (RieszChaos.FlatM4.pr_vlasov_characteristics hα h)

theorem zlgPhi_spec {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) :
    IsVlasovCharacteristicFamily α T f (zlgPhi hα h) ∧
      CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f))
        (zlgPhi hα h) :=
  Classical.choose_spec (RieszChaos.FlatM4.pr_vlasov_characteristics hα h)

/-- The flow bounds of `zfl_flow_bound` for a given flow. -/
theorem zlg_flow_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : FlatProfile α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφflow : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f)) φ)
    {j : ℕ} (hj : 1 ≤ j) :
    (∀ t ∈ profileTimeInterval T, ContDiff ℝ (j : WithTop ℕ∞) (fun z : Phase => φ 0 t z)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ∀ m : ℕ, 1 ≤ m → m ≤ j →
        ‖iteratedFDeriv ℝ m (fun w : Phase => φ 0 t w) z‖ ≤ K := by
  have hFjet : JetH unitW 0 j Phase
      (CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T f)) :=
    zfl_jetH_vlasovField hα hf hj
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  let S : Set (ℝ × ℝ) := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S :=
    Bornology.IsBounded.prod (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hflowJ : JetH unitW 0 j Phase (fun p : S => φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hj hFjet hφflow S hS
  obtain ⟨hcdφ, hbdφ, -, -⟩ := jet_to_contDiff j hflowJ
  refine ⟨?_, ?_⟩
  · intro t ht
    have hp : ((0 : ℝ), t) ∈ S := ⟨h0, ht⟩
    have h := hcdφ ⟨((0 : ℝ), t), hp⟩
    simpa using h
  · obtain ⟨K, hK⟩ := hbdφ
    refine ⟨max K 0, le_max_right K 0, ?_⟩
    intro t ht z m hm1 hmj
    have hp : ((0 : ℝ), t) ∈ S := ⟨h0, ht⟩
    have h := hK ⟨((0 : ℝ), t), hp⟩ z m hm1 hmj
    have h' : ‖iteratedFDeriv ℝ m (fun w : Phase => φ 0 t w) z‖ ≤ K := by
      simpa [unitW] using h
    exact h'.trans (le_max_left K 0)

end RieszChaos
