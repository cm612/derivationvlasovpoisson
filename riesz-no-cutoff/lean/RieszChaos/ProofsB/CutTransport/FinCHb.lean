module

public import RieszChaos.ProofsB.M3.KernelScoreJets

/-!
# FC: the score bound for the score regime (no stub)

For a strong profile the velocity score `velocityScore g` is `C¹` (indeed `C⁴`), bounded
and Lipschitz (uniformly on the profile interval). A symbol equal to it is therefore
`N^ε`-bounded and `N^ε`-Lipschitz for every `ε > 0`, eventually in `N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB.FinC

open RieszChaos
open RieszChaos.ProofsB

/-- The score bound: `a N = velocityScore g` for every `N` gives the `N^ε` bounds. -/
theorem fic_hb_score_gen {α T : ℝ} {g : ℝ → Phase → ℝ} (hSP : StrongProfile α T g)
    (a : ℕ → ℝ → Phase → Pos) (hA : ∀ N : ℕ, a N = velocityScore g) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ (1 : ℕ∞) (a N t) ∧ (∀ z : Phase, ‖a N t z‖ ≤ C * (N : ℝ) ^ ε) ∧
      (∀ z w : Phase, ‖a N t z - a N t w‖ ≤ C * (N : ℝ) ^ ε * phaseDist z w) := by
  intro ε hε
  obtain ⟨C, hC0, hCb⟩ := hSP.score_boundedLipschitz.bounded
  obtain ⟨L, hL0, hLL⟩ := hSP.score_boundedLipschitz.lipschitz
  obtain ⟨_, _, hJ⟩ := mthree_score_jets hSP
  refine ⟨max C L, le_max_of_le_left hC0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro t ht
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
  have hK0 : 0 ≤ max C L := le_max_of_le_left hC0
  have hK1 : max C L ≤ max C L * (N : ℝ) ^ ε := le_mul_of_one_le_right hK0 hN1
  rw [hA N]
  refine ⟨(hJ t ht).1.of_le (by norm_num), fun z => ?_, fun z w => ?_⟩
  · calc ‖velocityScore g t z‖ ≤ C := hCb t ht z
      _ ≤ max C L := le_max_left _ _
      _ ≤ max C L * (N : ℝ) ^ ε := hK1
  · have hd : 0 ≤ phaseDist z w := phaseDist_nonneg z w
    calc ‖velocityScore g t z - velocityScore g t w‖ ≤ L * phaseDist z w := hLL t ht z w
      _ ≤ max C L * (N : ℝ) ^ ε * phaseDist z w := by
        have hL : L ≤ max C L := le_max_right _ _
        have : L ≤ max C L * (N : ℝ) ^ ε := le_trans hL hK1
        nlinarith

end RieszChaos.ProofsB.FinC
