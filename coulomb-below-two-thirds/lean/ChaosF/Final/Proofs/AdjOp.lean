module

public import ChaosF.Final.Proofs.AdjOpG
public import ChaosF.Final.Proofs.AdjOpD
public import ChaosF.Final.Proofs.AdjOpT5

/-! # ADJ-OP: assembly of `adj_op` (J2) from parts (i) `adj_op_i`, (ii) `adj_op_ii`, (iii) `adj_op_iii`.

Part (ii) (joint `JetH` regularity of `G_φ`) is `adj_op_ii`, proved from `adj_opT_ii` (AdjOpT5). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- **J2 (ii)**: `G_φ` is a jet on the window for bounded jet tests `φ` (proof in `AdjOpT5`). -/
theorem adj_op_ii (T pad : ℝ) (f : ℝ → Phase → ℝ) (hD : adj_Data T pad f) (hpad : 0 < pad) :
    ∀ φ : ℝ → Phase → ℝ, (∃ B : ℝ, ∀ u ∈ adj_I T pad, ∀ z : Phase, |φ u z| ≤ B) →
      JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (z : Phase) => φ (u : ℝ) z) →
      JetH unitW 0 4 ℝ (fun (u : ↥(adj_I T pad)) (x : Pos) => adj_kernelConvolution (adj_testCurrent f φ (u : ℝ)) x) :=
  adj_opT_ii T pad f hD hpad

/-- **adj_op**: the statement `adj_J2Stmt` (parts (i) and (iii) proved; part (ii) is `adj_op_ii`, open). -/
theorem adj_op (T pad : ℝ) (f : ℝ → Phase → ℝ) (hT : 0 < T) (hpad : 0 < pad) (hD : adj_Data T pad f) :
    adj_J2Stmt T pad f := by
  obtain ⟨C₁, hC₁, h1⟩ := adj_op_i hD hpad
  obtain ⟨C₃, hC₃, h3⟩ := adj_op_iii hD hpad
  refine ⟨C₁ + C₃, add_nonneg hC₁ hC₃, ?_, adj_op_ii T pad f hD hpad, ?_⟩
  · intro u hu h M hh hb
    have hM : 0 ≤ M := by
      have := hb 0 (Nat.zero_le _) 0
      rw [norm_iteratedFDeriv_zero] at this
      exact (norm_nonneg _).trans this
    obtain ⟨c1, c2⟩ := h1 u hu h M hh hb
    refine ⟨c1, fun j hj x => (c2 j hj x).trans ?_⟩
    nlinarith [mul_nonneg hC₃ hM]
  · intro u hu h M hh hb x
    have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
    refine (h3 u hu h M hh hb x).trans ?_
    nlinarith [mul_nonneg hC₁ hM]

end ChaosF.Proofs
