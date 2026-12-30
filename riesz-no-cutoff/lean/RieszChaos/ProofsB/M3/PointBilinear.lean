module

public import RieszChaos.ProofsB.M3.ComposeBilinear
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace RieszChaos.ProofsB

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {f g : E → Pos}

/-- A uniform bound on the left factor leaves the jet scale of the right
factor unchanged in the inner product. -/
theorem mthree_inner_jets (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (q : E) {A B L : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hF : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f q‖ ≤ A)
    (hG : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g q‖ ≤ B * L ^ i) :
    ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun x => ⟪f x, g x⟫_ℝ) q‖ ≤ 2 ^ k * A * B * L ^ k := by
  intro k hk
  have hB : 0 ≤ B := by
    simpa using (norm_nonneg (iteratedFDeriv ℝ 0 g q)).trans (hG 0 (Nat.zero_le n))
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hF' (i : ℕ) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f q‖ ≤ A * L ^ i :=
    (hF i hi).trans (le_mul_of_one_le_right hA (one_le_pow₀ hL))
  have h := mthree_norm_bilinear_jets (innerSL ℝ (E := Pos)) hf hg q hL0 hF' hG k hk
  rw [show (fun x => ⟪f x, g x⟫_ℝ) = fun x => innerSL ℝ (f x) (g x) from
    funext fun x => (innerSL_apply_apply ℝ (f x) (g x)).symm]
  exact h.trans
    (mul_le_of_le_one_left (by positivity) (norm_innerSL_le ℝ))

end RieszChaos.ProofsB
