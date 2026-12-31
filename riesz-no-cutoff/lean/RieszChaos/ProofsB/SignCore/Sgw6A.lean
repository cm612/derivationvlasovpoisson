module

public import RieszChaos.ProofsB.SignCore.SgwDefs

/-! # Counting lemma by fibers (prefix `sgw6`). -/

@[expose] public section
open Finset

namespace RieszChaos.ProofsB

/-- Summation along a map with bounded fibers. -/
theorem sgw6_sum_le_of_fiber {A B : Type*} [DecidableEq B] (s : Finset A) (t : Finset B)
    (u : A → B) (a : A → ℝ) (b : B → ℝ) (c : ℕ) (hb : ∀ y, 0 ≤ b y)
    (hab : ∀ x ∈ s, a x ≤ b (u x)) (hut : ∀ x ∈ s, u x ∈ t)
    (hc : ∀ y ∈ t, (s.filter (fun x => u x = y)).card ≤ c) :
    ∑ x ∈ s, a x ≤ (c : ℝ) * ∑ y ∈ t, b y := by
  calc ∑ x ∈ s, a x ≤ ∑ x ∈ s, b (u x) := Finset.sum_le_sum fun x hx => hab x hx
    _ = ∑ y ∈ t, ∑ x ∈ s with u x = y, b (u x) := (Finset.sum_fiberwise_of_maps_to hut _).symm
    _ = ∑ y ∈ t, ∑ x ∈ s with u x = y, b y := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.1 hx).2]
    _ = ∑ y ∈ t, ((s.filter (fun x => u x = y)).card : ℝ) * b y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ t, (c : ℝ) * b y := by
        refine Finset.sum_le_sum fun y hy => ?_
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc y hy) (hb y)
    _ = (c : ℝ) * ∑ y ∈ t, b y := by rw [Finset.mul_sum]

end RieszChaos.ProofsB
