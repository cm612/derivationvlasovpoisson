module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-! # Variation of convex functions along an ordered finite mesh -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- Around a minimizing sample, the adjacent differences have opposite signs
on the two sides. -/
lemma out_affine_variation_sides {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) {m j : ℕ} (hj : j ≤ m) (t : ℕ → ℝ)
    (h : ∀ i ≤ m, t i ∈ Icc a b) (ht : Monotone t)
    (hmin : ∀ i ≤ m, f (t j) ≤ f (t i)) :
    (∀ i < j, f (t (i + 1)) ≤ f (t i)) ∧
      ∀ i, j ≤ i → i < m → f (t i) ≤ f (t (i + 1)) := by
  constructor
  · intro i hi
    have him : i ≤ m := hi.le.trans hj
    have he := hf.le_max_of_mem_Icc (h i him) (h j hj)
      ⟨ht (Nat.le_succ i), ht (Nat.succ_le_of_lt hi)⟩
    simpa only [max_eq_left (hmin i him)] using he
  · intro i hji hi
    have him : i + 1 ≤ m := Nat.succ_le_of_lt hi
    have he := hf.le_max_of_mem_Icc (h j hj) (h (i + 1) him)
      ⟨ht hji, ht (Nat.le_succ i)⟩
    simpa only [max_eq_right (hmin (i + 1) him)] using he

/-- The two monotone portions telescope exactly. -/
lemma out_affine_variation_telescope (g : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m)
    (hl : ∀ i < j, g (i + 1) ≤ g i)
    (hr : ∀ i, j ≤ i → i < m → g i ≤ g (i + 1)) :
    ∑ i ∈ Finset.range m, |g (i + 1) - g i| = (g 0 - g j) + (g m - g j) := by
  have hleft : ∑ i ∈ Finset.range j, |g (i + 1) - g i| = g 0 - g j := by
    calc
      _ = ∑ i ∈ Finset.range j, (g i - g (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_nonpos (sub_nonpos.mpr (hl i (Finset.mem_range.mp hi))), neg_sub]
      _ = _ := Finset.sum_range_sub' g j
  have hright : ∑ i ∈ Finset.Ico j m, |g (i + 1) - g i| = g m - g j := by
    calc
      _ = ∑ i ∈ Finset.Ico j m, (g (i + 1) - g i) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨hji, him⟩ := Finset.mem_Ico.mp hi
        rw [abs_of_nonneg (sub_nonneg.mpr (hr i hji him))]
      _ = _ := Finset.sum_Ico_sub g hj
  rw [← Finset.sum_range_add_sum_Ico (fun i => |g (i + 1) - g i|) hj, hleft, hright]

/-- The variation on any increasing mesh is at most twice the oscillation bound. -/
theorem out_affine_variation {a b R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Icc a b) f) (hb : ∀ t ∈ Icc a b, |f t| ≤ R)
    (m : ℕ) (t : ℕ → ℝ) (h : ∀ i ≤ m, t i ∈ Icc a b) (ht : Monotone t) :
    ∑ i ∈ Finset.range m, |f (t (i + 1)) - f (t i)| ≤ 4 * R := by
  have hn : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range (m + 1)) (fun i => f (t i)) hn
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hmins (i : ℕ) (hi : i ≤ m) : f (t j) ≤ f (t i) :=
    hmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  obtain ⟨hl, hr⟩ := out_affine_variation_sides hf hjm t h ht hmins
  have he := out_affine_variation_telescope (fun i => f (t i)) hjm hl hr
  rw [he]
  have h0 := (abs_le.mp (hb (t 0) (h 0 (Nat.zero_le m)))).2
  have hm := (abs_le.mp (hb (t m) (h m le_rfl))).2
  have hlow := (abs_le.mp (hb (t j) (h j hjm))).1
  linarith

end ChaosF.Proofs
