module

public import ChaosF.Section9.LongDefs
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Part F, Section 9: launch separation within a long-interval group -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Classical

/-- A bound on the displacement across each edge gives a bound along a walk. -/
lemma lngA_walk_bound {V E : Type*} [SeminormedAddCommGroup E] {G : SimpleGraph V}
    (z : V → E) (R : ℝ) (hEdge : ∀ i j, G.Adj i j → ‖z i - z j‖ ≤ R)
    {i j : V} (w : G.Walk i j) : ‖z i - z j‖ ≤ (w.length : ℝ) * R := by
  induction w with
  | nil => simp
  | @cons i k j h w ih =>
    calc
      ‖z i - z j‖ = ‖(z i - z k) + (z k - z j)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z i - z k‖ + ‖z k - z j‖ := norm_add_le _ _
      _ ≤ R + (w.length : ℝ) * R := add_le_add (hEdge i k h) ih
      _ = _ := by simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- The support of a simple path from `i` is a set of distinct members of its group. -/
lemma lngA_path_length {N : ℕ} (D : Block N) {i j : Fin N}
    (w : (linkG D).Walk i j) (hw : w.IsPath) : w.length ≤ (grp D i).card := by
  have hsub : w.support.toFinset ⊆ grp D i := by
    intro k hk
    have hr := SimpleGraph.Walk.reachable_of_mem_support (w.start_mem_support) (List.mem_toFinset.mp hk)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  have hlen := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support] at hlen
  omega

theorem lngA_group_box {N m₀ : ℕ} (D : Block N) (i j : Fin N)
    (hcard : (S9.grp D i).card ≤ m₀) (hj : j ∈ S9.grp D i) :
    ‖(D.γ 0 i).1 - (D.γ 0 j).1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
    ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ (m₀ : ℝ) * (100 * sc xr N) := by
  have hedge (k l : Fin N) (h : (linkG D).Adj k l) :
      ‖(D.γ 0 k).1 - (D.γ 0 l).1‖ ≤ 200 * sc (xT + xr) N ∧
      ‖(D.γ 0 k).2 - (D.γ 0 l).2‖ ≤ 100 * sc xr N := by
    rw [linkG, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · simpa only [norm_sub_rev] using h
  obtain ⟨w⟩ := (show (linkG D).Reachable i j from (Finset.mem_filter.mp hj).2)
  let q := w.bypass
  have hlen : (q.length : ℝ) ≤ m₀ := by
    exact_mod_cast (lngA_path_length D q w.bypass_isPath).trans hcard
  exact ⟨(lngA_walk_bound (fun k => (D.γ 0 k).1) _ (fun k l h => (hedge k l h).1) q).trans
      (mul_le_mul_of_nonneg_right hlen (by unfold sc; positivity)),
    (lngA_walk_bound (fun k => (D.γ 0 k).2) _ (fun k l h => (hedge k l h).2) q).trans
      (mul_le_mul_of_nonneg_right hlen (by unfold sc; positivity))⟩

end ChaosF.Proofs
