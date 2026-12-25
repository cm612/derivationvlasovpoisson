module

public import ChaosF.Section9.Proofs.LngAGroupBox
public import ChaosF.Section9.Proofs.LngASecondaryMass
public import Mathlib.Data.Fintype.EquivFin

/-! Enumerate a connected part of the long-interval forest from a prescribed root. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set Classical

private lemma lngC_induced_box {N m₀ : ℕ} (D : Block N) (T : Finset (Fin N))
    (ht : T.card ≤ m₀) (hc : ((linkG D).induce (T : Set (Fin N))).Connected)
    (i j : (T : Set (Fin N))) : (D.γ 0 i, D.γ 0 j) ∈ lngA_B m₀ N := by
  have hedge (x y : (T : Set (Fin N))) (h : ((linkG D).induce (T : Set (Fin N))).Adj x y) :
      ‖(D.γ 0 x).1 - (D.γ 0 y).1‖ ≤ 200 * sc (xT + xr) N ∧
      ‖(D.γ 0 x).2 - (D.γ 0 y).2‖ ≤ 100 * sc xr N := by
    rw [SimpleGraph.induce_adj, linkG, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · simpa only [norm_sub_rev] using h
  obtain ⟨p⟩ := hc.preconnected i j
  let q := p.bypass
  have hlen : q.length + 1 ≤ T.card := by
    have h := Finset.card_le_card (Finset.subset_univ q.support.toFinset)
    rw [List.toFinset_card_of_nodup p.bypass_isPath.support_nodup,
      SimpleGraph.Walk.length_support, Finset.card_univ] at h
    have hcard : Fintype.card (T : Set (Fin N)) = T.card :=
      Fintype.card_of_finset' T (fun _ => Iff.rfl)
    simpa only [hcard] using h
  have hlenR : (q.length : ℝ) ≤ m₀ := by
    exact_mod_cast (show q.length ≤ m₀ by omega)
  exact ⟨(lngA_walk_bound (fun x : (T : Set (Fin N)) => (D.γ 0 x).1) _ (fun x y h => (hedge x y h).1) q).trans
      (mul_le_mul_of_nonneg_right hlenR (by unfold sc; positivity)),
    (lngA_walk_bound (fun x : (T : Set (Fin N)) => (D.γ 0 x).2) _ (fun x y h => (hedge x y h).2) q).trans
      (mul_le_mul_of_nonneg_right hlenR (by unfold sc; positivity))⟩

/-- List a connected set from `i`, with the launch marks of all remaining vertices in its box. -/
theorem lngC_forest_tree {N m₀ : ℕ} (D : Block N) (T : Finset (Fin N)) (ht : T.card ≤ m₀)
    (hc : ((linkG D).induce (T : Set (Fin N))).Connected) (i : Fin N) (hi : i ∈ T) :
    ∃ s < m₀, ∃ t : Fin (s + 1) → Fin N, Function.Injective t ∧ Set.range t = (T : Set (Fin N)) ∧
      t 0 = i ∧ ∀ j : Fin s, (D.γ 0 i, D.γ 0 (t j.succ)) ∈ lngA_B m₀ N := by
  let s := T.card - 1
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨i, hi⟩
  have hs : T.card = s + 1 := by dsimp [s]; omega
  have hsm : s < m₀ := by omega
  let root : (T : Set (Fin N)) := ⟨i, hi⟩
  let e : (T : Set (Fin N)) ≃ Fin (s + 1) := Fintype.equivFinOfCardEq
    ((Fintype.card_of_finset' T (p := (T : Set (Fin N))) (fun _ => Iff.rfl)).trans hs)
  let enum : Fin (s + 1) ≃ (T : Set (Fin N)) := (Equiv.swap 0 (e root)).trans e.symm
  let t (j : Fin (s + 1)) : Fin N := (enum j).val
  refine ⟨s, hsm, t, Subtype.val_injective.comp enum.injective, ?_, ?_, ?_⟩
  · ext k
    constructor
    · rintro ⟨j, rfl⟩
      exact (enum j).property
    · intro hk
      exact ⟨enum.symm ⟨k, hk⟩, by simp [t]⟩
  · simp [t, enum, root]
  · intro j
    exact lngC_induced_box D T ht hc root (enum j.succ)

end ChaosF.Proofs
