module

public import ChaosF.Section9.Proofs.LngALaunchMean

/-! # Part F, Section 9: a tuple cover bounds occupation of launch boxes -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

lemma lngA_launch_cover {N d : ℕ} (Z : Config N) (U : Finset (Fin N))
    (hU : ∀ e : Fin (d + 1) ↪ Fin N, (fun j => Z (e j)) ∈ lngA_launch_set N d → ∃ j, e j ∈ U) :
    ∀ i : Fin N, (Finset.univ.filter fun j => j ∉ U ∧ (Z i, Z j) ∈ lngA_B d N).card ≤ d := by
  intro i
  let L := Finset.univ.filter fun j => j ∉ U ∧ (Z i, Z j) ∈ lngA_B d N
  change L.card ≤ d
  by_contra h
  have hlarge : d + 1 ≤ L.card := by omega
  obtain ⟨S, hSL, hcard⟩ := Finset.exists_subset_card_eq hlarge
  let enum : ↥S ≃ Fin (d + 1) := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hcard)
  let e : Fin (d + 1) ↪ Fin N :=
    ⟨fun j => (enum.symm j).val, Subtype.val_injective.comp enum.symm.injective⟩
  have he (j : Fin (d + 1)) : e j ∉ U ∧ (Z i, Z (e j)) ∈ lngA_B d N :=
    (Finset.mem_filter.mp (hSL (enum.symm j).property)).2
  have htriangle (x z w : Pos) {R : ℝ} (hx : ‖x - z‖ ≤ (d : ℝ) * R)
      (hw : ‖x - w‖ ≤ (d : ℝ) * R) : ‖z - w‖ ≤ ((2 * d : ℕ) : ℝ) * R := by
    push_cast
    rw [norm_sub_rev] at hx
    exact (norm_sub_le_norm_sub_add_norm_sub z x w).trans (by linarith only [hx, hw])
  have hboxes (j : Fin d) : (Z (e 0), Z (e j.succ)) ∈ lngA_B (2 * d) N := by
    have h₀ := (he 0).2
    have hⱼ := (he j.succ).2
    exact ⟨htriangle _ _ _ h₀.1 hⱼ.1, htriangle _ _ _ h₀.2 hⱼ.2⟩
  have htuple : (fun j => Z (e j)) ∈ lngA_launch_set N d :=
    lngA_ftree_mem (m₀ := 2 * d) (S := Set.univ) (v := (0 : Pos)) (by trivial) hboxes
  obtain ⟨j, hj⟩ := hU e htuple
  exact (he j).1 hj

end ChaosF.Proofs
