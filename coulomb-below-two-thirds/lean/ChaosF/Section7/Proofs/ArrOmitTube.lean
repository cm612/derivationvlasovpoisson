module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

/-- A finite set of receivers admits a common speed bound at some witness time per receiver. -/
theorem arr_omit_speed {ι : Type*} (S : Finset ι) (P : ι → ℝ → Prop)
    (speed : ι → ℝ → ℝ) (u₀ : ℝ) (h : ∀ i ∈ S, ∃ t, P i t) :
    ∃ u ≥ u₀, ∀ i ∈ S, ∃ t, P i t ∧ speed i t ≤ u := by
  classical
  have hex (i : S) : ∃ t, P i t := h i i.property
  choose t ht using hex
  obtain ⟨u, hu⟩ := (Set.finite_range (fun i : S => speed i (t i))).bddAbove
  refine ⟨max u₀ u, le_max_left _ _, ?_⟩
  intro i hi
  let j : S := ⟨i, hi⟩
  exact ⟨t j, ht j, (hu ⟨j, rfl⟩).trans (le_max_right _ _)⟩

/-- The weighted tube bound applies to a positional visit by taking a common speed cap. -/
theorem arr_omit_tube {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N))
    (h : Tubes F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1)
    (w : Phase) (r a d : ℝ) (ha : F.α ≤ a) (had : a ≤ d) (hd : d ≤ F.θ)
    (hw : (d - a) * (1 + ‖w.2‖) ≤ scTau N) (hr : scRf N ≤ r) (hr₁ : r ≤ 2)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    (∑ i ∈ S.filter (fun i => ∃ t ∈ Icc a d,
        ‖(F.path (L.I.from' b) X i t).1 - (F.E.φ t (L.I.from' b) w).1‖ ≤ r),
      ∑ j ∈ S.erase i, Ww F L b X y κ z (Icc L.I.b L.T') i j) ≤
      Λ * (charge N / z ^ 2 + 2 * N * scTau N * r ^ 2) := by
  classical
  let s := L.I.from' b
  let P := fun (i : Fin N) (t : ℝ) =>
    t ∈ Icc a d ∧ ‖(F.path s X i t).1 - (F.E.φ t s w).1‖ ≤ r
  let R := S.filter (fun i => ∃ t, P i t)
  let speed := fun (i : Fin N) (t : ℝ) =>
    ‖(F.path s X i t).2 - (F.E.φ t s w).2‖
  obtain ⟨u, hu, hhit⟩ := arr_omit_speed R P speed (r / scTau N)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hsub : R ⊆ S.filter (Hits F L b X w r u a d) := by
    intro i hi
    obtain ⟨t, ht, hspeed⟩ := hhit i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, t, ht.1, ht.2, hspeed⟩
  have hnonneg (i j : Fin N) : 0 ≤ Ww F L b X y κ z (Icc L.I.b L.T') i j := by
    unfold Ww
    split
    · unfold charge
      positivity
    · exact le_rfl
  have hprice : (if r ≤ scTau N then N * scTau N ^ 2 * r ^ 2 * min 1 (u ^ 4)
      else N * scTau N * r ^ 3) ≤ 2 * N * scTau N * r ^ 2 := by
    split
    · have hτ₂ : scTau N ^ 2 ≤ scTau N := by
        rw [pow_two]
        exact mul_le_of_le_one_right hτ.le hτ₁
      calc
        _ ≤ (N : ℝ) * scTau N ^ 2 * r ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ (N : ℝ) * scTau N * r ^ 2 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hτ₂ (Nat.cast_nonneg _)) (sq_nonneg _)
        _ ≤ _ := by nlinarith only [show 0 ≤ (N : ℝ) * scTau N * r ^ 2 by positivity]
    · calc
        _ = ((N : ℝ) * scTau N * r ^ 2) * r := by ring
        _ ≤ ((N : ℝ) * scTau N * r ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hr₁ (by positivity)
        _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ S.filter (Hits F L b X w r u a d),
        ∑ j ∈ S.erase i, Ww F L b X y κ z (Icc L.I.b L.T') i j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
        Finset.sum_nonneg fun j _ => hnonneg i j)
    _ ≤ _ := (h.weighted z hz w r u a d ha had hd hw hr hu).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hprice) hΛ)

end ChaosF.Proofs
