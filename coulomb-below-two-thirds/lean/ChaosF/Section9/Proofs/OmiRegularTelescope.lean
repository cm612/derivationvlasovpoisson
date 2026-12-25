module

public import ChaosF.Section4.Proofs.FrameNearPartition
public import ChaosF.Section9.Proofs.OmiRegularGrid

/-! # Summing increments in each old block exactly once -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset

private theorem omi_regular_before {H t : ℝ} (hH : 0 < H) {i j : ℕ} (h : i < j) :
    endOf H t i ≤ startOf H j := by
  have hij : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hij hH.le)

theorem omi_regular_telescope {H h t : ℝ} (hH : 0 < H) (hh : 0 < h) (ht : 0 ≤ t)
    (L : ℕ → ℕ) (p : ℕ → ℝ → ℝ)
    (hL : ∀ j < nSteps h t, L j < nSteps H t ∧ startOf H (L j) ≤ startOf h j ∧
      startOf h j ≤ endOf h t j ∧ endOf h t j ≤ endOf H t (L j)) :
    ∑ j ∈ range (nSteps h t), (p (L j) (endOf h t j) - p (L j) (startOf h j)) =
      ∑ l ∈ range (nSteps H t), (p l (endOf H t l) - p l (startOf H l)) := by
  let Q := fun l u => p l (min (endOf H t l) (max (startOf H l) u))
  let P := fun u => ∑ l ∈ range (nSteps H t), Q l u
  have hs (l : ℕ) (hl : l < nSteps H t) : startOf H l ≤ endOf H t l := by
    have hlt := (lt_div_iff₀ hH).mp (Nat.lt_ceil.mp hl)
    exact le_min (mul_le_mul_of_nonneg_right (by simp) hH.le) hlt.le
  have hstep (j : ℕ) (hj : j ∈ range (nSteps h t)) :
      p (L j) (endOf h t j) - p (L j) (startOf h j) = P (endOf h t j) - P (startOf h j) := by
    obtain ⟨hl,ha,hab,hb⟩ := hL j (mem_range.mp hj)
    unfold P
    rw [← sum_sub_distrib,sum_eq_single_of_mem (L j) (mem_range.mpr hl)]
    · unfold Q
      rw [max_eq_right (ha.trans hab), min_eq_right hb, max_eq_right ha, min_eq_right (hab.trans hb)]
    · intro i hi hne
      have hi' := hs i (mem_range.mp hi)
      unfold Q
      rcases lt_or_gt_of_ne hne with hiL|hiL
      · have h₁ : endOf H t i ≤ startOf h j := (omi_regular_before hH hiL).trans ha
        rw [max_eq_right (hi'.trans (h₁.trans hab)), min_eq_left (h₁.trans hab),
          max_eq_right (hi'.trans h₁),min_eq_left h₁,sub_self]
      · have h₁ : endOf h t j ≤ startOf H i := hb.trans (omi_regular_before hH hiL)
        rw [max_eq_left h₁,max_eq_left (hab.trans h₁),sub_self]

  have htel := frame_near_telescope hh ht (fun x => -P x)
  simp only [neg_sub_neg] at htel
  rw [sum_congr rfl hstep, htel]
  unfold P
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  have h₀ : 0 ≤ startOf H l := by unfold startOf; positivity
  have h₁ : endOf H t l ≤ t := min_le_right _ _
  have h₂ := hs l (mem_range.mp hl)
  unfold Q
  rw [max_eq_right (h₂.trans h₁), min_eq_left h₁,max_eq_left h₀,min_eq_right h₂]

end ChaosF.Proofs
