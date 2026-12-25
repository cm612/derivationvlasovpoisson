module

public import ChaosF.Section7.Proofs.PthOmitCover

/-! # Fine-visit costs for sources in one launch ball -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_short_visits {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N))
    (h : Visits F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (z : ℝ)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) (hz₀ : 0 < z)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Fine F L b X y κ z (Icc L.I.b L.T') i j →
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N)
    (u : Pos) :
    pth_total S (fun i _ => ‖(X i).1 - u‖ ≤ logScale N ^ 3 * L.I.h)
      (Uw F L b X y κ z (Icc L.I.b L.T')) ≤
      Λ ^ 2 * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2)) * (charge N / z) := by
  let Ball := fun i : Fin N => ‖(X i).1 - u‖ ≤ logScale N ^ 3 * L.I.h
  let FinePair := Fine F L b X y κ z (Icc L.I.b L.T')
  let Hit := fun i => ∃ j ∈ S, FinePair i j
  let q := charge N / z
  let U := Uw F L b X y κ z (Icc L.I.b L.T')
  have hq : 0 ≤ q := div_nonneg (by unfold charge; positivity) hz₀.le
  have hrow (i : Fin N) (hi : i ∈ S) : (∑ j ∈ S.erase i, U i j) ≤ Λ * q := by
    have hsub : (S.erase i).filter (FinePair i) ⊆ (S.erase i).filter
        (fun j => ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N) := by
      intro j hj
      obtain ⟨he, hf⟩ := Finset.mem_filter.mp hj
      obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp he
      exact Finset.mem_filter.mpr ⟨he, hd i hi j hjS hne.symm hf⟩
    have hcard : (((S.erase i).filter (FinePair i)).card : ℝ) ≤ Λ :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h.degree i hi)
    have heq : (∑ j ∈ S.erase i, U i j) = ∑ _j ∈ (S.erase i).filter (FinePair i), q := by
      rw [Finset.sum_filter]
      rfl
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hq
  rw [pth_omit_target S U Ball]
  calc
    _ ≤ ∑ i ∈ S.filter Ball, if Hit i then Λ * q else 0 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hiS := (Finset.mem_filter.mp hi).1
      by_cases hhit : Hit i
      · simpa only [ite_eq_left hhit] using hrow i hiS
      · rw [ite_eq_right hhit]
        refine (Finset.sum_eq_zero fun j hj => ?_).le
        have hnot : ¬ FinePair i j :=
          fun hf => hhit ⟨j, Finset.mem_of_mem_erase hj, hf⟩
        exact ite_eq_right hnot
    _ = (((S.filter Ball).filter Hit).card : ℝ) * (Λ * q) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Λ * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2))) * (Λ * q) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hΛ hq)
      rw [Finset.filter_filter]
      exact h.ball z hz u
    _ = _ := by dsimp only [q]; ring

end ChaosF.Proofs
