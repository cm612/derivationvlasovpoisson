module

public import ChaosF.Section7.Proofs.PthCompareSum

/-! # Positive sums on a subset of ordered pairs -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

variable {N : ℕ} (S : Finset (Fin N)) (R : Fin N → Fin N → Prop)

theorem pth_prop_restrict (f : Fin N → Fin N → ℝ) {a : ℝ}
    (hn : ∀ i j, 0 ≤ f i j) (h : ∑ i ∈ S, ∑ j ∈ S.erase i, f i j ≤ a) :
    pth_total S R f ≤ a := by
  refine (pth_total_restrict S R (fun _ _ => True) f (fun _ _ _ => trivial)
    (fun i _ j _ _ _ => hn i j)).trans ?_
  rw [pth_total_all]
  exact h

theorem pth_prop_nonneg (f : Fin N → Fin N → ℝ) (hn : ∀ i j, 0 ≤ f i j) :
    0 ≤ pth_total S R f :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn i j

theorem pth_prop_graph (f E M A J D I H : Fin N → Fin N → ℝ) (C B : ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → f i j ≤
      C * (E i j + M i j + A i j + J i j + 2 * D i j + B * I i j + H i j)) :
    pth_total S R f ≤ C * (pth_total S R E + pth_total S R M + pth_total S R A +
      pth_total S R J + 2 * pth_total S R D + B * pth_total S R I + pth_total S R H) := by
  refine (pth_total_mono S R f (fun i j => C *
    (E i j + M i j + A i j + J i j + 2 * D i j + B * I i j + H i j)) h).trans_eq ?_
  simp only [pth_total_mul, pth_total_add]

end ChaosF.Proofs
