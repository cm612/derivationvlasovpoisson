module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthCompareSum

/-! # The three tests for pairs with large displacement -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
  (Λ : ℝ) (S₀ S : Finset (Fin N))

def pth_large_bad (i j : Fin N) : Prop :=
  ((∃ l, l ≠ j ∧ Ne F L back Z S₀ i l ∧ scRf N ≤ L.I.pr F.E back (Z i) (Z l) ∧
    L.I.pr F.E back (Z i) (Z l) * L.I.pu F.E back (Z i) (Z l) ≤ Λ * (charge N * scTau N / scRf N)) ∨
   (L.I.pr F.E back (Z i) (Z j) ≤ Λ * scRdir N ∨
    L.I.pr F.E back (Z i) (Z j) * L.I.pu F.E back (Z i) (Z j) ≤ Λ * (charge N * scTau N / scRf N))) ∨
  (∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ ∃ l, l ≠ i ∧ l ≠ j ∧ Ne F L back Z S₀ k l ∧
    let y₁ := Λ * scTau N * L.I.pb F.E back (Z k) (Z l)
    scRf N ≤ y₁ ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ y₁)

theorem pth_large_bad_sum {y : Fin N → Fin N → ℝ → Pos} {κ Λ₁ c : ℝ}
    (h : StrongEdges F L back Z y κ Λ Λ₁ c S₀ S)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) (hz₀ : 0 < z) :
    pth_total S (pth_large_bad F L back Z Λ S₀ S)
      (Uw F L back Z y κ z (Icc L.I.b L.T')) ≤ 3 * tiny L c := by
  have hn (i j) : 0 ≤ Uw F L back Z y κ z (Icc L.I.b L.T') i j := by
    unfold Uw charge
    split <;> positivity
  unfold pth_large_bad
  refine (pth_total_union S _ _ _ (fun i _ j _ _ _ => hn i j)).trans ?_
  rw [show 3 * tiny L c = tiny L c + tiny L c + tiny L c by ring]
  refine add_le_add ?_ ?_
  · refine (pth_total_union S _ _ _ (fun i _ j _ _ _ => hn i j)).trans ?_
    refine add_le_add ?_ ?_
    · convert h.third z hz using 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · convert h.partner z hz using 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · convert h.source z hz using 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr (by ext; simp) fun _ _ => rfl

end ChaosF.Proofs
