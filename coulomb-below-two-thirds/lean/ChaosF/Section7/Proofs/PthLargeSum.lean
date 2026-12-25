module

public import ChaosF.Section7.Proofs.PthLargeBoth
public import ChaosF.Section7.Proofs.PthWorkShell

@[expose] public section

namespace ChaosF.Proofs
open S6 S7 Set Classical

private theorem pth_large_total_ite {N : ℕ} (S : Finset (Fin N))
    (R Q : Fin N → Fin N → Prop) [DecidableRel Q] (g : Fin N → Fin N → ℝ) :
    pth_total S R (fun i j => if Q i j then g i j else 0) =
      pth_total S (fun i j => R i j ∧ Q i j) g := by
  simp only [pth_total, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hr : R i j <;> simp [hr]

/-- The bad-pair tests control the full cost of the nonregular pairs on one array. -/
theorem pth_large_sum {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (b : Bool) (κ Λ Λ₁ c A K e : ℝ)
    (hp : F.P.Ok) {Λ₀ : ℝ} (ho : L.Ok F Λ₀) (hN : 2 ≤ N) (hβ : BetaRange F.E.β)
    (h : StrongEdges F L b (Z (L.I.from' b)) (yv F L Z U b) κ Λ Λ₁ c S₀ S) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 < S7.mk F L Z b i j →
      ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S i j →
      ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S j i → RegPair F L Z K e S i j) :
    pth_total S (fun i j => ¬ RegPair F L Z K e S i j) (pth_pair_cost F L Z U b) ≤
      A * ∑ _z ∈ shells F.E N, 6 * tiny L c := by
  let X := Z (L.I.from' b)
  let R := fun i j => ¬ RegPair F L Z K e S i j
  let Bad := pth_large_bad F L b X Λ S₀ S
  let Q := fun i j => Bad i j ∨ Bad j i
  let f := fun z => Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T')
  let g := fun i j => A * ∑ z ∈ shells F.E N, f z i j
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hz z (hz : z ∈ shells F.E N) := pth_work_shell_range F hN hβ z hz
  have hf z (hz₀ : 0 < z) i j : 0 ≤ f z i j := by
    dsimp only [f, Uw]
    unfold charge
    split <;> positivity
  have hm i j : S7.mu F L Z b i j ∈ Icc (0 : ℝ) 1 := cap_mult_unit _ _ hp i j
  have hk i j : S7.mk F L Z b i j ∈ Icc (0 : ℝ) 1 := pi_mark_unit _ _ hp _ ho.em_mem i j
  calc
    _ ≤ pth_total S R (fun i j => if Q i j then g i j else 0) := by
      apply pth_total_mono
      intro i hi j hj hij hn
      unfold pth_pair_cost
      split_ifs with hb
      · have hweight : S7.mu F L Z b i j * S7.mk F L Z b i j ≤ 1 :=
          (mul_le_mul_of_nonneg_right (hm i j).2 (hk i j).1).trans
            (by simpa only [one_mul] using (hk i j).2)
        exact (mul_le_of_le_one_left (abs_nonneg _) hweight).trans (hw i hi j hj hij)
      · have hk₀ : S7.mk F L Z b i j = 0 := by
          apply le_antisymm _ (hk i j).1
          exact le_of_not_gt fun hm => hn (hr i hi j hj hij hm
            (fun hbad => hb (Or.inl hbad)) (fun hbad => hb (Or.inr hbad)))
        rw [hk₀, mul_zero, zero_mul]
    _ = pth_total S (fun i j => R i j ∧ Q i j) g := pth_large_total_ite S R Q g
    _ ≤ pth_total S Q g := by
      apply pth_total_restrict S _ _ g (fun _ _ hq => hq.2)
      exact fun i _ j _ _ _ => mul_nonneg hA
        (Finset.sum_nonneg fun z hmem => hf z (hε.trans_le (hz z hmem).1) i j)
    _ = A * ∑ z ∈ shells F.E N, pth_total S Q (f z) := by
      unfold g
      rw [pth_total_mul, pth_total_sum S Q _ f]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z hmem =>
      pth_large_both F L Z U S₀ S b κ Λ Λ₁ c h z (hz z hmem) (hε.trans_le (hz z hmem).1)) hA

end ChaosF.Proofs
