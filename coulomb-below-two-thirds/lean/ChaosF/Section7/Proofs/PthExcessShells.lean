module

public import ChaosF.Section7.Proofs.PthCompareCard
public import ChaosF.Section7.Proofs.PthCompareSum
public import ChaosF.Section7.Proofs.PthExcessSlow

/-! # Summing marker excess bounds over dyadic shells -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_excess_shells {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ A B : ℝ) (S : Finset (Fin N)) (hN : 2 ≤ N)
    (hβ : BetaRange F.E.β) (hA : 0 ≤ A) (Q : Fin N → Fin N → Prop)
    (D : Fin N → Fin N → ℝ) (hd : ∀ i j, 0 ≤ D i j) (f : Fin N → Fin N → ℝ)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤ A *
      ∑ z ∈ shells F.E N, Uw F L b X y κ z (Icc L.I.b L.T') i j)
    (hs : ∀ z ∈ Icc (F.E.ε N) (scRho N),
      pth_total S Q (fun i j => Uw F L b X y κ z (Icc L.I.b L.T') i j * D i j) ≤ B) :
    pth_total S Q (fun i j => f i j * D i j) ≤ A * (8 * logScale N) * B := by
  let P := shells F.E N
  let G := fun z i j => Uw F L b X y κ z (Icc L.I.b L.T') i j * D i j
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB : 0 ≤ B := by
    let z := max (F.E.ε N) (scRho N / (2 : ℝ) ^ (0 : ℕ))
    have hz : z ∈ P := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩
    have hzr := pth_work_shell_range F hN hβ z hz
    have hz₀ := hε.trans_le hzr.1
    have hG (i j : Fin N) : 0 ≤ G z i j := by
      dsimp only [G, Uw]
      split
      · exact mul_nonneg (div_nonneg hq hz₀.le) (hd i j)
      · rw [zero_mul]
    exact (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hG i j))).trans (hs z hzr)
  calc
    _ ≤ pth_total S Q (fun i j => A * ∑ z ∈ P, G z i j) := by
      apply pth_total_mono
      intro i hi j hj hij _
      refine (mul_le_mul_of_nonneg_right (hw i hi j hj hij) (hd i j)).trans_eq ?_
      rw [mul_assoc, Finset.sum_mul]
    _ = A * ∑ z ∈ P, pth_total S Q (G z) := by rw [pth_total_mul, pth_total_sum]
    _ ≤ A * ∑ _z ∈ P, B := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z hz => hs z (pth_work_shell_range F hN hβ z hz)) hA
    _ = A * (P.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pth_compare_card F hN hβ) hA) hB

theorem pth_excess_slow_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S₀ S : Finset (Fin N))
    (hN : 2 ≤ N) (_hl : L.Outer ∨ L.InnerL) (_ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (hh' : 0 < L.h') (_hd : 0 < L.I.d) (hΛ : 0 ≤ Λ) (h : MarkSums F L b X y κ Λ S₀ S)
    (_hv : Visits F L b X y κ Λ S) (_hsub : S ⊆ S₀)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    let U := Uw F L b X y κ z (Icc L.I.b L.T')
    L.h' / scTau N * pth_total S (fun _ _ => True) (fun i j => U i j *
      (if L.Outer then ((((S.erase i).erase j).filter fun k =>
        Marked' F L b X i k ∧ (SlowAt F L b X S₀ i ∨ SlowAt F L b X S₀ k)).card : ℝ) else 0)) ≤
      Λ * (2 * (powScale (-100) N * (likelihoodScale N * L.I.h))) := by
  intro U
  let R := L.h' / scTau N
  let B := N * scTau N * scRho N * L.f' * (scum N ^ 3 + N * L.I.h * L.I.d ^ 2 * scum N ^ 4)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 ≤ R := div_nonneg hh'.le (Real.rpow_nonneg hn.le _)
  rw [pth_total_all]
  by_cases ho : L.Outer
  · simp only [ite_eq_left ho]
    calc
      _ ≤ R * (Λ * B) := mul_le_mul_of_nonneg_left (h.slow ho z hz) hR
      _ = Λ * (R * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pth_excess_slow hN L ho) hΛ
  · simp only [ite_eq_right ho, mul_zero, Finset.sum_const_zero]
    unfold powScale likelihoodScale
    positivity

end ChaosF.Proofs
