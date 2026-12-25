module

public import ChaosF.Section7.Proofs.ArrRepeatFirst
public import ChaosF.Section7.Proofs.ArrRepeatSecond

/-! # Repeated labels in the propagation sums -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_repeated_sum (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E back (Z i) (Z j)), Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * bn F L back Z S₀ i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k ≤ Λ₁ * scTau L.nn ^ 2 ∧
      ∑ i ∈ S, ∑ j ∈ S.erase i, Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j * ∑ k ∈ (S.erase i).erase j, Tw F L back Z (Icc F.α F.θ) i k * (bn F L back Z S₀ i k + bn F L back Z S₀ j k) ≤
        Λ₁ * (scTau L.nn * (scTau L.nn + scTau L.nn * L.I.h / scRf L.nn)) := by
  refine arr_join (arr_repeat_first P hP Bs T pad Cf cf κ (a+1) hκ (by linarith))
    (arr_repeat_second P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)) ?_
  intro N _ F L b Z Λ A B C c d S₀ S _ hh _ _ _ _ _ _ _ ha' hb' h₁ h₂ z hz
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hr : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨(h₁ z hz).trans (mul_le_mul_of_nonneg_right ha' (sq_nonneg _)),
    (h₂ z hz).trans (mul_le_mul_of_nonneg_right hb'
      (by change 0 ≤ scTau N*(scTau N+scTau N*L.I.h/scRf N); positivity))⟩

end ChaosF.Proofs
