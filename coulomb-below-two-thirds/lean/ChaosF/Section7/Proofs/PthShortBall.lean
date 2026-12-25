module

public import ChaosF.Section7.Proofs.PthOmitAll
public import ChaosF.Section7.Proofs.ArrOmitTube

/-! # The fine weight in a ball of the starting marks -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_short_ball {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N))
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hf : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (h : Tubes F L b X y κ Λ S) (hv : Visits F L b X y κ Λ S) (hΛ : 0 ≤ Λ)
    (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1) (u : Pos) (r : ℝ)
    (hr : scRf N ≤ r) (hr₁ : r ≤ 2) (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    pth_total S (fun i _ => r = 1 ∨ ‖(X i).1 - u‖ ≤ r) (Ww F L b X y κ z (Icc L.I.b L.T')) ≤
      Λ * (charge N / z ^ 2 + 2 * N * scTau N * r ^ 2) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  by_cases he : r = 1
  · have hsum := pth_omit_all F L b X y κ S hf.two hv z hz
    have hpred : (fun i : Fin N => fun _ : Fin N => r = 1 ∨ ‖(X i).1 - u‖ ≤ r) =
        (fun _ _ => True) := by
      funext i j
      simp [he]
    rw [hpred]
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hΛ)
    rw [he, one_pow, mul_one]
    linarith [div_nonneg hq (sq_nonneg z), mul_nonneg (Nat.cast_nonneg N) hτ.le]
  · let s := L.I.from' b
    let w : Phase := (u, 0)
    let H := fun i => ∃ t ∈ Icc s s,
      ‖(F.path s X i t).1 - (F.E.φ t s w).1‖ ≤ r
    have hs : s ∈ paddedWindow F.E.T pad :=
      ⟨by linarith [hf.ok.start, hf.mem.1, hf.env.data.pad_pos],
        by linarith [hf.ok.stop, hf.mem.2, hf.env.data.pad_pos]⟩
    have hH (i : Fin N) : H i ↔ ‖(X i).1 - u‖ ≤ r := by
      dsimp only [H]
      rw [Icc_self]
      simp only [mem_singleton_iff, exists_eq_left]
      unfold Pred.path
      rw [hf.env.flow.self s hs, hf.env.flow.self s hs]
    have hpred : (fun i : Fin N => fun _ : Fin N => r = 1 ∨ ‖(X i).1 - u‖ ≤ r) =
        (fun i _ => H i) := by
      funext i j
      exact propext (⟨fun hi => (hH i).mpr (hi.resolve_left he), fun hi => Or.inr ((hH i).mp hi)⟩)
    rw [hpred, pth_omit_target]
    exact arr_omit_tube F L b X y κ Λ S h hΛ hτ hτ₁ w r s s hf.mem.1 le_rfl hf.mem.2
      (by rw [sub_self, zero_mul]; exact hτ.le) hr hr₁ z hz

end ChaosF.Proofs
