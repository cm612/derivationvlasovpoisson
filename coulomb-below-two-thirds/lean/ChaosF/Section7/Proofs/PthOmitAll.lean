module

public import ChaosF.Section7.Proofs.PthOmitCover
public import ChaosF.Section7.Proofs.PthOmitSparse

/-! # Total fine weight with no restriction on the target -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ : ℝ) (S : Finset (Fin N))

theorem pth_omit_all {Λ : ℝ} (hN : 2 ≤ N) (h : Visits F L b X y κ Λ S)
    (z : ℝ) (hz : z ∈ Icc (F.E.ε N) (scRho N)) :
    pth_total S (fun _ _ => True) (Ww F L b X y κ z (Icc L.I.b L.T')) ≤
      Λ * (N * scTau N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < scBf N := Real.rpow_pos_of_pos hn _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := hε.trans_le hz.1
  have hq : 0 ≤ charge N := by unfold charge; positivity
  apply le_of_mul_le_mul_right _ hz₀
  rw [pth_omit_target S _ (fun _ => True), Finset.filter_true, mul_assoc Λ]
  refine le_trans ?_ (h.sum z hz)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold Ww Uw
  split
  · rename_i hf
    have hs := lt_min one_pos ((half_pos hb).trans_le hf.2.1)
    rw [show charge N / z ^ 2 * z = charge N / z by field_simp]
    exact (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  · simp

end ChaosF.Proofs
