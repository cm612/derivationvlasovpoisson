module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.CoarseHitOccupation

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

/-- The mark issued at launch `a`, transported to launch `b`. -/
noncomputable def pth_omit_launch {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (b a : Bool) (k : Fin N) : Phase :=
  F.E.φ (L.I.from' b) (L.I.from' a) (Z (L.I.from' a) k)

/-- Reissuing a mark at another launch preserves its path and controls its velocity moment. -/
theorem pth_omit_transport {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (hF : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (_ho : L.Ok F Λ) (b a : Bool)
    (k : Fin N) :
    (∀ t ∈ Icc F.α F.θ, F.E.φ t (L.I.from' b) (pth_omit_launch F L Z b a k) =
      F.path (L.I.from' a) (Z (L.I.from' a)) k t) ∧
    1 + ‖(pth_omit_launch F L Z b a k).2‖ ≤ (1 + |Cf|) * (1 + ‖(Z (L.I.from' a) k).2‖) := by
  have h := hF a
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1, h.ok.start, h.env.data.pad_pos],
      by linarith [ht.2, h.ok.stop, h.env.data.pad_pos]⟩
  constructor
  · intro t ht
    exact h.env.flow.comp t (hwin ht) (L.I.from' b) (hwin (hF b).mem)
      (L.I.from' a) (hwin h.mem) _
  · have htime : F.α + (F.θ - F.α) = F.θ := by ring
    have hd := coarse_abs_velocity_drift h.env.data h.env.flow
      (s := L.I.from' a) (α := F.α) (τ := F.θ - F.α)
      (by simpa only [htime] using h.mem) (by simpa only [htime] using hwin)
      (Z (L.I.from' a) k) (L.I.from' b) (by simpa only [htime] using (hF b).mem)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hτ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [eta])
    have hCf : 0 ≤ Cf := h.env.data.C_pos.le
    have hδ : ‖(pth_omit_launch F L Z b a k).2 - (Z (L.I.from' a) k).2‖ ≤ Cf :=
      hd.trans (mul_le_of_le_one_right hCf (h.ok.length.trans hτ))
    have hv := norm_add_le
      ((pth_omit_launch F L Z b a k).2 - (Z (L.I.from' a) k).2) (Z (L.I.from' a) k).2
    rw [sub_add_cancel] at hv
    rw [abs_of_nonneg hCf]
    nlinarith only [hv, hδ, mul_nonneg hCf (norm_nonneg (Z (L.I.from' a) k).2)]

end ChaosF.Proofs
