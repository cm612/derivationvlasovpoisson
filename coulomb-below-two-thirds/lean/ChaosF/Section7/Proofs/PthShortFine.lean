module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.PairCapFast

/-! # A fine visit implies a close reference encounter -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_short_fine {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ κ : ℝ)
    (hP : P.Ok) (hf : ∀ b, F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hρ : scRho N ≤ scRf N) (hκ : 0 ≤ κ) (hκρ : κ * scRho N ≤ scRf N)
    (b : Bool) (i j : Fin N)
    (hQ : 0 < mu F L Z false i j → ∀ t ∈ Icc L.I.b L.T', ‖dzQ F L U (Z L.I.a) i j t‖ ≤ scRho N)
    (z : ℝ) (hz : z ≤ scRho N)
    (hv : Fine F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) (Z (L.I.from' b)) i j t).1‖ ≤ 20 * scRf N := by
  obtain ⟨_, _, t, ht, hy⟩ := hv
  let s := L.I.from' b
  let X := (F.dz s (Z s) i j t).1
  have hFP : F.P.Ok := by rw [(hf b).prof]; exact hP
  have hs : s ≤ L.I.b := by cases b <;> simp [s, Step.from', ho.order]
  have hst : t ∈ Icc s F.θ := ⟨hs.trans ht.1, ht.2.trans ho.stop⟩
  have ha : t ∈ Icc F.α F.θ := ⟨(ho.start.trans ho.order).trans ht.1, hst.2⟩
  have hrad := (mul_le_mul_of_nonneg_left hz hκ).trans hκρ
  have hR : 0 ≤ scRf N := by unfold scRf powScale; positivity
  have hpred : ‖X‖ ≤ 2 * scRf N := by
    have hy' := hy.trans hrad
    unfold yv ypos at hy'
    by_cases hshift : b = true ∨ F.mult L.I.a (Z L.I.a) i j = 0
    · simp only [if_pos hshift, add_zero] at hy'
      exact hy'.trans (by linarith)
    · rw [if_neg hshift] at hy'
      have htri := norm_sub_le (X + dzQ F L U (Z L.I.a) i j t) (dzQ F L U (Z L.I.a) i j t)
      rw [add_sub_cancel_right] at htri
      have hμ : 0 < mu F L Z false i j := by
        change 0 < F.mult L.I.a (Z L.I.a) i j
        refine lt_of_le_of_ne ?_ (Ne.symm fun hzero => hshift (Or.inr hzero))
        unfold Pred.mult
        exact Finset.prod_nonneg fun k _ => mul_nonneg (hFP.χ.range _).1 (hFP.χ.range _).1
      change ‖X + dzQ F L U (Z L.I.a) i j t‖ ≤ scRf N at hy'
      linarith [hQ hμ t ht]
  have herr := (cap_pred_rel_errors s (Z s) P Bs T pad Cf cf (hf b) i j t hst).1
  have htri := norm_sub_le X (X - (F.rel s (Z s) i j t).1)
  rw [sub_sub_cancel] at htri
  change ‖X - (F.rel s (Z s) i j t).1‖ ≤ _ at herr
  exact ⟨t, ha, by linarith⟩

end ChaosF.Proofs
