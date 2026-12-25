module

public import ChaosF.Section7.Proofs.PthWorkWeight

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

/-- Below the speed cutoff the score coefficient vanishes. -/
theorem pth_work_coef_eq_zero {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (i j : Fin N) (back : Bool) (hP : F.P.Ok) (hb : 0 < scBf N)
    (hs : pth_work_speed F L Z i j back ≤ scBf N) (t : ℝ) :
    F.coef (L.I.from' back) (Z (L.I.from' back)) i j t = 0 := by
  have hω : F.P.ω (pth_work_speed F L Z i j back / scBf N) = 0 :=
    hP.ω.2.2.1 _ ((div_le_one hb).mpr hs)
  unfold Pred.coef
  change F.P.ω (pth_work_speed F L Z i j back / scBf N) • _ = 0
  rw [hω, zero_smul]

/-- If both launches lie below the speed cutoff, the difference of the works vanishes. -/
theorem pth_work_slow {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (i j : Fin N) (hP : F.P.Ok) (hb : 0 < scBf N)
    (hs : ∀ b, pth_work_speed F L Z i j b ≤ scBf N)
    (hy : ∀ b, ContinuousOn (yv F L Z U b i j) (Icc L.I.b L.T'))
    (hδ : 0 ≤ dvv F L Z i + dvv F L Z j) (hz : ∀ z ∈ shells F.E N, 0 < z)
    {C κ : ℝ} (hC : 0 ≤ C) :
    |pairWork F L Z U false i j - pairWork F L Z U true i j| ≤
      C * ∑ z ∈ shells F.E N, ∑ b : Bool, pth_work_weight F L Z U i j κ z b := by
  have hwork (b : Bool) : pairWork F L Z U b i j = 0 := by
    rw [pth_work_pair]
    have he (t : ℝ) : pth_work_fn F L Z U i j b t = 0 := by
      unfold pth_work_fn
      rw [pth_work_coef_eq_zero F L Z i j b hP hb (hs b) t, inner_zero_right, mul_zero]
    simp only [he, integral_zero]
  rw [hwork false, hwork true, sub_self, abs_zero]
  exact mul_nonneg hC (Finset.sum_nonneg fun z hz' => Finset.sum_nonneg fun b _ =>
    pth_work_weight_nonneg F L Z U i j κ z b (hz z hz') hδ hy)

end ChaosF.Proofs
