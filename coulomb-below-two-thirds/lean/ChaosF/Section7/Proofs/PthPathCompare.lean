module

public import ChaosF.Section7.Proofs.PthPathOrientation
public import ChaosF.Section7.Proofs.PthUnclipped
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section

namespace ChaosF.Proofs
open Set
open ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

/-- The relative forecast is the difference of the two oriented forecasts, with the variation
inserted only at the forward launch. -/
private theorem pth_yv_sub {F : Pred} {N : ℕ} (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (i j : Fin N) (t : ℝ) (hpos : 0 < mu F L Z false i j) :
    yv F L Z U false i j t - yv F L Z U true i j t =
      ((F.pred L.I.a (Z L.I.a) i j t).1 + shiftQ F L U (Z L.I.a) i j t -
        (F.pred L.I.b (Z L.I.b) i j t).1) -
      ((F.pred L.I.a (Z L.I.a) j i t).1 + shiftQ F L U (Z L.I.a) j i t -
        (F.pred L.I.b (Z L.I.b) j i t).1) := by
  have hne : F.mult L.I.a (Z L.I.a) i j ≠ 0 := hpos.ne'
  simp only [yv, Bool.false_eq_true, false_or, hne, ite_false, true_or, ite_true, add_zero,
    ypos, Step.from', Pred.dz, Prod.fst_sub, dzQ]
  abel

/-- Add the two oriented estimates. The physical partner impulse contributes once per orientation. -/
theorem pth_path_both {F : Pred} {N : ℕ} (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
    (hsetup : ∀ back, F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hdata : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    {i j : Fin N} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) (hact : Active F L Z i j)
    (hden : ∀ back, F.den (L.I.from' back) (Z (L.I.from' back)) i j = 1 ∧
      F.den (L.I.from' back) (Z (L.I.from' back)) j i = 1)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T') (back : Bool) :
    ‖yv F L Z U false i j t - yv F L Z U true i j t‖ ≤
      L.ℓ * (stepRem F L Z back Finset.univ i j + stepRem F L Z back Finset.univ j i +
        sufDiff F L Z U Finset.univ i j + sufDiff F L Z U Finset.univ j i +
        if back then pastDiff F L Z Finset.univ i j + pastDiff F L Z Finset.univ j i else 0) +
      2 * dirImp F L Z i j t := by
  have hrev : Active F L Z j i := by
    intro s
    have h := hact s
    unfold mu mk at h ⊢
    simpa only [cap_mult_symm _ _ j i, cap_mark_symm _ _ _ j i] using h
  have h₁ := pth_path_orientation L Z U P Bs T pad Cf cf χ hsetup hdata hi hj hij hact t ht back
    (hden false).1 (hden true).1
  have h₂ := pth_path_orientation L Z U P Bs T pad Cf cf χ hsetup hdata hj hi hij.symm hrev t ht back
    (hden false).2 (hden true).2
  rw [pth_yv_sub L Z U i j t (hact false).1]
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [pth_dirImp_symm L Z i j t]
  cases back <;> simp <;> ring

/-- The two path forecasts are controlled by the physical step, the change on the suffix,
and the direct partner impulse. -/
theorem pth_path_diff (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) :
    AlongPath P Bs T pad Cf cf χ fun F L Z U _ _ _ _ _ _ S =>
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Active F L Z i j → ∀ t ∈ Icc L.I.b L.T', ∀ back,
        ‖yv F L Z U false i j t - yv F L Z U true i j t‖ ≤
          L.ℓ * (stepRem F L Z back Finset.univ i j + stepRem F L Z back Finset.univ j i +
            sufDiff F L Z U Finset.univ i j + sufDiff F L Z U Finset.univ j i +
            if back then pastDiff F L Z Finset.univ i j + pastDiff F L Z Finset.univ j i else 0) +
          2 * dirImp F L Z i j t := by
  have hunclip := pth_unclipped P Bs T pad Cf cf χ hP hχ
  unfold AlongPath at hunclip ⊢
  intro c₀ Cl ml m₁ hc₀
  obtain ⟨K₀, c₂, hc₂, hconst⟩ := hunclip c₀ Cl ml m₁ hc₀
  refine ⟨K₀, c₂, hc₂, ?_⟩
  intro K hK c' hc'
  obtain ⟨κ₀, Ct₀, mt₀, htest⟩ := hconst K hK c' hc'
  refine ⟨κ₀, Ct₀, mt₀, ?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨C, c, hC, hc, m, N₀, hpath⟩ := htest κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  refine ⟨C, c, hC, hc, m, N₀, ?_⟩
  intro F N L Z U S₀ S hN hsetup hdata i hi j hj hij hact t ht back
  have hden s := hpath F N L Z U S₀ S hN hsetup hdata s i hi j hj hij (hact s).1
  exact pth_path_both L Z U P Bs T pad Cf cf χ hsetup hdata hi hj hij hact hden t ht back

end ChaosF.Proofs
