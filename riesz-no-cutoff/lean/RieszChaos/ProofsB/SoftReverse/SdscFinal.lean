module

public import RieszChaos.ProofsB.SoftReverse.SdscFourth
public import RieszChaos.ProofsB.SoftReverse.SdscMean
public import RieszChaos.ProofsB.SoftReverse.SdgRow

/-! # Versions of c1 and c3 with the row bound discharged by `sdg_row` (prefix `sdsc_`)

The row bound `∫ P_{s,t}(z,·)² ≤ C'(t-s)(1+ℓ)` is the theorem `sdg_row`, whose constant depends only on `C`, `C₁`.
So the hypothesis `hrow` of `sdsc_fourth` and `sdsc_mean` is no longer needed. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- **Item (5), first statement, without hypotheses.** Constant depends only on `C` and `C₁`. -/
theorem sdsc_fourth_final (C C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      ∀ N : ℕ, 1 ≤ (N : ℝ) ^ 2 * d ^ 3 →
      ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
        ∫ Z : Config N, (pairKernelAverage (O.P 0 t) Z - pairKernelAverage (O.P 0 s) Z) ^ 4
            ∂(initialProductLaw (g 0) N)
          ≤ C' * ((1 + Real.log (1 / d)) * |t - s|) ^ 2 := by
  obtain ⟨R, hR0, hRow⟩ := sdg_row C C₁
  obtain ⟨C', hC'0, hmain⟩ := sdsc_fourth C C₁ R hC₁ hR0
  exact ⟨C', hC'0, fun d T χ g Φ h O N hN s hs t ht =>
    hmain d T χ g Φ h O (fun a ha b hb hab z => hRow d T χ g Φ h O a ha b hb hab z) N hN s hs t ht⟩

/-- **Item (6), mean term, without hypotheses.** `T₁` depends only on `C₁`; `C'` on `C`, `C₁`. -/
theorem sdsc_mean_final (C₁ : ℝ) (hC₁ : 0 ≤ C₁) :
    ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ C : ℝ, ∃ C' : ℝ, ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)),
      ∀ t ∈ softTimeInterval T, t ≤ T₁ →
        0 ≤ RieszChaos.m (A_t_R O.U t) ∧
          RieszChaos.m (A_t_R O.U t) ≤ C' * t * (1 + Real.log (1 / d)) := by
  obtain ⟨T₁, hT₁, hmean⟩ := sdsc_mean C₁ hC₁
  refine ⟨T₁, hT₁, fun C => ?_⟩
  obtain ⟨R, hR0, hRow⟩ := sdg_row C C₁
  exact ⟨R, fun d T χ g Φ h O t ht htT =>
    hmean C d T χ g Φ h O R (fun a ha b hb hab z => (hRow d T χ g Φ h O a ha b hb hab z).1) t ht htT⟩

end RieszChaos.ProofsB
