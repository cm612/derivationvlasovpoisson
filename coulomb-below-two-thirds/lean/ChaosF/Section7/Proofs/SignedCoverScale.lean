module

public import ChaosF.Section7.Proofs.SignedDisjointCover
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- Changing the numerical constant of a coarse certificate does not
change its survivor set, its graph, or its displacement cutoff. -/
theorem signed_coarse_widen {F : Pred} {N : ℕ} {s A Λ Λ' : ℝ}
    {Z : Config N} {S : Finset (Fin N)} (hS : F.Coarse s Z A Λ S) (hΛ : Λ ≤ Λ') :
    F.Coarse s Z A Λ' S := by
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hρ : 0 ≤ scRho N := by unfold scRho powScale; positivity
  have hJ : 0 ≤ jStar N := by unfold jStar charge scRho scRf powScale; positivity
  have hg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
  have hf : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
  have hgz : 0 ≤ gz 16 N := by unfold gz; positivity
  exact ⟨hS.missing.trans (mul_le_mul_of_nonneg_right hΛ hp), hS.closed,
    fun i hi => (hS.comp i hi).trans hΛ, hS.speed,
    fun i hi => (hS.rows i hi).trans hΛ, fun j => (hS.cols j).trans hΛ,
    hS.disp, hS.sumJ.trans (mul_le_mul_of_nonneg_right hΛ (by positivity)),
    hS.sumB.trans (mul_le_mul_of_nonneg_right hΛ (by positivity)),
    hS.sumC.trans (mul_le_mul_of_nonneg_right hΛ (by positivity))⟩

/-- The deterministic induced colouring uses at most `13 Λ²` colours
when the coarse degree bound is `Λ ≥ 1`. -/
theorem signed_cover_color_scale (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ D : ℕ, Λ ≤ (D:ℝ) ∧ (↑(2*D*(D+1)+1) : ℝ) ≤ 13*Λ^2 := by
  let D := ⌈Λ⌉₊
  have h₁ : Λ ≤ (D:ℝ) := Nat.le_ceil _
  have h₂ : (D:ℝ) ≤ Λ+1 := (Nat.ceil_lt_add_one (show 0 ≤ Λ by linarith)).le
  have hD : (D:ℝ) ≤ 2*Λ := by linarith
  have hD' : (D:ℝ)+1 ≤ 3*Λ := by linarith
  have hmul : (D:ℝ)*((D:ℝ)+1) ≤ (2*Λ)*(3*Λ) :=
    mul_le_mul hD hD' (by positivity) (by linarith)
  have hΛ2 : 1 ≤ Λ^2 := by nlinarith
  refine ⟨D,h₁,?_⟩
  push_cast
  nlinarith

end ChaosF.S7
