module

public import RieszChaos.ProofsB.InfoData.PerturbScoreAlgebra

/-! # The encounter score modulus needs only the first inverse-flow jet -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped RealInnerProductSpace

/-- The score difference between a transported point and a fixed
initial phase reference is bounded by the movement of the inverse
point and the first inverse-jet deviation. -/
theorem dense_short_score_modulus {f : ℝ→Phase→ℝ} {t : ℝ} {z w : Phase}
    {ψ : Phase→Phase} {J : Phase→L[ℝ] Phase} {A B E P : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpos : ∀ q,0 < f 0 q) (htpos : 0 < f t z)
    (htransport : (fun q=>f t q)=(fun q=>f 0 (ψ q)))
    (hlog : Differentiable ℝ (fun q=>Real.log (f 0 q)))
    (hgrad : ‖fderiv ℝ (fun q=>Real.log (f 0 q)) (ψ z)‖ ≤ B)
    (hgradLip : ‖fderiv ℝ (fun q=>Real.log (f 0 q)) (ψ z)-
      fderiv ℝ (fun q=>Real.log (f 0 q)) w‖ ≤ A*‖ψ z-w‖)
    (hψ : HasFDerivAt ψ J z) (hJ : ‖J-ContinuousLinearMap.id ℝ Phase‖ ≤ E)
    (hP : ‖ψ z-w‖ ≤ P) :
    ‖velocityScore f t z-velocityScore f 0 w‖ ≤ A*P+B*E := by
  let S (q : Phase) := fderiv ℝ (fun q=>Real.log (f 0 q)) q
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  have hdt : HasFDerivAt (fun q=>Real.log (f t q)) ((S (ψ z)).comp J) z := by
    simp_rw [show ∀ q,f t q=f 0 (ψ q) from congrFun htransport]
    exact (hlog (ψ z)).hasFDerivAt.comp z hψ
  have h₀ := w1_velocity_score_dual (hpos w) (hlog w).hasFDerivAt
  have ht := w1_velocity_score_dual htpos hdt
  have he : innerSL ℝ (velocityScore f t z-velocityScore f 0 w) =
      (((S (ψ z)).comp (J-ContinuousLinearMap.id ℝ Phase))+(S (ψ z)-S w)).comp I := by
    rw [map_sub,ht,h₀]
    ext v
    simp [ContinuousLinearMap.comp_apply,map_sub,S,I]
  rw [← innerSL_apply_norm (𝕜:=ℝ),he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans ?_
  refine (norm_add_le _ _).trans ?_
  have hterm₁ := (ContinuousLinearMap.opNorm_comp_le (S (ψ z)) (J-ContinuousLinearMap.id ℝ Phase)).trans
    (mul_le_mul hgrad hJ (norm_nonneg _) hB)
  have hterm₂ := hgradLip.trans (mul_le_mul_of_nonneg_left hP hA)
  exact (add_le_add hterm₁ hterm₂).trans_eq (add_comm _ _)

end RieszChaos.ProofsB
