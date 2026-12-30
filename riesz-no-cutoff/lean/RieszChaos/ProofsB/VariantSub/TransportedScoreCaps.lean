module

public import RieszChaos.ProofsB.InfoData.PerturbScoreLipschitz

/-! # Score bounds from the first two inverse jets alone -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped InnerProductSpace

theorem variant_transported_score_caps {T A B P : ℝ}
    {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {ψ : ℝ → Phase → Phase}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hg : Differentiable ℝ g) (hpos : ∀ z,0<g z)
    (hTr : ∀ t ∈ fixedTimeInterval T,∀ z,f t z=g (ψ t z))
    (hGrad : ∀ z,‖fderiv ℝ (fun x=>Real.log (g x)) z‖ ≤ B)
    (hLip : ∀ z w,‖fderiv ℝ (fun x=>Real.log (g x)) z-
      fderiv ℝ (fun x=>Real.log (g x)) w‖ ≤ A*‖z-w‖)
    (hReg : ∀ t ∈ fixedTimeInterval T,ContDiff ℝ 2 (ψ t))
    (hJet : ∀ t ∈ fixedTimeInterval T,∀ j,1 ≤ j→j ≤ 2→∀ z,‖iteratedFDeriv ℝ j (ψ t) z‖ ≤ P) :
    FixedBoundedLipschitzOn T (velocityScore f) := by
  have hD (t : ℝ) (ht : t ∈ fixedTimeInterval T) (z : Phase) :
      ‖fderiv ℝ (ψ t) z‖ ≤ P := by
    simpa only [norm_iteratedFDeriv_one] using hJet t ht 1 le_rfl (by omega) z
  have hgLog : Differentiable ℝ (fun z=>Real.log (g z)) := hg.log (fun z=>(hpos z).ne')
  refine ⟨⟨B*P,mul_nonneg hB hP,?_⟩,⟨A*P^2+B*P,by positivity,?_⟩⟩
  · intro t ht z
    have hd : HasFDerivAt (fun w=>Real.log (f t w))
        ((fderiv ℝ (fun w=>Real.log (g w)) (ψ t z)).comp (fderiv ℝ (ψ t) z)) z := by
      simp_rw [hTr t ht]
      exact (hgLog (ψ t z)).hasFDerivAt.comp z (((hReg t ht).differentiable (by norm_num)) z).hasFDerivAt
    have hdual := w1_velocity_score_dual (by rw [hTr t ht]; exact hpos _) hd
    rw [←innerSL_apply_norm (𝕜:=ℝ),hdual]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    apply (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hGrad _) (hD t ht z) (norm_nonneg _) hB)
  · exact w1_transported_score_lipschitz hg hpos hTr hB hA hP hGrad hLip hReg
      (fun t ht z=>⟨hD t ht z,hJet t ht 2 (by omega) le_rfl z⟩)

end RieszChaos.ProofsB
