module

public import RieszChaos.ProofsB.VarSup.ProcessInverseFrame
public import RieszChaos.ProofsB.VarSup.ProcessDysonSpace

@[expose] public section

namespace RieszChaos.ProofsB

/-- Pullback by the backward characteristic preserves the uniform spatial derivative
bound and the Lipschitz bound in terminal time. -/
theorem varSup_physical_space {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha) (D : LinearisedData α T f)
    (φ : ProcessTest f T) (A : VarSupSourceBounds (varSupDysonSource D φ) T) :
    let a := fun (t s : ℝ) (x : Phase) => dysonSol α f D.Φ φ t s (D.Φ 0 s x)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ processTimeInterval T, ∀ s ∈ processTimeInterval T, s ≤ t →
        ContDiff ℝ 1 (a t s) ∧ ∀ x, ‖fderiv ℝ (a t s) x‖ ≤ C) ∧
      (∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T, ∀ s ∈ processTimeInterval T,
        s ≤ u → s ≤ v → ∀ x, ‖fderiv ℝ (a u s) x - fderiv ℝ (a v s) x‖ ≤ C * dist u v) := by
  let a := fun (t s : ℝ) (x : Phase) => dysonSol α f D.Φ φ t s (D.Φ 0 s x)
  obtain ⟨B, hB, hspace, hterm⟩ := varSup_dyson_space hf h1 hm D φ A
  obtain ⟨L, hL, hΦ⟩ := varSup_inverse_frame hf D
  have hder (t : ℝ) (ht : t ∈ processTimeInterval T)
      (s : ℝ) (hs : s ∈ processTimeInterval T) (hst : s ≤ t) (x : Phase) :
      fderiv ℝ (a t s) x =
        (fderiv ℝ (dysonSol α f D.Φ φ t s) (D.Φ 0 s x)).comp (fderiv ℝ (D.Φ 0 s) x) :=
    fderiv_comp x ((hspace t ht s hs hst).1.differentiable (by norm_num) _)
      ((hΦ s hs).1.differentiable (by norm_num) _)
  refine ⟨B * L, mul_nonneg hB hL, ?_, ?_⟩
  · intro t ht s hs hst
    refine ⟨(hspace t ht s hs hst).1.comp (hΦ s hs).1, fun x => ?_⟩
    change ‖fderiv ℝ (a t s) x‖ ≤ B * L
    rw [hder t ht s hs hst x]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hspace t ht s hs hst).2 (D.Φ 0 s x)) ((hΦ s hs).2 x)
        (norm_nonneg _) hB)
  · intro u hu v hv s hs hsu hsv x
    change ‖fderiv ℝ (a u s) x - fderiv ℝ (a v s) x‖ ≤ B * L * dist u v
    rw [hder u hu s hs hsu x, hder v hv s hs hsv x, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ (B * dist u v) * L :=
        mul_le_mul (hterm u hu v hv s hs hsu hsv (D.Φ 0 s x)) ((hΦ s hs).2 x)
          (norm_nonneg _) (mul_nonneg hB dist_nonneg)
      _ = _ := by ring

end RieszChaos.ProofsB
