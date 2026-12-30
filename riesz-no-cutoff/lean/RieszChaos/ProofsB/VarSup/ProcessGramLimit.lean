module

public import RieszChaos.Proofs.HSell

@[expose] public section

open Filter RieszChaos.Proofs
open scoped Topology InnerProduct

namespace RieszChaos.ProofsB

/-- Hilbert–Schmidt convergence of the differences, together with operator
norm convergence, implies Hilbert–Schmidt convergence of the Gram differences. -/
theorem varSup_gram_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) (V : ℕ → E →L[ℝ] E)
    (hd : ∀ r, IsHilbertSchmidt (V r - U))
    (hl : Tendsto (fun r => hsNorm _ (hd r)) atTop (𝓝 0))
    (ho : Tendsto V atTop (𝓝 U)) :
    ∃ h : ∀ r, IsHilbertSchmidt ((V r)† ∘L V r - U† ∘L U),
      Tendsto (fun r => hsNorm _ (h r)) atTop (𝓝 0) := by
  let D (r : ℕ) := V r - U
  let X (r : ℕ) := (V r)† ∘L D r
  let Y (r : ℕ) := (D r)† ∘L U
  have hX (r : ℕ) : IsHilbertSchmidt (X r) := hl_isHilbertSchmidt_comp_left _ (hd r)
  have hY (r : ℕ) : IsHilbertSchmidt (Y r) :=
    hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint (hd r)) U
  have heq (r : ℕ) : (V r)† ∘L V r - U† ∘L U = X r + Y r := by
    dsimp only [X, Y, D]
    rw [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  have h (r : ℕ) : IsHilbertSchmidt ((V r)† ∘L V r - U† ∘L U) := by
    rw [heq]
    exact hl_isHilbertSchmidt_add (hX r) (hY r)
  obtain ⟨_, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hnorm (A : E →L[ℝ] E) (hA : IsHilbertSchmidt A) : hsNorm A hA = ‖hlJ e A‖ := by
    apply (sq_eq_sq₀ (hsNorm_nonneg _ _) (norm_nonneg _)).mp
    rw [hsNorm_sq, hl_norm_sq_basis hA e (hsBasis A hA), hl_norm_sq hA, hsNormSq_eq_tsum]
  have hbound (r : ℕ) :
      hsNorm ((V r)† ∘L V r - U† ∘L U) (h r) ≤
        ‖V r‖ * hsNorm (D r) (hd r) + hsNorm (D r) (hd r) * ‖U‖ := by
    rw [hnorm, heq, hl_add (hX r) (hY r)]
    have hx : ‖hlJ e (X r)‖ ≤ ‖V r‖ * hsNorm (D r) (hd r) := by
      rw [hnorm]
      simpa only [ContinuousLinearMap.adjoint.norm_map] using
        hl_norm_comp_left ((V r)†) (hd r) e
    have hy : ‖hlJ e (Y r)‖ ≤ hsNorm (D r) (hd r) * ‖U‖ := by
      rw [hnorm]
      calc
        _ ≤ ‖hlJ e ((D r)†)‖ * ‖U‖ :=
          hl_norm_comp_right (hl_isHilbertSchmidt_adjoint (hd r)) U e
        _ = _ := by
          congr 1
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hl_norm_sq_adjoint (hd r) e)
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  refine ⟨h, squeeze_zero (fun r => hsNorm_nonneg _ (h r)) hbound ?_⟩
  simpa using (ho.norm.mul hl).add (hl.mul_const ‖U‖)

end RieszChaos.ProofsB
