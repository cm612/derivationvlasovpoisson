module

public import RieszChaos.ProofsB.ZeroSub.ZskGram
public import RieszChaos.Proofs.HSell
public import RieszChaos.ProofsB.ZeroSub.ZskKernelGap

/-! # Backward kernel errors from propagator errors -/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

theorem zsk_gram_gap_hs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A B : E →L[ℝ] E} (hD : IsHilbertSchmidt (B - A)) :
    ∃ h : IsHilbertSchmidt ((1 - A† ∘L A) - (1 - B† ∘L B)),
      hsNorm _ h ≤ (‖A‖ + ‖B‖) * hsNorm (B - A) hD := by
  have hL := hl_isHilbertSchmidt_comp_left (B†) hD
  have hR := hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint hD) A
  have hS := hl_isHilbertSchmidt_add hL hR
  have hEq : (B† ∘L (B - A)) + ((B - A)† ∘L A) =
      (1 - A† ∘L A) - (1 - B† ∘L B) := by
    simp only [map_sub, ← ContinuousLinearMap.mul_def]
    noncomm_ring
  refine ⟨hEq ▸ hS, ?_⟩
  rw [← hsNorm_congr_op hEq hS (hEq ▸ hS)]
  refine (hsNorm_add_le hL hR hS).trans ?_
  have hr := hsNorm_comp_right_le (hl_isHilbertSchmidt_adjoint hD) hR
  have hAdj : hsNorm ((B - A)†) (hl_isHilbertSchmidt_adjoint hD) = hsNorm (B - A) hD :=
    hsNorm_adjoint_eq (B - A) hD
  rw [hAdj] at hr
  have hl := hsNorm_comp_left_le hD hL
  rw [norm_adjoint_eq'] at hl
  calc
    _ ≤ ‖B‖ * hsNorm _ hD + ‖A‖ * hsNorm _ hD := add_le_add hl hr
    _ = _ := by ring

theorem zsk_backward_kernel_gap {g f : ℝ → Phase → ℝ} {s t : ℝ}
    {K L : Phase → Phase → ℝ}
    {A : Lp ℝ 2 (vlasovMeasure g s) →L[ℝ] Lp ℝ 2 (vlasovMeasure g s)}
    {B : Lp ℝ 2 (vlasovMeasure f t) →L[ℝ] Lp ℝ 2 (vlasovMeasure f t)}
    (hg : Measurable (g s)) (hgn : ∀ z, 0 ≤ g s z)
    (hf : Measurable (f t)) (hfn : ∀ z, 0 ≤ f t z)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hKhs : IsHilbertSchmidtKernel (vlasovMeasure g s) K)
    (hLhs : IsHilbertSchmidtKernel (vlasovMeasure f t) L)
    (hA : RepresentsIntegralOperator K (1 - A† ∘L A))
    (hB : RepresentsIntegralOperator L (1 - B† ∘L B))
    (hD : IsHilbertSchmidt (zskExtendPropagator hf hfn B - zskExtendPropagator hg hgn A)) :
    eLpNorm (zsbLift (g s) K - zsbLift (f t) L) 2 volume ≤
      ENNReal.ofReal ((‖zskExtendPropagator hg hgn A‖ + ‖zskExtendPropagator hf hfn B‖) *
        hsNorm _ hD) := by
  obtain ⟨h, heq⟩ := zsk_operator_gap_of_kernel_gap hg hgn hf hfn hK hL hKhs hLhs hA hB
  obtain ⟨h', hb⟩ := zsk_gram_gap_hs hD
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  have hop := congrArg₂ Sub.sub (zsk_extend_gram_defect hg hgn A)
    (zsk_extend_gram_defect hf hfn B)
  exact (hsNorm_congr_op hop h' h).symm.trans_le hb

#print axioms zsk_gram_gap_hs
#print axioms zsk_backward_kernel_gap

end RieszChaos.ProofsB
