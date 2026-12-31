module

public import RieszChaos.ProofsB.Cut.MovingResidual
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The coordinate Newton generator is the full phase derivative in the
Newton direction. -/
theorem cut_asm_newton_jet {N : ℕ} {α : ℝ} {Z : Config N}
    {F : Config N → Phase} (hF : DifferentiableAt ℝ F Z) :
    S10.phaseNewtonGenerator α N Z F = fderiv ℝ F Z (RieszChaos.rieszParticleField α Z) := by
  let V := RieszChaos.rieszParticleField α Z
  have hV (k : Fin N) : V k = (velocity (Z k), S10.newtonAccel α N Z k) := by
    unfold V RieszChaos.rieszParticleField RieszChaos.rieszAcceleration S10.newtonAccel
    rw [one_div]
    rfl
  have hpart (k : Fin N) :
      fderiv ℝ (fun z => F (Function.update Z k z)) (Z k) (V k) =
        fderiv ℝ F Z (Pi.single k (V k)) := by
    have he : Function.update Z k (Z k) = Z := Function.update_eq_self k Z
    have hF' : HasFDerivAt F (fderiv ℝ F Z) (Function.update Z k (Z k)) := by
      rw [he]
      exact hF.hasFDerivAt
    have hD := hF'.comp (Z k) (hasFDerivAt_update Z (i := k) (Z k))
    change HasFDerivAt (F ∘ fun z => Function.update Z k z) _ (Z k) at hD
    change fderiv ℝ (F ∘ fun z => Function.update Z k z) (Z k) (V k) = _
    rw [hD.fderiv,ContinuousLinearMap.comp_apply]
    apply congrArg (fderiv ℝ F Z)
    funext a
    by_cases hk : a = k
    · subst a
      simp [ContinuousLinearMap.pi_apply]
    · simp [Pi.single_eq_of_ne hk,ContinuousLinearMap.pi_apply]
  unfold S10.phaseNewtonGenerator
  simp_rw [← hV,hpart]
  rw [← map_sum]
  change (fderiv ℝ F Z) (∑ k : Fin N, Pi.single k (V k)) = (fderiv ℝ F Z) V
  apply congrArg (fderiv ℝ F Z)
  funext a
  rw [Finset.sum_apply]
  change (∑ b : Fin N, Pi.single b (V b) a) = V a
  classical
  have he (b : Fin N) : (Pi.single b (V b) : Config N) a = if b = a then V a else 0 := by
    by_cases hb : b = a
    · subst b
      simp
    · rw [ite_eq_right hb, Pi.single_eq_of_ne (show a ≠ b from fun h => hb h.symm)]
  simp_rw [he]
  simp

end RieszChaos.ProofsB
