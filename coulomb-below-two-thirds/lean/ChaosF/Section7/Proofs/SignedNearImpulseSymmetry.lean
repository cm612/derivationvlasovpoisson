module
public import ChaosF.Section7.Proofs.SignedNearFar

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6 ChaosF.Proofs

/-- An odd spatial force gives an antisymmetric impulse on two marks,
including the position component with its time weight. -/
theorem signed_kernel_impulse_antisymm {F : Pred} {N : ℕ} (L : Restart N)
    (K : Pos → Pos) (hK : Function.Odd K) (x y : Phase) :
    signedKernelImpulse F L K x y = -signedKernelImpulse F L K y x := by
  have h (t : ℝ) : K ((F.E.φ t L.I.a x).1-(F.E.φ t L.I.a y).1) =
      -K ((F.E.φ t L.I.a y).1-(F.E.φ t L.I.a x).1) := by
    rw [←neg_sub (F.E.φ t L.I.a y).1 (F.E.φ t L.I.a x).1,hK]
  unfold signedKernelImpulse
  simp_rw [h,smul_neg,intervalIntegral.integral_neg]
  rfl

/-- The norm of the physical near residual impulse is symmetric. This
allows the repeated-source test to integrate either of its two marks. -/
theorem signed_near_impulse_norm_symm {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (b : ℝ) (x y : Phase) :
    let D := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    ‖signedKernelImpulse F L D x y‖ = ‖signedKernelImpulse F L D y x‖ := by
  dsimp only
  have hD : Function.Odd (fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u) := by
    intro u
    simp only [xt_out_odd]
    abel
  rw [signed_kernel_impulse_antisymm L _ hD x y,norm_neg]

end ChaosF.S7
