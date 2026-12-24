module

public import ChaosF.Section7.Proofs.SignedPairImpulse
public import ChaosF.Section7.Proofs.SignedNearKernel

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6

/-- Integrate a single contribution to both components of the forward
impulse, with the original linear weight in the first component. -/
noncomputable def signedKernelImpulse (F : Pred) {N : ℕ} (L : Restart N)
    (K : Pos → Pos) (z z' : Phase) : Phase :=
  let U := fun t => charge N • K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
  (∫ t in L.I.a..L.I.b, ((L.I.b-t)/L.I.h) • U t, ∫ t in L.I.a..L.I.b, U t)

theorem signed_pair_impulse_kernel (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (z z' : Phase) :
    signedPairImpulse F L χ z z' =
      signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) (rr L)) z z' := rfl

/-- The smooth radius split is exact in both forward impulse coordinates.
It leaves both source lists, as well as the reference-field term, intact. -/
theorem signed_kernel_impulse_diff {F : Pred} {N : ℕ} (L : Restart N)
    (K R : Pos → Pos) (z z' : Phase)
    (hK : let U := fun t => charge N • K ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
      IntervalIntegrable U volume L.I.a L.I.b ∧
      IntervalIntegrable (fun t => ((L.I.b-t)/L.I.h) • U t) volume L.I.a L.I.b)
    (hR : let U := fun t => charge N • R ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
      IntervalIntegrable U volume L.I.a L.I.b ∧
      IntervalIntegrable (fun t => ((L.I.b-t)/L.I.h) • U t) volume L.I.a L.I.b) :
    signedKernelImpulse F L (fun x => K x-R x) z z' =
      signedKernelImpulse F L K z z'-signedKernelImpulse F L R z z' := by
  apply Prod.ext <;> unfold signedKernelImpulse <;> dsimp only [Prod.fst_sub,Prod.snd_sub]
  · simp_rw [smul_sub]
    exact intervalIntegral.integral_sub hK.2 hR.2
  · simp_rw [smul_sub]
    exact intervalIntegral.integral_sub hK.1 hR.1

end ChaosF.S7
