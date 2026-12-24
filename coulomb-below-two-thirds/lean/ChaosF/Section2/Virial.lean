module

public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Section2.Proofs.VirialMain
public import ChaosF.Section2.VirialDefs

/-! # Part F, Section 2: the projected virial `I:wbglobal` (node F-V1)

Source: `Coulomb-739.tex` L694-735.  "The bound uses only repulsiveness, symmetry and `F_ij ≲ s²ε/(ε+r_ij)²`": it is stated for every force of the class
`General.FlowKernel` with `|K(x)| ≤ A/(ε+|x|)²`.  Part D's version is for its own core and bounds the exterior by the sum of the magnitudes of the pair
accelerations; here, as in the text, by the magnitude of the exterior acceleration.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

/-- **`I:wbglobal`**: `∫ ∑_{i<j} F_ij (1 + |w_ij|/s) dt ≲ k³ s + k E` for an increasing set of at most `k` particles (`i` is a member from the time `entry i` on),
`s² = q/ε`, uniformly in `k`, the length of the interval and the velocities. -/
theorem projected_virial (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Pos → Pos), General.FlowKernel K → ∀ ε : ℝ, 0 < ε → (∀ x, ‖K x‖ ≤ A / (ε + ‖x‖) ^ 2) →
      ∀ N : ℕ, 1 ≤ N → ∀ Z : Config N, Z ∈ General.goodInitial K → ∀ a b : ℝ, a ≤ b → ∀ k : ℕ, 1 ≤ k →
      ∀ entry : Fin N → ℝ, (∀ t ∈ Icc a b, (activeLabels entry t).card ≤ k) →
        (∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ∑ j ∈ (activeLabels entry t).filter (fun j => i < j),
            pairAcceleration K (General.flow K t Z) i j *
              (1 + ‖(General.flow K t Z i).2 - (General.flow K t Z j).2‖ / Real.sqrt (charge N / ε))) ≤
          C * ((k : ℝ) ^ 3 * Real.sqrt (charge N / ε) +
            k * ∫ t in Icc a b, ∑ i ∈ activeLabels entry t, ‖exteriorAcceleration K (activeLabels entry t) (General.flow K t Z) i‖) :=
  ChaosF.Proofs.projected_virial_proof A hA

/-- The core force satisfies the hypothesis: `|K_ε(x)| ≤ 8/(ε+|x|)²`. -/
theorem coreForce_le_softened (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 8 / (ε + ‖x‖) ^ 2 :=
  ChaosF.Proofs.coreForce_le_softened_proof ζ hζ hε x

end ChaosF
