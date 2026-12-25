module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProbeProduct
public import ChaosF.Section6.Proofs.RestoreFixedTime

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

/-- Reassemble the full offset-pair law after a bound has been
proved on each conditional left-offset product. -/
theorem signed_restore_condition {n : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (g : Fin n → Pos → ℝ≥0∞) (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
    (ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (ν i)]
    (D : {e // p e} → (Fin n → Pos × Pos) → Pos) (hD : ∀ e, Measurable (D e))
    (G : {e // p e} → Pos → ℝ≥0∞) (hG : ∀ e, Measurable (G e))
    (B : ℝ≥0∞) (R : ℝ)
    (hcond : ∀ (u : {e // ¬p e} → Pos) (v : Fin n → Pos),
      (∫⁻ x, ∏ e : {e // p e}, G e (D e (probeAssemble p x u v))
        ∂(Measure.pi fun e : {e // p e} => volume.withDensity (g e.1))) ≤
        ∏ e : {e // p e}, B*(ENNReal.ofReal (4/R))^3 * ∫⁻ y,G e y) :
    (∫⁻ ω, ∏ e : {e // p e}, G e (D e ω)
      ∂(Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))) ≤
      ∏ e : {e // p e}, B*(ENNReal.ofReal (4/R))^3 * ∫⁻ y,G e y := by
  let H (ω : Fin n → Pos × Pos) := ∏ e : {e // p e}, G e (D e ω)
  have hHm : Measurable H := Finset.measurable_prod _ fun e _ => (hG e).comp (hD e)
  letI : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)) := hp
  exact probe_condition p _ ν H hHm _ hcond

end ChaosF.S7
