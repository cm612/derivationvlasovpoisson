module

public import ChaosF.Section6.Proofs.RestoreReferenceFine

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Two possibly different position maps may use the same fine-force
translation majorant as soon as their pushed laws have density bounds. -/
theorem signed_incr_push_majorant {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (D : Pos → Pos) (X Y : α → Pos)
    (hX : Measurable X) (hY : Measurable Y)
    (G : Pos → ℝ) (hG : Measurable G) (hG₀ : ∀ x, 0≤G x)
    (hdom : ∀ᵐ x ∂μ, ‖D (X x)-D (Y x)‖ ≤ G (X x)+G (Y x))
    (B U : ℝ≥0∞) (hBX : μ.map X ≤ B • volume) (hBY : μ.map Y ≤ B • volume)
    (hU : (∫⁻ y, ENNReal.ofReal (G y)) ≤ U) :
    (∫⁻ x, ENNReal.ofReal ‖D (X x)-D (Y x)‖ ∂μ) ≤ 2*B*U := by
  let H := fun x => ENNReal.ofReal (G x)
  have hHm : Measurable H := ENNReal.measurable_ofReal.comp hG
  have hpull (Z : α → Pos) (hZ : Measurable Z) (hBZ : μ.map Z ≤ B • volume) :
      (∫⁻ x,H (Z x) ∂μ) ≤ B*U := by
    calc
      _ = ∫⁻ y,H y ∂(μ.map Z) := (lintegral_map hHm hZ).symm
      _ ≤ ∫⁻ y,H y ∂(B • volume) := lintegral_mono' hBZ le_rfl
      _ = B*(∫⁻ y,H y) := lintegral_smul_measure B H
      _ ≤ B*U := mul_le_mul' le_rfl hU
  have hp : ∀ᵐ x ∂μ, ENNReal.ofReal ‖D (X x)-D (Y x)‖ ≤ H (X x)+H (Y x) := by
    filter_upwards [hdom] with x hx
    rw [show H (X x)+H (Y x) = ENNReal.ofReal (G (X x)+G (Y x)) from
      (ENNReal.ofReal_add (hG₀ _) (hG₀ _)).symm]
    exact ENNReal.ofReal_le_ofReal hx
  calc
    _ ≤ ∫⁻ x,H (X x)+H (Y x) ∂μ := lintegral_mono_ae hp
    _ = (∫⁻ x,H (X x) ∂μ)+(∫⁻ x,H (Y x) ∂μ) :=
      lintegral_add_left (hHm.comp hX) _
    _ ≤ B*U+B*U := add_le_add (hpull X hX hBX) (hpull Y hY hBY)
    _ = _ := by rw [←two_mul,mul_assoc]

end ChaosF.S7
