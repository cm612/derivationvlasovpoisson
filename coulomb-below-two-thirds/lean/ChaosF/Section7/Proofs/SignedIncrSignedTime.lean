module

public import ChaosF.Section7.Proofs.SignedIncrAbsoluteAssembly

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- The signed conditional estimate pays the encounter window only
after taking the one-coordinate signed mean. -/
theorem signed_incr_signed_from_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] [SigmaFinite μ]
    (τ : Measure ℝ) [SigmaFinite τ] (G : (X×Y)×ℝ → ℝ) (hG : Measurable G)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (C B L q R V w δ Aabs : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (hR : 0<R) (hV : 0 ≤ V) (hw : 0<w) (hδ : 0 ≤ δ) (hA : 0 ≤ Aabs)
    (hvol : τ J ≤ ENNReal.ofReal (B*R/w))
    (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν,
      Integrable (fun x => G ((x,y),t)) μ ∧
      (∫ x, |G ((x,y),t)| ∂μ) ≤ J.indicator (fun _ => Aabs) t)
    (hs : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν,
      |∫ x, G ((x,y),t) ∂μ| ≤ J.indicator (fun _ => C*L*(q/R^3*V)*w*δ) t) :
    |∫ xy, (∫ t, G (xy,t) ∂τ) ∂(μ.prod ν)| ≤ (C*B)*L*(q/R^2*V)*δ := by
  let K := C*L*(q/R^3*V)*w*δ
  have hK : 0 ≤ K := by unfold K; positivity
  have hJf : τ J ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hreal : τ.real J ≤ B*R/w := by
    rw [Measure.real,←ENNReal.toReal_ofReal (by positivity : 0 ≤ B*R/w)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hi := signed_incr_time_integrable μ ν τ G hG J hJ hJf Aabs hA hf
  calc
    _ ≤ K*τ.real J := signed_incr_signed_time_assembly μ ν τ G hi J hJ hJf K hs
    _ ≤ K*(B*R/w) := mul_le_mul_of_nonneg_left hreal hK
    _ = _ := by unfold K; field_simp [hR.ne',hw.ne'] <;> ring

end ChaosF.S7
