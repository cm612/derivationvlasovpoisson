module

public import ChaosF.Section7.Proofs.SignedIncrTimeIntegrable

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- A spatial absolute-moment bound proportional to speed cancels the
inverse-speed cost of the common encounter window. -/
theorem signed_incr_absolute_from_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] [SigmaFinite μ]
    (τ : Measure ℝ) [SigmaFinite τ] (G : (X×Y)×ℝ → ℝ) (hG : Measurable G)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (C B L q R V w : ℝ) (hC : 0≤C) (hB : 0≤B) (hL : 0≤L)
    (hq : 0≤q) (hR : 0<R) (hV : 0≤V) (hw : 0<w)
    (hvol : τ J ≤ ENNReal.ofReal (B*R/w))
    (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν,
      Integrable (fun x => G ((x,y),t)) μ ∧
      (∫ x, |G ((x,y),t)| ∂μ) ≤
        J.indicator (fun _ => C*L*(q/R^3*V)*w) t) :
    (∫ xy, |∫ t, G (xy,t) ∂τ| ∂(μ.prod ν)) ≤ (C*B)*L*(q/R^2*V) := by
  let K := C*L*(q/R^3*V)*w
  have hK : 0≤K := by unfold K; positivity
  have hJf : τ J ≠ ⊤ := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hreal : τ.real J ≤ B*R/w := by
    rw [Measure.real,←ENNReal.toReal_ofReal (by positivity : 0≤B*R/w)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  have hi := signed_incr_time_integrable μ ν τ G hG J hJ hJf K hK hf
  calc
    _ ≤ K*τ.real J := signed_incr_abs_time_assembly μ ν τ G hi J hJ hJf K (hf.mono fun _ ht =>
      ht.mono fun _ hh => hh.2)
    _ ≤ K*(B*R/w) := mul_le_mul_of_nonneg_left hreal hK
    _ = _ := by unfold K; field_simp [hR.ne',hw.ne'] <;> ring

end ChaosF.S7
