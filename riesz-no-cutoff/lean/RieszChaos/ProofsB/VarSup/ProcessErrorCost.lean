module

public import RieszChaos.ProofsB.VarSup.ProcessCorrected
public import RieszChaos.Proofs.BackwardErrorFinal

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Five bounds on the terms of the corrected transport error give one
majorant uniform in the terminal time. -/
theorem varSup_process_error_cost {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (_hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (_hχ : SmoothCutoff χ) (_hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {n : ℕ} {S : ℝ → Config n → Config n} {C : ConfigObservable n}
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) {ε : ℝ} (he : 0 < ε)
    (h1 : Measurable (varSupProcessSelf (n := n) α f s) ∧
      (∫⁻ z : Config n, ENNReal.ofReal |varSupProcessSelf α f s z| ∂productLaw f s n) ≤
        ENNReal.ofReal ε)
    (h2 : Integrable (varSupProcessMicro α T f χ R S C s) (productLaw f s n) ∧
      (∫⁻ z, ENNReal.ofReal |varSupProcessMicro α T f χ R S C s z| ∂productLaw f s n) ≤
        ENNReal.ofReal ε)
    (h3 : ∀ t ∈ Icc s T, |varSupProcessPairing D s t| ≤ ε)
    (h4 : ∃ b : Config n → ℝ≥0∞, Measurable b ∧
      (∫⁻ z, b z ∂productLaw f s n) ≤ ENNReal.ofReal ε ∧
      ∀ z, ∀ t ∈ Icc s T, ENNReal.ofReal |pairKernelAverage (backwardQuadraticKernel D s t) z| ≤ b z)
    (h5 : (∫⁻ z, sSup (range fun t : Icc s T => ENNReal.ofReal |Proofs.biBackwardError D S s t z|)
      ∂productLaw f s n) ≤ ENNReal.ofReal ε) :
    ∃ e : Config n → ℝ≥0∞, (∫⁻ z, e z ∂productLaw f s n) ≤ ENNReal.ofReal (5 * ε) ∧
      ∀ z, ∀ t ∈ Icc s T, ENNReal.ofReal |varSupProcessError D S C s t z| ≤ e z := by
  obtain ⟨b, hb, hbint, hbpoint⟩ := h4
  let μ := productLaw f s n
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_productLaw (hf.isProbabilityMeasure_vlasovMeasure D.base.frame hsp)
  let v1 (z : Config n) := ENNReal.ofReal |varSupProcessSelf α f s z|
  let v2 (z : Config n) := ENNReal.ofReal |varSupProcessMicro α T f χ R S C s z|
  let v3 (_ : Config n) := ENNReal.ofReal ε
  let v5 (z : Config n) :=
    sSup (range fun t : Icc s T => ENNReal.ofReal |Proofs.biBackwardError D S s t z|)
  let e (z : Config n) := v1 z + (v2 z + (v3 z + (b z + v5 z)))
  have hm1 : Measurable v1 := (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp h1.1
  have hm2 : AEMeasurable v2 μ :=
    (ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp_aemeasurable
      h2.1.aestronglyMeasurable.aemeasurable
  have hm3 : Measurable v3 := measurable_const
  have h3int : ∫⁻ z, v3 z ∂μ = ENNReal.ofReal ε := by simp [v3]
  refine ⟨e, ?_, ?_⟩
  · change (∫⁻ z, v1 z + (v2 z + (v3 z + (b z + v5 z))) ∂μ) ≤ _
    rw [lintegral_add_left hm1, lintegral_add_left' hm2, lintegral_add_left hm3,
      lintegral_add_left hb, h3int]
    refine (add_le_add h1.2 (add_le_add h2.2
      (add_le_add le_rfl (add_le_add hbint h5)))).trans ?_
    rw [show 5 * ε = ε + (ε + (ε + (ε + ε))) by ring]
    repeat rw [ENNReal.ofReal_add he.le (by positivity)]
  · intro z t ht
    let a₁ := varSupProcessSelf α f s z
    let a₂ := varSupProcessMicro α T f χ R S C s z
    let a₃ := varSupProcessPairing D s t
    let a₄ := pairKernelAverage (backwardQuadraticKernel D s t) z
    let a₅ := Proofs.biBackwardError D S s t z
    have htri : |a₁ - a₂ + a₃ - a₄ - a₅| ≤ |a₁| + (|a₂| + (|a₃| + (|a₄| + |a₅|))) := by
      calc
        _ ≤ |a₁ - a₂ + a₃ - a₄| + |a₅| := abs_sub _ _
        _ ≤ (|a₁ - a₂ + a₃| + |a₄|) + |a₅| :=
          add_le_add_left (abs_sub _ _) _
        _ ≤ ((|a₁ - a₂| + |a₃|) + |a₄|) + |a₅| :=
          add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
        _ ≤ ((|a₁| + |a₂| + |a₃|) + |a₄|) + |a₅| :=
          add_le_add_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) _
        _ = _ := by ring
    change ENNReal.ofReal |a₁ - a₂ + a₃ - a₄ - a₅| ≤ e z
    refine (ENNReal.ofReal_le_ofReal htri).trans ?_
    repeat rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    exact add_le_add le_rfl (add_le_add le_rfl
      (add_le_add (ENNReal.ofReal_le_ofReal (h3 t ht))
        (add_le_add (hbpoint z t ht) (le_sSup ⟨⟨t, ht⟩, rfl⟩))))

end RieszChaos.ProofsB
