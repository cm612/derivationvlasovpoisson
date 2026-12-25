module

public import ChaosF.Section7.Proofs.ArrSparseSections

/-! # Integrating a third-mark weight over a restricted pair event -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

theorem arr_repeat_fubini {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (V : Set (Fin 2 → Ω)) (hV : MeasurableSet V)
    (H : (Fin 3 → Ω) → ℝ≥0∞) (hH : Measurable H) (D : ℝ≥0∞)
    (h : ∀ x y, (∫⁻ z, H ![x,y,z] ∂μ) ≤ D) :
    (∫⁻ w in {w : Fin 3 → Ω | ![w 0,w 1] ∈ V}, H w ∂Measure.pi fun _ : Fin 3 => μ) ≤
      D * (Measure.pi fun _ : Fin 2 => μ) V := by
  let ν := Measure.pi fun _ : Fin 2 => μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 2
  let A : Set (Ω × (Fin 2 → Ω)) := Prod.snd ⁻¹' V
  have hA : MeasurableSet A := hV.preimage measurable_snd
  have hpre : e ⁻¹' A = {w : Fin 3 → Ω | ![w 0,w 1] ∈ V} := by
    ext w
    have hw : (e w).2 = ![w 0,w 1] := by
      ext i
      fin_cases i <;> rfl
    change (e w).2 ∈ V ↔ _
    rw [hw]
    rfl
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 2
  let f : Ω × (Fin 2 → Ω) → ℝ≥0∞ := fun p => H (e.symm p)
  have hf : Measurable f := hH.comp e.symm.measurable
  rw [← hpre]
  calc
    _ = ∫⁻ p in A, f p ∂μ.prod ν := by
      have hc : (fun w => f (e w)) = H := by
        funext w
        simp [f]
      rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding f A, hc]
    _ = ∫⁻ w, ∫⁻ z, A.indicator f (z,w) ∂μ ∂ν := by
      rw [← lintegral_indicator hA, lintegral_prod_symm' _ (hf.indicator hA)]
    _ ≤ ∫⁻ w, V.indicator (fun _ => D) w ∂ν := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ V
      · rw [indicator_of_mem hw]
        convert h (w 0) (w 1) using 1
        apply lintegral_congr
        intro z
        rw [indicator_of_mem (show (z,w) ∈ A from hw)]
        have hz : e.symm (z,w) = ![w 0,w 1,z] := by
          ext i
          fin_cases i <;> rfl
        exact congrArg H hz
      · have hz (z : Ω) : (z,w) ∉ A := hw
        simp only [indicator_of_notMem hw, indicator_of_notMem (hz _), lintegral_zero, le_rfl]
    _ = _ := by rw [lintegral_indicator hV, lintegral_const, Measure.restrict_apply_univ]

end ChaosF.Proofs
