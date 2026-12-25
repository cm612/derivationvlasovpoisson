module

public import ChaosF.Section7.Proofs.ArrVisitMean
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # A weighted two-mark estimate from uniform fibre bounds -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

private lemma arr_ext_fibre_inner (μ : Measure Phase) (S : Set Phase) (hS : MeasurableSet S)
    (U W : Phase → ℝ≥0∞) (hU : Measurable U) (hW : Measurable W)
    (D T A R : ℝ≥0∞) (hμ : μ S ≤ D) (h₁ : (μ.withDensity U) S ≤ D)
    (h₂ : (μ.withDensity W) S ≤ D) :
    (∫⁻ y in S, T * (A + R*(U y+W y)) ∂μ) ≤ D * (T * (A + R*(1+1))) := by
  rw [withDensity_apply _ hS] at h₁ h₂
  have hm : Measurable (fun y => U y + W y) := hU.add hW
  have hAR : Measurable (fun y => A + R*(U y+W y)) := measurable_const.add (hm.const_mul R)
  rw [lintegral_const_mul _ hAR, lintegral_add_left measurable_const,
    lintegral_const, Measure.restrict_apply_univ, lintegral_const_mul _ hm, lintegral_add_left hU]
  calc
    _ ≤ T * (A * D + R * (D + D)) := by gcongr
    _ = _ := by ring

theorem arr_ext_fibre (μ : Measure Phase) [IsProbabilityMeasure μ]
    (E : Set (Fin 2 → Phase)) (hE : MeasurableSet E)
    (V : Pos → Phase → ℝ≥0∞) (D : ℝ≥0∞)
    (hVm : Measurable (Function.uncurry V)) (ht : ∀ (x : Phase) (v : Pos),
      let S := {y : Phase | ![x,y] ∈ E}
      μ S ≤ D ∧ (μ.withDensity (V v)) S ≤ D)
    (T A : Phase → ℝ≥0∞) (hT : Measurable T) (hA : Measurable A)
    (v : Pos) (R : ℝ≥0∞) :
    (∫⁻ w in E, T (w 0) * (A (w 0) + R * (V (w 0).2 (w 1) + V v (w 1)))
      ∂Measure.pi (fun _ : Fin 2 => μ)) ≤ D * (∫⁻ x, T x * (A x + R*(1+1)) ∂μ) := by
  classical
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Phase)
  have he := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  let B : Set (Phase × Phase) := e.symm ⁻¹' E
  have hB : MeasurableSet B := e.symm.measurable hE
  let f (p : Phase × Phase) := T p.1 * (A p.1 + R*(V p.1.2 p.2 + V v p.2))
  have hV (a : Pos) : Measurable (V a) := hVm.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable f :=
    (hT.comp measurable_fst).mul ((hA.comp measurable_fst).add (measurable_const.mul
      ((hVm.comp (measurable_fst.snd.prodMk measurable_snd)).add ((hV v).comp measurable_snd))))
  have hind : Measurable (B.indicator f) := hf.indicator hB
  have htuple (x y : Phase) : e.symm (x,y) = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  have hchange (w : Fin 2 → Phase) :
      B.indicator f (e w) = E.indicator
        (fun w => T (w 0) * (A (w 0) + R*(V (w 0).2 (w 1) + V v (w 1)))) w := by
    have hw : e w = (w 0,w 1) := rfl
    have hme : e w ∈ B ↔ w ∈ E := by simp [B]
    by_cases hm : w ∈ E
    · rw [indicator_of_mem (hme.mpr hm), indicator_of_mem hm, hw]
    · rw [indicator_of_notMem (fun hm' => hm (hme.mp hm')), indicator_of_notMem hm]
  have hmap := lintegral_map hind e.measurable (μ := Measure.pi fun _ : Fin 2 => μ)
  change (∫⁻ p, B.indicator f p ∂(Measure.pi fun _ : Fin 2 => μ).map e) =
    ∫⁻ w, B.indicator f (e w) ∂Measure.pi (fun _ : Fin 2 => μ) at hmap
  rw [he.map_eq] at hmap
  simp_rw [hchange] at hmap
  rw [lintegral_indicator hE] at hmap
  rw [← hmap, lintegral_prod _ hind.aemeasurable]
  calc
    _ ≤ ∫⁻ x, D * (T x * (A x + R*(1+1))) ∂μ := by
      apply lintegral_mono
      intro x
      let S : Set Phase := {y | ![x,y] ∈ E}
      have hS : S = Prod.mk x ⁻¹' B := by
        ext y
        change ![x,y] ∈ E ↔ e.symm (x,y) ∈ E
        rw [htuple]
      have hSm : MeasurableSet S := hS ▸ (hB.preimage (measurable_const.prodMk measurable_id))
      have hslice (y : Phase) : B.indicator f (x,y) = S.indicator (fun y =>
          T x * (A x + R*(V x.2 y+V v y))) y := by
        rw [← indicator_comp_right]
        rfl
      simp_rw [hslice]
      rw [lintegral_indicator hSm]
      exact arr_ext_fibre_inner μ S hSm (V x.2) (V v) (hV x.2) (hV v) D (T x) (A x) R
        (ht x v).1 (ht x x.2).2 (ht x v).2
    _ = _ := lintegral_const_mul D (hT.mul (hA.add measurable_const))

end ChaosF.Proofs
