module

public import ChaosF.Section9.Proofs.LngAChain

/-! # A partner with a secondary witness -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

theorem lngA_partner_chain (ν : Measure Phase) [IsProbabilityMeasure ν] (S : Set Phase)
    (A B M : Set (Phase × Phase)) (hA : MeasurableSet A) (hB : MeasurableSet B) (hM : MeasurableSet M)
    (a b m : ℝ≥0∞) (ha : ∀ z, ν {y | (z, y) ∈ A} ≤ a)
    (hb : ∀ z, ν {y | (z, y) ∈ B} ≤ b) (hm : ∀ z, ν {y | (z, y) ∈ M} ≤ m) :
    (Measure.pi (fun _ : Fin 2 => ν) {y | y 0 ∈ S ∧ (y 0, y 1) ∈ A} ≤ ν S * a) ∧
    (Measure.pi (fun _ : Fin 3 => ν) {y | y 0 ∈ S ∧ (y 0, y 1) ∈ A ∧ (y 1, y 2) ∈ M} ≤
      ν S * (a * m)) ∧
    (Measure.pi (fun _ : Fin 4 => ν)
      {y | y 0 ∈ S ∧ (y 0, y 1) ∈ A ∧ (y 1, y 2) ∈ B ∧ (y 2, y 3) ∈ M} ≤
      ν S * (a * b * m)) := by
  refine ⟨(lngA_secondary_chain ν S B A hB hA b a hb ha).1,
    (lngA_secondary_chain ν S A M hA hM a m ha hm).2, ?_⟩
  let R : Fin 3 → Set (Phase × Phase) := ![A, B, M]
  let q : Fin 3 → ℝ≥0∞ := ![a, b, m]
  have hR : ∀ u, MeasurableSet (R u) := by
    intro u
    fin_cases u
    · exact hA
    · exact hB
    · exact hM
  have hq : ∀ u z, ν {y | (z, y) ∈ R u} ≤ q u := by
    intro u z
    fin_cases u
    · exact ha z
    · exact hb z
    · exact hm z
  have h := gg_chain_mean ν 3 (toMeasurable ν S) (measurableSet_toMeasurable ν S) R hR q hq
  rw [measure_toMeasurable, Fin.prod_univ_three] at h
  refine (measure_mono ?_).trans h
  intro y hy
  refine ⟨subset_toMeasurable ν S hy.1, fun u => ?_⟩
  fin_cases u
  · exact hy.2.1
  · exact hy.2.2.1
  · exact hy.2.2.2

end ChaosF.Proofs
