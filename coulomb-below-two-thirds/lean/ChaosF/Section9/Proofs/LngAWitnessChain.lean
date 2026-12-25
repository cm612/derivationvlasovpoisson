module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.GtChain

/-! # Four-mark witness chains -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

lemma lngA_witness_chain (ν : Measure Phase) [IsProbabilityMeasure ν] (S : Set Phase)
    (A B M : Set (Phase × Phase)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hM : MeasurableSet M) (a b m : ℝ≥0∞)
    (ha : ∀ z, ν {y | (z,y) ∈ A} ≤ a) (hb : ∀ z, ν {y | (z,y) ∈ B} ≤ b)
    (hm : ∀ z, ν {y | (z,y) ∈ M} ≤ m) :
    Measure.pi (fun _ : Fin 4 => ν)
        {y | y 0 ∈ S ∧ (y 0,y 1) ∈ A ∧ (y 1,y 2) ∈ B ∧ (y 2,y 3) ∈ M} ≤
      ν S * (a * b * m) := by
  let R : Fin 3 → Set (Phase × Phase) := ![A, B, M]
  let q : Fin 3 → ℝ≥0∞ := ![a, b, m]
  have hR : ∀ u, MeasurableSet (R u) := by
    intro u
    fin_cases u
    · exact hA
    · exact hB
    · exact hM
  have hq : ∀ u z, ν {y | (z,y) ∈ R u} ≤ q u := by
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

lemma lngA_witness_four (ν : Measure Phase) [IsProbabilityMeasure ν] (S : Set Phase)
    (A B M : Set (Phase × Phase)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hM : MeasurableSet M) (a b m : ℝ) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hm₀ : 0 ≤ m)
    (ha : ∀ z, ν {y | (z,y) ∈ A} ≤ ENNReal.ofReal a)
    (hb : ∀ z, ν {y | (z,y) ∈ B} ≤ ENNReal.ofReal b)
    (hm : ∀ z, ν {y | (z,y) ∈ M} ≤ ENNReal.ofReal m) (N : ℕ) :
    (N : ℝ) ^ 4 * (Measure.pi (fun _ : Fin 4 => ν)
        {y | y 0 ∈ S ∧ (y 0,y 1) ∈ A ∧ (y 1,y 2) ∈ B ∧ (y 2,y 3) ∈ M}).toReal ≤
      (N * (ν S).toReal) * ((N * a) * (N * b) * (N * m)) := by
  have h := lngA_witness_chain ν S A B M hA hB hM _ _ _ ha hb hm
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top ν S)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha₀, ENNReal.toReal_ofReal hb₀, ENNReal.toReal_ofReal hm₀] at hr
  calc
    _ ≤ (N : ℝ) ^ 4 * ((ν S).toReal * (a * b * m)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
