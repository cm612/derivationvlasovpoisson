module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.GtChain
public import ChaosF.Section3.Proofs.GtEdge

/-! # Part F, Section 9: measurable encounter relations and secondary witness chains -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

lemma lngA_meet_measurable (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (hpad : 0 < pad) (_hT : 0 < T) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hH : 2 * sc xT N < pad) (r V : ℝ) :
    MeasurableSet {p : Phase × Phase | ∃ u ∈ Icc 0 (2 * sc xT N),
      ‖(ref φ t₀ u p.1).1 - (ref φ t₀ u p.2).1‖ ≤ r ∧
      ‖(ref φ t₀ u p.1).2 - (ref φ t₀ u p.2).2‖ ≤ V} := by
  have hpt : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hwin : ∀ u ∈ Icc 0 (2 * sc xT N), t₀ + u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [ht₀.1, hu.1], by linarith [ht₀.2, hu.2]⟩
  exact (gt_meet_closed T pad f φ hφ t₀ hpt _ isCompact_Icc hwin r V).measurableSet

theorem lngA_secondary_chain (ν : Measure Phase) [IsProbabilityMeasure ν] (S : Set Phase)
    (B M : Set (Phase × Phase)) (hB : MeasurableSet B) (hM : MeasurableSet M)
    (b m : ℝ≥0∞) (hb : ∀ z, ν {y | (z, y) ∈ B} ≤ b) (hm : ∀ z, ν {y | (z, y) ∈ M} ≤ m) :
    (Measure.pi (fun _ : Fin 2 => ν) {y | y 0 ∈ S ∧ (y 0, y 1) ∈ M} ≤ ν S * m) ∧
      (Measure.pi (fun _ : Fin 3 => ν) {y | y 0 ∈ S ∧ (y 0, y 1) ∈ B ∧ (y 1, y 2) ∈ M} ≤
        ν S * (b * m)) := by
  refine ⟨?_, ?_⟩
  · have h := gg_chain_mean ν 1 (toMeasurable ν S) (measurableSet_toMeasurable ν S)
      (fun _ => M) (fun _ => hM) (fun _ => m) (fun _ => hm)
    rw [measure_toMeasurable, Fin.prod_univ_one] at h
    refine (measure_mono ?_).trans h
    intro y hy
    refine ⟨subset_toMeasurable ν S hy.1, fun u => ?_⟩
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    exact hy.2
  · let R : Fin 2 → Set (Phase × Phase) := ![B, M]
    let q : Fin 2 → ℝ≥0∞ := ![b, m]
    have hR : ∀ u, MeasurableSet (R u) := by
      intro u
      fin_cases u
      · exact hB
      · exact hM
    have hq : ∀ u z, ν {y | (z, y) ∈ R u} ≤ q u := by
      intro u z
      fin_cases u
      · exact hb z
      · exact hm z
    have h := gg_chain_mean ν 2 (toMeasurable ν S) (measurableSet_toMeasurable ν S) R hR q hq
    rw [measure_toMeasurable, Fin.prod_univ_two] at h
    refine (measure_mono ?_).trans h
    intro y hy
    refine ⟨subset_toMeasurable ν S hy.1, fun u => ?_⟩
    fin_cases u
    · exact hy.2.1
    · exact hy.2.2

end ChaosF.Proofs
