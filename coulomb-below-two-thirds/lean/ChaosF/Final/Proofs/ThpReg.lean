module

public import ChaosF.Final.Proofs.ThpRegC
public import ChaosF.Final.Proofs.TheSetup

/-! # Job T3: end result `thp_regularity` for the tail class.

From `thp_chain` (`C²` bounds of the characteristics and of the field on `[-1, 2]`), the Mathlib-form
regularity `MS f φ 2`, the unit mass and integrability of `f t`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- T3 end result: for a classical solution with tail datum, there are characteristics `φ`
with `MS f φ 2` and `∫ f_t = 1` for all `t`. -/
theorem thp_regularity {c A G : ℝ} {fin : Phase → ℝ}
    (hfin : CoulombCutoff.Thp.TheTail c A G fin) {f : ℝ → Phase → ℝ}
    (hf : CoulombCutoff.IsClassicalVPSolution 1 f) (hf0 : f 0 = fin) :
    ∃ φ : ℝ → ℝ → Phase → Phase, CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧ MS f φ 2 ∧
      ∀ t, Integrable (f t) ∧ ∫ z, f t z = 1 := by
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_vlasovCharacteristic (Or.inl rfl) hf
  obtain ⟨C, hC⟩ := CoulombCutoff.Thp.thp_chain hfin hf hf0 hφ
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hft : ∀ t z, f t z = fin (φ 0 t z) := fun t z => by
    rw [← hf0]
    exact (CoulombCutoff.vpSolution_comp_characteristic (Or.inl rfl) hf hφ 0 t z).symm
  have hmass : ∀ t, ∫ z, f t z = 1 := fun t => by
    have hmp := CoulombCutoff.IsVlasovCharacteristic.measurePreserving_of_classical
      (Or.inl rfl) hf hφ 0 t
    have hemb := hφ.measurableEmbedding (Or.inl rfl) hf 0 t
    calc ∫ z, f t z = ∫ z, fin (φ 0 t z) := by simp only [hft t]
      _ = ∫ z, fin z := hmp.integral_comp hemb fin
      _ = 1 := hfin.integral_eq_one
  refine ⟨φ, hφ, ⟨C, fun t ht => ⟨⟨?_, ?_⟩, fun s hs => ⟨?_, ?_⟩⟩⟩, fun t => ⟨hf.integrable t, hmass t⟩⟩
  · exact (hC 0 h0 t ht).2.2.1
  · intro j hj x
    exact (hC 0 h0 t ht).2.2.2 j hj x
  · exact (hC s hs t ht).1
  · intro j hj1 hj2 z
    interval_cases j
    · rw [norm_iteratedFDeriv_one]; exact ((hC s hs t ht).2.1 z).1
    · exact ((hC s hs t ht).2.1 z).2

end ChaosF.Proofs
