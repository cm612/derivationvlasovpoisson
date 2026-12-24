module

public import ChaosF.Section7.Proofs.ArrProbeEnvelope

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

/-- Embedding the selected offsets into the array by filling the other slots with zero is measurable. -/
theorem arr_probe_extend_meas {N k : ℕ} (j : Fin k ↪ Fin N) :
    Measurable (fun x : Fin k → Pos => Function.extend j x 0) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : ∃ e, j e = i
  · obtain ⟨e, rfl⟩ := hi
    simpa only [j.injective.extend_apply] using
      (measurable_pi_apply e : Measurable (fun x : Fin k → Pos => x e))
  · simp only [Function.extend_apply' _ _ _ hi]
    exact measurable_const

private theorem arr_law_shift_meas {N : ℕ} (S : Finset (Fin N)) (R : ℝ) :
    Measurable (arrShift S R) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i ∈ S
  · simp only [arrShift, ite_eq_left hi]
    exact ((measurable_pi_apply i).const_smul R).prodMk measurable_const
  · simp [arrShift, hi]

/-- The selected-coordinate offset law is the pushforward of the independent probe law. -/
theorem arr_probe_law {N k : ℕ} (j : Fin k ↪ Fin N) (μ : Measure Pos)
    [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) :
    ∃ ν : Measure (Fin N → Pos), IsProbabilityMeasure ν ∧
      (∀ᵐ ξ ∂ν, ∀ i ∈ Finset.univ.image j, ‖ξ i‖ ≤ 1) ∧
      ∀ (R : ℝ) (B : Set (Config N)), MeasurableSet B →
        ν {ξ | arrShift (Finset.univ.image j) R ξ ∈ B} =
          Measure.pi (fun _ : Fin k => μ)
            {x | arrShift (Finset.univ.image j) R (Function.extend j x 0) ∈ B} := by
  classical
  let S := Finset.univ.image j
  let P := Measure.pi fun _ : Fin k => μ
  let E := fun x : Fin k → Pos => Function.extend j x 0
  have hE : Measurable E := arr_probe_extend_meas j
  refine ⟨P.map E, (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · have hsupport : MeasurableSet {ξ : Fin N → Pos | ∀ i ∈ S, ‖ξ i‖ ≤ 1} := by
      rw [show {ξ : Fin N → Pos | ∀ i ∈ S, ‖ξ i‖ ≤ 1} =
        ⋂ i : S, {ξ | ‖ξ i‖ ≤ 1} by ext ξ; simp]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le (measurable_pi_apply (i : Fin N)).norm measurable_const
    apply (ae_map_iff hE.aemeasurable hsupport).mpr
    have hunit : ∀ᵐ x ∂P, ∀ e, ‖x e‖ ≤ 1 := by
      rw [ae_all_iff]
      intro e
      exact (measurePreserving_eval (fun _ : Fin k => μ) e).quasiMeasurePreserving.ae h
    filter_upwards [hunit] with x hx
    intro i hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
    simpa only [E, j.injective.extend_apply] using hx e
  · intro R B hB
    exact Measure.map_apply hE (hB.preimage (arr_law_shift_meas S R))

end ChaosF.Proofs
