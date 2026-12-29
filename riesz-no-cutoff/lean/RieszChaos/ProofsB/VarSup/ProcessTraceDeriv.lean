module

public import RieszChaos.Proofs.BackwardTraceLog

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs

/-- At fixed terminal time, the backward trace-log is continuous through the
endpoints and has derivative given by the negative regularised kernel pairing. -/
theorem varSup_trace_deriv {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContinuousOn (fun s => RieszChaos.m (-P_R D.UR s t)) (Icc 0 t) ∧
      (∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun r => RieszChaos.m (-P_R D.UR r t))
        (-kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
          (regularisedPulledBackKernel α χ R f D.base.Φ s)) s) ∧
      RieszChaos.m (-P_R D.UR t t) = 0 ∧
      RieszChaos.m (-P_R D.UR 0 t) = RieszChaos.m (A_t_R D.UR t) := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨ι, e, hι⟩ := hk_exists_countable_basis (vlasovMeasure f 0)
  let : Countable ι := hι
  have htP : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  have hdiag : P_R D.UR t t = 0 := by
    unfold P_R
    rw [D.regularisedPropagator.identity t htP]
    ext x
    simp
  refine ⟨fun s hs => (bt_deriv hα hf hχ hR D htP e hs).continuousWithinAt, ?_, ?_, rfl⟩
  · intro s hs
    have hsP : s ∈ profileTimeInterval T := ⟨hs.1.le, hs.2.le.trans htP.2⟩
    have h := (bt_deriv hα hf hχ hR D htP e (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    rw [bt_pairing_eq hα hf hχ hR D htP e hsP] at h
    exact h
  · rw [hdiag, neg_zero, RieszChaos.m_zero]

end RieszChaos.ProofsB
