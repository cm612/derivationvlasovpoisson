module

public import ChaosF.Section7.Proofs.PredRegular
public import ChaosF.Section6.Proofs.ProbeEvent

/-! # Measurable eligibility for the translated branch -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7

/-- Eligibility means a nonzero multiplier is possible anywhere in
the unit offset polydisc. Continuity gives a countable witness without
claiming a continuous hard branch. -/
theorem hat_tests_eligible_meas {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) :
    MeasurableSet {Zh : Config N | ∃ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) ∧
        F.mult s (shift Zh ξ) i j ≠ 0} := by
  classical
  let K := {ξ : Fin N → Pos | ∀ k, ‖ξ k‖ ≤ 1}
  obtain ⟨D,hDc,hDK,hDense⟩ := TopologicalSpace.exists_countable_dense_subset K
  have hm := predMult_continuous F h.env h.ok (h.prof.symm ▸ hP) h.mem
    (lt_of_lt_of_le (by decide : 0 < 2) h.two) i j
  have he : {Zh : Config N | ∃ ξ : Fin N → Pos, (∀ k, ‖ξ k‖ ≤ 1) ∧
      F.mult s (shift Zh ξ) i j ≠ 0} =
      ⋃ ξ ∈ D, {Zh : Config N | F.mult s (shift Zh ξ) i j ≠ 0} := by
    ext Zh
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨ξ,hξ,hneq⟩
      by_contra! hzero
      have hfun : Continuous (fun z => shift Zh z) := by unfold shift; fun_prop
      let A := {z | F.mult s (shift Zh z) i j = 0}
      have hA : IsClosed A := isClosed_eq (hm.comp hfun) continuous_const
      exact hneq (closure_minimal (fun z hz => hzero z hz) hA (hDense hξ))
    · rintro ⟨ξ,hξ,hneq⟩
      exact ⟨ξ,hDK hξ,hneq⟩
  rw [he]
  refine MeasurableSet.biUnion hDc (fun ξ _ => ?_)
  have hh : Continuous (fun Zh => shift Zh ξ) := by unfold shift; fun_prop
  exact (isClosed_eq (hm.comp hh) continuous_const).measurableSet.compl

end ChaosF.Proofs
