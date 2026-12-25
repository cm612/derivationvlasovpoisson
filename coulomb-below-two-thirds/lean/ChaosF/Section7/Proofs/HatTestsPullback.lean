module

public import ChaosF.Section7.Proofs.CurShiftJointMaps

/-! # Product-array event pullback for the untranslated tests -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal

/-- A measurable witness on the reconstructed array transfers to the
two-stage good event at half its confidence exponent. -/
theorem hat_tests_pullback {F : Pred} {N : ℕ} (s a : ℝ) (P : Prof)
    (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z, IsProbabilityMeasure (F.offLaw N s z))
    (hD : ∀ z, 0 < F.hatDens N s z)
    (G : Set (Config N)) (hG : SampleGood (2 * a) 1 (productLaw F.E.f s N) G)
    (Q : Config N → Prop) (hQ : ∀ Z ∈ G, Q Z) :
    F.OffGood N s a (fun Zh ξ => Q (shift Zh ξ)) := by
  let Y : Config N × (Fin N → Pos) → Config N := fun p => shift p.1 p.2
  have hY : Measurable Y := by unfold Y shift; fun_prop
  let B := Y ⁻¹' Gᶜ
  have hB : MeasurableSet B := hY hG.1.compl
  refine cur_offgood_of_joint s a P hP Bs T pad Cf cf hF hhat hprob B hB _ ?_ ?_
  · intro Zh ξ h
    exact hQ _ (by simpa [B, Y] using h)
  · have hmap := (cur_joint_array_maps s P hP Bs T pad Cf cf hF hhat hprob hD).2
    have hmass : curJointLaw F N s B = productLaw F.E.f s N Gᶜ := by
      change curJointLaw F N s (Y ⁻¹' Gᶜ) = _
      rw [← Measure.map_apply hY hG.1.compl, hmap]
    rw [hmass]
    simpa only [one_mul, neg_mul] using hG.2

end ChaosF.Proofs
