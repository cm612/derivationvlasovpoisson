module

public import ChaosF.Section7.Proofs.ArrHatResample

/-! # A measurable bound for a possibly nonmeasurable class of visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 Classical
open scoped ENNReal

theorem arr_hat_cond_mix {N : ℕ} (F : Pred) (s : ℝ) (S : Finset (Fin N))
    (A : Set (arr_hat_Space N)) (p : arr_hat_Space N) (η : Fin N → Pos) :
    arr_hat_cond F s S A (p.1,arr_hat_mix S p.2 η) = arr_hat_cond F s S A p := by
  have h (ω) : arr_hat_mix S (arr_hat_mix S p.2 η) ω = arr_hat_mix S p.2 ω := by
    ext i
    by_cases hi : i ∈ S <;> simp [arr_hat_mix,hi]
  simp only [arr_hat_cond,h]

theorem arr_hat_conditional {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s)) (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (S : Finset (Fin N)) (W A B : Set (arr_hat_Space N))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hW : W ⊆ A)
    (K : ℝ≥0∞) (h : ∀ p ∈ W, arr_hat_cond F s S A p ≤ K * arr_hat_cond F s S B p) :
    curJointLaw F N s W ≤ K * curJointLaw F N s B := by
  let D := A ∩ {p | arr_hat_cond F s S A p ≤ K * arr_hat_cond F s S B p}
  have hm := arr_hat_cond_meas s P hP Bs T pad Cf cf hF hprob S
  have hd : MeasurableSet D := hA.inter (measurableSet_le (hm A hA) (measurable_const.mul (hm B hB)))
  refine (measure_mono (show W ⊆ D from fun p hp => ⟨hW hp,h p hp⟩)).trans ?_
  have ht := arr_hat_cond_total s P hP Bs T pad Cf cf hF hhat hprob S
  rw [← ht D hd,← ht B hB,← lintegral_const_mul _ (hm B hB)]
  apply lintegral_mono
  intro p
  change arr_hat_cond F s S D p ≤ K * arr_hat_cond F s S B p
  by_cases hc : arr_hat_cond F s S A p ≤ K * arr_hat_cond F s S B p
  · exact le_trans (measure_mono (fun _ hy => hy.1)) hc
  have he : {η | (p.1,arr_hat_mix S p.2 η) ∈ D} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro η hη
    apply hc
    simpa only [Set.mem_setOf_eq,arr_hat_cond_mix] using hη.2
  rw [arr_hat_cond,he,measure_empty]
  exact zero_le

end ChaosF.Proofs
