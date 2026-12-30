module

public import RieszChaos.ProofsB.VarSup.LossError
public import RieszChaos.ProofsB.VarSup.LossSecond
public import RieszChaos.ProofsB.VarSup.LossIteration
public import RieszChaos.ProofsB.VarSup.LossTail

/-! # A bounded nonlinear covariance correction for a signed Dyson expansion -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal InnerProduct

/-- A two-sided row square estimate on the time integral of the absolute
generator suffices. The estimate on the nonlinear terms is uniform in
both phase points, even near a close encounter. -/
theorem varSup_loss_dyson {μ : Measure Phase} [IsProbabilityMeasure μ]
    {T t : ℝ} (ht : t ∈ Icc 0 T) (K : ℝ → Phase → Phase → ℝ)
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    {C R : ℝ≥0∞} (hC : C < ⊤) (hR : R < ⊤)
    (hu : ∀ s ∈ Icc 0 T, VarSupUniform μ (K s) R)
    (hr : ∀ x, (∫⁻ y, (∫⁻ s in Icc 0 T, ‖K s x y‖ₑ)^2 ∂μ) ≤ C)
    (hc : ∀ z, (∫⁻ y, (∫⁻ s in Icc 0 T, ‖K s y z‖ₑ)^2 ∂μ) ≤ C)
    (A : ℕ → VarSupOp μ) (ha : Summable (fun n => ‖A n‖))
    (hrep : ∀ n, (∃ Q, VarSupUniform μ (varSupSignedDyson μ K n t) Q) ∧
      RepresentsIntegralOperator (varSupSignedDyson μ K n t) (A n)) :
    let U := 1 + ∑' n, A n
    ∃ (F : Phase → Phase → ℝ) (Q : ℝ≥0∞) (M : ℝ),
      VarSupUniform μ F Q ∧ RepresentsIntegralOperator F (U * U† - 1) ∧
      ∀ x z, F x z ≤ (∫ s in Icc 0 t, K s x z) + (∫ s in Icc 0 t, K s z x) + M := by
  intro U
  obtain ⟨D,hD,hsecond⟩ := varSup_loss_second (K := K) hm hC hr hc
  obtain ⟨b,hb,hb0,hmajor⟩ := varSup_loss_iteration hD hR hu hsecond
  let P := fun n => varSupSignedDyson μ K (n+1) t
  have hp (n : ℕ) : Measurable (Function.uncurry (P n)) := by
    obtain ⟨_,h⟩ := (hrep (n+1)).1
    exact h.meas
  obtain ⟨L,S,hs,hL,hle⟩ := varSup_loss_tail (fun n => A (n+1)) P
    ((summable_nat_add_iff 1).mpr ha) (fun n => (hrep (n+1)).2) hp b hb hb0
    (fun n => hmajor n t ht)
  have hfirst (x : Phase) : (∫⁻ y, ‖varSupSignedDyson μ K 0 t x y‖ₑ ^ 2 ∂μ) ≤ C := by
    refine le_trans (lintegral_mono fun y => ?_) (hr x)
    apply pow_le_pow_left
    rw [varSupSignedDyson]
    exact (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl)
  obtain ⟨_,hzero⟩ := (hrep 0).1
  have h := varSup_loss_error hzero hs (hrep 0).2 hL hC hfirst hle
  unfold U
  rw [ha.of_norm.tsum_eq_zero_add]
  simpa only [varSupSignedDyson] using h

end RieszChaos.ProofsB
