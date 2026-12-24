module

public import RieszChaos.Proofs.KernelP12

/-!
# The kernel of `P_R` (step 4): existence of the regularised kernel on a time interval

Assembles the kernel `kp10P` and its properties from `KernelP9`–`KernelP12` into the
fields of `RegularisedBackwardData` (kernel part only) on `Icc a b`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Existence of a kernel representing `P_R` on `Icc a b` with all the `RegularisedBackwardData`
kernel fields. -/
theorem kp_exists_kernel (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (a b : ℝ) :
    ∃ P : ℝ → ℝ → Phase → Phase → ℝ,
      ContinuousOn (fun p : (ℝ × ℝ) × (Phase × Phase) => P p.1.1 p.1.2 p.2.1 p.2.2)
        ((Icc a b ×ˢ Icc a b) ×ˢ (Set.univ : Set (Phase × Phase))) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ContDiff ℝ 1 (fun p : Phase × Phase => P s t p.1 p.2)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, |P s t z z'| ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => P s t p.1 p.2) (z, z')‖ ≤ C) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase,
        DifferentiableWithinAt ℝ (fun r : ℝ => P r t z z') (Icc a b) s) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, P s t z z' = P s t z' z) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, IsSeparatelyCentredKernel μ (P s t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        RepresentsIntegralOperator (P s t) (P_R (fun x y => pr_U Tx x y) s t)) := by
  set R : ℝ := |a| + |b| with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hmem : ∀ x ∈ Icc a b, x ∈ Icc (-R) R := fun x hx => by
    rw [hRdef]
    exact ⟨by linarith [hx.1, neg_abs_le a, abs_nonneg b],
      by linarith [hx.2, le_abs_self b, abs_nonneg a]⟩
  obtain ⟨B, hB0, hB⟩ := kp10_bdd_R hK hTc hM hR0
  obtain ⟨C, hC0, hC⟩ := kp11_kp10P_fderiv_bdd hK hTc hM hR0
  refine ⟨fun s t => kp10P hK Tx s t, (kp10_joint_cont hK hTc hM).continuousOn,
    fun s _ t _ => kp11_kp10P_contDiff hK hTc hM s t,
    ⟨B, hB0, fun s hs t ht z z' => hB s (hmem s hs) t (hmem t ht) z z'⟩,
    ⟨C, hC0, fun s hs t ht z z' => hC s (hmem s hs) t (hmem t ht) (z, z')⟩,
    fun s _ t _ z z' => (kp11_kp10P_differentiable_s hK hTc hM t s z z').differentiableWithinAt,
    fun s _ t _ z z' => kp10_symm hK s t z z',
    fun s _ t _ => kp12_kp10P_centred hK hTc hM s t,
    fun s _ t _ => kp10_represents hK hTc hM hR s t⟩

end RieszChaos.Proofs

