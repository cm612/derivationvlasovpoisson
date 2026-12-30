module

public import RieszChaos.ProofsB.SoftReverse.SdoU
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint
public import RieszChaos.ProofsB.ECM1WeakChain

/-! # The two-point kernel `P = kp10P` of a general kernel (prefix `sdo_`, step S3)

Representation, symmetry, joint continuity, `C¹` in phase, separate centring, the diagonal
value, and the operator bound `‖P^R_{s,t}‖ ≤ C |t-s|`. Everything for a general `WKernel`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Representation of `P_R U` by `kp10P`. -/
theorem sdo_P_rep (hK : WKernel μ Kx) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tt) {M : ℝ} (hM : ∀ r, ‖Tt r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tt r)) (s t : ℝ) :
    RepresentsIntegralOperator (kp10P hK Tt s t) (P_R (pr_U Tt) s t) :=
  kp10_represents hK hTc hM hR s t

theorem sdo_P_symm (hK : WKernel μ Kx) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (s t : ℝ)
    (z z' : Phase) : kp10P hK Tt s t z z' = kp10P hK Tt s t z' z :=
  kp10_symm hK s t z z'

theorem sdo_P_cont (hK : WKernel μ Kx) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tt) {M : ℝ} (hM : ∀ r, ‖Tt r‖ ≤ M) :
    Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) => kp10P hK Tt q.1.1 q.1.2 q.2.1 q.2.2) :=
  kp10_joint_cont hK hTc hM

theorem sdo_P_centred (hK : WKernel μ Kx) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tt) {M : ℝ} (hM : ∀ r, ‖Tt r‖ ≤ M) (s t : ℝ) :
    IsSeparatelyCentredKernel μ (kp10P hK Tt s t) :=
  kp12_kp10P_centred hK hTc hM s t

theorem sdo_P_C1 (hK : WKernel μ Kx) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tt) {M : ℝ} (hM : ∀ r, ‖Tt r‖ ≤ M) (s t : ℝ) :
    ContDiff ℝ 1 (fun p : Phase × Phase => kp10P hK Tt s t p.1 p.2) :=
  kp11_kp10P_contDiff hK hTc hM s t

theorem sdo_P_diag (hK : WKernel μ Kx) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (t : ℝ)
    (z z' : Phase) : kp10P hK Tt t t z z' = 0 := by
  simp [M6.kp10P, M6.kpC]

/-- `‖1 - A†A‖ ≤ (1 + ‖A‖) ‖1 - A‖` for an operator `A`. -/
lemma sdo_one_sub_adj_mul (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A† * A‖ ≤ (1 + ‖A‖) * ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A‖ := by
  have hid : (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A† * A
      = ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A)† + A† * ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A) := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, mul_sub, mul_one]
    abel
  have hadj : ‖((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A)†‖ = ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A‖ :=
    LinearIsometryEquiv.norm_map _ _
  have hAd : ‖A†‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ _
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [hadj]
  have h2 : ‖A† * ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A)‖ ≤ ‖A‖ * ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A‖ := by
    rw [← hAd]; exact norm_mul_le _ _
  nlinarith [norm_nonneg ((1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - A), norm_nonneg A]

/-- `‖P^R_{s,t}‖ ≤ (1 + e^M) M e^M |t-s|` on `[0,T]`, for `T ≤ 1`. -/
theorem sdo_P_op {M T : ℝ} {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ M) (hM0 : 0 ≤ M) (hT1 : T ≤ 1) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ‖P_R (pr_U Tt) s t‖ ≤ (1 + Real.exp M) * (M * Real.exp M) * |t - s| := by
  have h := sdo_one_sub_adj_mul (μ := μ) (pr_U Tt t s)
  unfold P_R
  simp only [ContinuousLinearMap.mul_def] at h ⊢
  have hA := sdo_U_norm (μ := μ) hTc hM hM0 hT1 ht hs
  have hE := sdo_U_sub (μ := μ) hTc hM hM0 hT1 ht hs
  have hE' : ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - pr_U Tt t s‖ ≤ M * Real.exp M * |t - s| := by
    rw [norm_sub_rev]; exact hE
  calc _ ≤ (1 + ‖pr_U Tt t s‖) * ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) - pr_U Tt t s‖ := h
    _ ≤ (1 + Real.exp M) * (M * Real.exp M * |t - s|) :=
        mul_le_mul (by linarith) hE' (norm_nonneg _) (by positivity)
    _ = (1 + Real.exp M) * (M * Real.exp M) * |t - s| := by ring

end RieszChaos.ProofsB
