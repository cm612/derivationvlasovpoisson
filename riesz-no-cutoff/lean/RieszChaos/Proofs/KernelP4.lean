module

public import RieszChaos.Proofs.KernelP3

/-!
# Fréchet differentiability of the Lp-valued sections `z ↦ [w ↦ G z w]`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

set_option linter.unusedSectionVars false

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Pointwise mean value estimate along a segment, for a real function on `Phase`. -/
lemma kp_pointwise {φ : Phase → ℝ} {Dφ : Phase → (Phase →L[ℝ] ℝ)}
    (hφ : ∀ u, HasFDerivAt φ (Dφ u) u) (z h : Phase) {ε : ℝ}
    (hb : ∀ θ ∈ Icc (0 : ℝ) 1, ‖Dφ (z + θ • h) - Dφ z‖ ≤ ε) :
    |φ (z + h) - φ z - Dφ z h| ≤ ε * ‖h‖ := by
  set ψ : ℝ → ℝ := fun θ => φ (z + θ • h) - θ * Dφ z h with hψ
  have hψ' : ∀ θ : ℝ, HasDerivAt ψ (Dφ (z + θ • h) h - Dφ z h) θ := by
    intro θ
    have hline : HasDerivAt (fun x : ℝ => z + x • h) h θ := by
      simpa using ((hasDerivAt_id' θ).smul_const h).const_add z
    have h1 : HasDerivAt (fun x : ℝ => φ (z + x • h)) (Dφ (z + θ • h) h) θ :=
      (hφ (z + θ • h)).comp_hasDerivAt θ hline
    have h2 : HasDerivAt (fun x : ℝ => x * Dφ z h) (1 * Dφ z h) θ :=
      (hasDerivAt_id' θ).mul_const (Dφ z h)
    simpa [hψ, Pi.sub_def] using h1.sub h2
  have hbound : ∀ θ ∈ Ico (0 : ℝ) 1, ‖Dφ (z + θ • h) h - Dφ z h‖ ≤ ε * ‖h‖ := by
    intro θ hθ
    show ‖(Dφ (z + θ • h) - Dφ z) h‖ ≤ ε * ‖h‖
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hb θ (Ico_subset_Icc_self hθ)) (norm_nonneg _))
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ)
    (f' := fun θ => Dφ (z + θ • h) h - Dφ z h) (a := 0) (b := 1) (C := ε * ‖h‖)
    (fun θ _ => (hψ' θ).hasDerivWithinAt) hbound 1 ⟨zero_le_one, le_rfl⟩
  have e : φ (z + h) - φ z - Dφ z h = ψ 1 - ψ 0 := by
    simp only [hψ, one_smul, one_mul, zero_smul, zero_mul, add_zero, sub_zero]
    ring
  rw [e, ← Real.norm_eq_abs]
  simpa using key

/-- Norm of an `L²` element through its integral of squares. -/
lemma kp_norm_sq_eq (x : Lp ℝ 2 μ) : ‖x‖ ^ 2 = ∫ w, (x : Phase → ℝ) w ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  ext w
  simp [sq]

lemma kp_norm_toLp_le {g : Phase → ℝ} (hg : MemLp g 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ w, |g w| ≤ M) : ‖hg.toLp g‖ ≤ M := by
  have h := Lp.norm_le_of_ae_bound hM ((MemLp.coeFn_toLp hg).mono fun w hw => by
    rw [hw, Real.norm_eq_abs]; exact hb w)
  have h1 : ((measureUnivNNReal μ : NNReal) : ℝ) = 1 := by simp [measureUnivNNReal]
  simpa [h1] using h

/-- Membership of the Lp-derivative pieces `w ↦ D z w h` in `L²`. -/
lemma kp_memLp_D {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (z h : Phase) : MemLp (fun w => D z w h) 2 μ := by
  have hcont : Continuous (fun w => D z w h) :=
    (hDc.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  refine MemLp.of_bound hcont.aestronglyMeasurable (C * ‖h‖) (ae_of_all _ fun w => ?_)
  exact (ContinuousLinearMap.le_opNorm (D z w) h).trans
    (mul_le_mul_of_nonneg_right (hC z w) (norm_nonneg h))

lemma kpLpD_bound {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (z h : Phase) :
    ‖MemLp.toLp (fun w => D z w h) (kp_memLp_D (μ := μ) hDc hC z h)‖ ≤ C * ‖h‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z z)
  refine kp_norm_toLp_le (kp_memLp_D (μ := μ) hDc hC z h) (mul_nonneg hC0 (norm_nonneg h)) ?_
  intro w
  have h1 : ‖(D z w) h‖ ≤ C * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm (D z w) h).trans
      (mul_le_mul_of_nonneg_right (hC z w) (norm_nonneg h))
  rwa [Real.norm_eq_abs] at h1

/-- The derivative `h ↦ [w ↦ D z w h]` as a continuous linear map into `L²(μ)`. -/
noncomputable def kpLpD {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (z : Phase) : Phase →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun h => MemLp.toLp (fun w => D z w h) (kp_memLp_D hDc hC z h)
      map_add' := fun h k => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (kp_memLp_D hDc hC z (h + k)),
          Lp.coeFn_add (MemLp.toLp (fun w => D z w h) (kp_memLp_D hDc hC z h))
            (MemLp.toLp (fun w => D z w k) (kp_memLp_D hDc hC z k)),
          MemLp.coeFn_toLp (kp_memLp_D hDc hC z h),
          MemLp.coeFn_toLp (kp_memLp_D hDc hC z k)] with w e1 e2 e3 e4
        rw [e1, e2, Pi.add_apply, e3, e4, map_add]
      map_smul' := fun c h => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (kp_memLp_D hDc hC z (c • h)),
          Lp.coeFn_smul c (MemLp.toLp (fun w => D z w h) (kp_memLp_D hDc hC z h)),
          MemLp.coeFn_toLp (kp_memLp_D hDc hC z h)] with w e1 e2 e3
        rw [RingHom.id_apply, e1, e2, Pi.smul_apply, e3, map_smul] }
    C (fun h => kpLpD_bound hDc hC z h)

lemma kpLpD_apply {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (z h : Phase) :
    kpLpD (μ := μ) hDc hC z h = MemLp.toLp (fun w => D z w h) (kp_memLp_D (μ := μ) hDc hC z h) :=
  rfl

end RieszChaos.Proofs
