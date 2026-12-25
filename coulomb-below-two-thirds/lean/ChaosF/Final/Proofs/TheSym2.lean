module

public import ChaosF.Final.Proofs.TheSym1
public import ChaosF.Final.Proofs.TheLadder
public import CoulombCutoff.Infra.Potential.Derivative

/-! # Symmetry of `D E`, step 2: integration by parts and the limit `η → 0⁺`

For a density `ρ` of class `C¹` with `ρ`, `Dρ` integrable and bounded, the vector field
`x ↦ ∫ (Dρ(y) ξ) • K(x - y) dy` (`K` the Coulomb kernel) has a symmetric derivative:
`tsy_symm_gen` (integration by parts against the regularised kernel `tsy_K η`, then `η → 0⁺`).
`tsy_symm_E` applies this to `E f t` (`tsc_symm`), using the density bounds of `ex_velocity_integral`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open CoulombCutoff RepulsiveChaos.ExampleSplit
open scoped ContDiff

lemma tsy_K_cont {η : ℝ} (hη : 0 < η) : Continuous (tsy_K η) := by
  unfold tsy_K
  exact Continuous.smul (Continuous.rpow_const (by unfold tsy_c; fun_prop)
    fun w => Or.inl (tsy_c_pos hη w).ne') continuous_id

lemma tsy_fd_bound {ρ : Pos → ℝ} {R₁ : ℝ} (hR₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ R₁) (y v : Pos) :
    |fderiv ℝ ρ y v| ≤ R₁ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hR₁ y) (norm_nonneg _))

/-- Pointwise majorant, uniform in `η`: `‖a(y) K_η(x - y)‖ ≤ R ‖kNear(x - y)‖ + |a(y)|`. -/
lemma tsy_maj {a : Pos → ℝ} {R : ℝ} (hR : ∀ y, |a y| ≤ R) (η : ℝ) (x y : Pos) :
    ‖a y • tsy_K η (x - y)‖ ≤ R * ‖kNear 1 (x - y)‖ + ‖a y‖ := by
  have hK : ‖tsy_K η (x - y)‖ ≤ ‖kNear 1 (x - y)‖ + ‖kFar 1 (x - y)‖ := by
    refine (tsy_K_le η (x - y)).trans ?_
    rw [← kNear_add_kFar 1 (x - y)]
    exact norm_add_le _ _
  have hF : ‖kFar 1 (x - y)‖ ≤ 1 := by simpa using norm_kFar_le 1 (x - y)
  have h1 : |a y| * ‖kNear 1 (x - y)‖ ≤ R * ‖kNear 1 (x - y)‖ :=
    mul_le_mul_of_nonneg_right (hR y) (norm_nonneg _)
  have h2 : |a y| * ‖kFar 1 (x - y)‖ ≤ |a y| := mul_le_of_le_one_right (abs_nonneg _) hF
  simp only [norm_smul, Real.norm_eq_abs]
  calc |a y| * ‖tsy_K η (x - y)‖ ≤ |a y| * (‖kNear 1 (x - y)‖ + ‖kFar 1 (x - y)‖) :=
        mul_le_mul_of_nonneg_left hK (abs_nonneg _)
    _ = |a y| * ‖kNear 1 (x - y)‖ + |a y| * ‖kFar 1 (x - y)‖ := by ring
    _ ≤ R * ‖kNear 1 (x - y)‖ + |a y| := by linarith

lemma tsy_maj_int {a : Pos → ℝ} (ha : Integrable a) (R : ℝ) (x : Pos) :
    Integrable (fun y => R * ‖kNear 1 (x - y)‖ + ‖a y‖) :=
  (((integrable_kNear 1).comp_sub_left x).norm.const_mul R).add ha.norm

lemma tsy_int_K {a : Pos → ℝ} (ha : Integrable a) {R : ℝ} (hR : ∀ y, |a y| ≤ R) {η : ℝ} (hη : 0 < η)
    (x : Pos) : Integrable (fun y => a y • tsy_K η (x - y)) := by
  refine Integrable.mono' (tsy_maj_int ha R x) ?_ (Filter.Eventually.of_forall fun y => tsy_maj hR η x y)
  exact ha.aestronglyMeasurable.smul
    ((tsy_K_cont hη).comp (continuous_const.sub continuous_id)).aestronglyMeasurable

lemma tsy_int_DK {ρ : Pos → ℝ} (hint : Integrable ρ) {η : ℝ} (hη : 0 < η) (x v : Pos) :
    Integrable (fun y => ρ y • tsy_DK η (x - y) v) := by
  refine Integrable.mono' (hint.norm.const_mul (4 * (η ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖)) ?_
    (Filter.Eventually.of_forall fun y => ?_)
  · exact hint.aestronglyMeasurable.smul
      ((tsy_DK_apply_cont hη v).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · calc ‖ρ y • tsy_DK η (x - y) v‖ = |ρ y| * ‖tsy_DK η (x - y) v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |ρ y| * (4 * (η ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (tsy_DK_norm hη _ v) (abs_nonneg _)
      _ = (4 * (η ^ 2) ^ (-(3 / 2 : ℝ)) * ‖v‖) * ‖ρ y‖ := by rw [Real.norm_eq_abs]; ring

/-- Integration by parts in `y` against the regularised kernel (`η > 0`). -/
theorem tsy_ibp {ρ : Pos → ℝ} (hρ : ContDiff ℝ 1 ρ) (hint : Integrable ρ)
    (hint' : Integrable (fun y => fderiv ℝ ρ y)) {R R₁ : ℝ} (hR : ∀ y, |ρ y| ≤ R)
    (hR₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ R₁) {η : ℝ} (hη : 0 < η) (x v : Pos) :
    ∫ y, (fderiv ℝ ρ y v) • tsy_K η (x - y) = ∫ y, ρ y • tsy_DK η (x - y) v := by
  have hf : ∀ y, HasFDerivAt ρ (fderiv ℝ ρ y) y := fun y => (hρ.differentiable one_ne_zero y).hasFDerivAt
  have hKd : ∀ y, HasFDerivAt (fun y => tsy_K η (x - y))
      ((tsy_DK η (x - y)).comp (-ContinuousLinearMap.id ℝ Pos)) y := fun y =>
    (tsy_hasFDerivAt hη (x - y)).comp y ((hasFDerivAt_id y).const_sub x)
  have h1 : Integrable (fun y => ContinuousLinearMap.lsmul ℝ ℝ (fderiv ℝ ρ y v) (tsy_K η (x - y))) := by
    simpa using tsy_int_K (integrable_fderiv_apply hint' v) (R := R₁ * ‖v‖)
      (fun y => tsy_fd_bound hR₁ y v) hη x
  have h2 : Integrable (fun y => ContinuousLinearMap.lsmul ℝ ℝ (ρ y)
      (((tsy_DK η (x - y)).comp (-ContinuousLinearMap.id ℝ Pos)) v)) := by
    simpa using (tsy_int_DK hint hη x v).neg
  have h3 : Integrable (fun y => ContinuousLinearMap.lsmul ℝ ℝ (ρ y) (tsy_K η (x - y))) := by
    simpa using tsy_int_K hint hR hη x
  have hIBP := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := ρ) (f' := fun y => fderiv ℝ ρ y) (g := fun y => tsy_K η (x - y))
    (g' := fun y => (tsy_DK η (x - y)).comp (-ContinuousLinearMap.id ℝ Pos)) (v := v)
    (B := ContinuousLinearMap.lsmul ℝ ℝ) h1 h2 h3 (fun y _ => hf y) (fun y _ => hKd y)
  have hneg0 : (-ContinuousLinearMap.id ℝ Pos) v = -v := by simp
  simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.comp_apply, hneg0,
    map_neg, smul_neg, integral_neg, neg_inj] at hIBP
  exact hIBP.symm

/-- Symmetry at fixed `η > 0`: `⟪k, ∫ (Dρ ξ) K_η⟫ = ⟪ξ, ∫ (Dρ k) K_η⟫`. -/
theorem tsy_sym_eta {ρ : Pos → ℝ} (hρ : ContDiff ℝ 1 ρ) (hint : Integrable ρ)
    (hint' : Integrable (fun y => fderiv ℝ ρ y)) {R R₁ : ℝ} (hR : ∀ y, |ρ y| ≤ R)
    (hR₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ R₁) {η : ℝ} (hη : 0 < η) (x ξ k : Pos) :
    inner ℝ k (∫ y, (fderiv ℝ ρ y ξ) • tsy_K η (x - y)) =
      inner ℝ ξ (∫ y, (fderiv ℝ ρ y k) • tsy_K η (x - y)) := by
  rw [tsy_ibp hρ hint hint' hR hR₁ hη x ξ, tsy_ibp hρ hint hint' hR hR₁ hη x k]
  have e1 : inner ℝ k (∫ y, ρ y • tsy_DK η (x - y) ξ) = ∫ y, ρ y * inner ℝ k (tsy_DK η (x - y) ξ) := by
    have h := (innerSL ℝ k).integral_comp_comm (tsy_int_DK hint hη x ξ)
    simp only [coe_innerSL_apply, real_inner_smul_right] at h
    exact h.symm
  have e2 : inner ℝ ξ (∫ y, ρ y • tsy_DK η (x - y) k) = ∫ y, ρ y * inner ℝ ξ (tsy_DK η (x - y) k) := by
    have h := (innerSL ℝ ξ).integral_comp_comm (tsy_int_DK hint hη x k)
    simp only [coe_innerSL_apply, real_inner_smul_right] at h
    exact h.symm
  rw [e1, e2]
  simp only [tsy_DK_symm]

/-- The limit `η → 0⁺` of the regularised integrals is the Coulomb integral. -/
theorem tsy_lim {ρ : Pos → ℝ} (hint' : Integrable (fun y => fderiv ℝ ρ y)) {R₁ : ℝ}
    (hR₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ R₁) (x v : Pos) :
    Tendsto (fun η : ℝ => ∫ y, (fderiv ℝ ρ y v) • tsy_K η (x - y)) (𝓝[>] 0)
      (𝓝 (∫ y, (fderiv ℝ ρ y v) • coulombKernel 1 (x - y))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => (R₁ * ‖v‖) * ‖kNear 1 (x - y)‖ + ‖fderiv ℝ ρ y v‖)
    (eventually_mem_nhdsWithin.mono fun η hη =>
      (tsy_int_K (integrable_fderiv_apply hint' v) (fun y => tsy_fd_bound hR₁ y v) hη x).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η => Filter.Eventually.of_forall fun y =>
      tsy_maj (fun y => tsy_fd_bound hR₁ y v) η x y)
    (tsy_maj_int (integrable_fderiv_apply hint' v) (R₁ * ‖v‖) x)
    (Filter.Eventually.of_forall fun y => (tendsto_const_nhds (x := fderiv ℝ ρ y v)).smul (tsy_K_tendsto (x - y)))

/-- Symmetry of the derivative of the regularised Coulomb integral `x ↦ ∫ (Dρ(y) ξ) K(x - y) dy`. -/
theorem tsy_symm_gen {ρ : Pos → ℝ} (hρ : ContDiff ℝ 1 ρ) (hint : Integrable ρ)
    (hint' : Integrable (fun y => fderiv ℝ ρ y)) {R R₁ : ℝ} (hR : ∀ y, |ρ y| ≤ R)
    (hR₁ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ R₁) (x ξ k : Pos) :
    inner ℝ (∫ y, (fderiv ℝ ρ y ξ) • coulombKernel 1 (x - y)) k =
      inner ℝ (∫ y, (fderiv ℝ ρ y k) • coulombKernel 1 (x - y)) ξ := by
  have h1 : Tendsto (fun η : ℝ => inner ℝ k (∫ y, (fderiv ℝ ρ y ξ) • tsy_K η (x - y))) (𝓝[>] 0)
      (𝓝 (inner ℝ k (∫ y, (fderiv ℝ ρ y ξ) • coulombKernel 1 (x - y)))) :=
    (tendsto_const_nhds (x := k)).inner (tsy_lim hint' hR₁ x ξ)
  have h2 : Tendsto (fun η : ℝ => inner ℝ ξ (∫ y, (fderiv ℝ ρ y k) • tsy_K η (x - y))) (𝓝[>] 0)
      (𝓝 (inner ℝ ξ (∫ y, (fderiv ℝ ρ y k) • coulombKernel 1 (x - y)))) :=
    (tendsto_const_nhds (x := ξ)).inner (tsy_lim hint' hR₁ x k)
  have heq : (fun η : ℝ => inner ℝ k (∫ y, (fderiv ℝ ρ y ξ) • tsy_K η (x - y))) =ᶠ[𝓝[>] 0]
      (fun η : ℝ => inner ℝ ξ (∫ y, (fderiv ℝ ρ y k) • tsy_K η (x - y))) :=
    eventually_mem_nhdsWithin.mono fun η hη => tsy_sym_eta hρ hint hint' hR hR₁ hη x ξ k
  have hu := tendsto_nhds_unique h1 (h2.congr' heq.symm)
  exact (real_inner_comm _ _).symm.trans (hu.trans (real_inner_comm _ _))

/-- The density `ρ_t = ∫ f_t(·, v) dv` of the solution: the bounds needed by `tsy_symm_gen`. -/
theorem tsy_density {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    ∃ R R₁ : ℝ, ContDiff ℝ 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) ∧
      Integrable (fun x : Pos => ∫ v : Pos, f t (x, v)) ∧
      Integrable (fun y => fderiv ℝ (fun x : Pos => ∫ v : Pos, f t (x, v)) y) ∧
      (∀ x : Pos, |∫ v : Pos, f t (x, v)| ≤ R) ∧
      (∀ x : Pos, ‖fderiv ℝ (fun x : Pos => ∫ v : Pos, f t (x, v)) x‖ ≤ R₁) := by
  have hM1 : MS f φ 1 := ms_le (show (1 : ℕ) ≤ 2 by norm_num) (the_ladder hS 2 le_rfl).1
  obtain ⟨C, c, hc, H⟩ := the_density_decay hS (m := 1) le_rfl hM1
  have hH := H t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨R₀, -, hV⟩ := ex_velocity_integral 1 hc
  obtain ⟨h1, h2, h3, -⟩ := hV C (f t) hH.1 hH.2
  refine ⟨|C| * R₀, |C| * R₀, h1, ?_, ?_, ?_, ?_⟩
  · have := (h3 0 (Nat.zero_le _)).norm
    simp only [norm_iteratedFDeriv_zero] at this
    exact (integrable_norm_iff h1.continuous.aestronglyMeasurable).1 this
  · have := (h3 1 le_rfl).norm
    simp only [norm_iteratedFDeriv_one] at this
    exact (integrable_norm_iff (h1.continuous_fderiv (by norm_num)).aestronglyMeasurable).1 this
  · intro x
    have := h2 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  · intro x
    have := h2 1 le_rfl x
    rwa [norm_iteratedFDeriv_one] at this

/-- S1 for the self-field: `D E_t(x)` is symmetric for `t ∈ (-1, 2)` (the statement of `tsc_symm`). -/
theorem tsy_symm_E {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) (x ξ k : Pos) :
    inner ℝ (fderiv ℝ (RepulsiveChaos.E f t) x ξ) k = inner ℝ (fderiv ℝ (RepulsiveChaos.E f t) x k) ξ := by
  obtain ⟨R, R₁, hC, hI, hI', hR, hR₁⟩ := tsy_density hS ht
  have hEq : RepulsiveChaos.E f t = kernelConv 1 (fun x : Pos => ∫ v : Pos, f t (x, v)) :=
    selfField_eq_kernelConv 1 f t
  rw [hEq, fderiv_kernelConv_apply 1 hC hI hI' hR hR₁ x ξ, fderiv_kernelConv_apply 1 hC hI hI' hR hR₁ x k]
  exact tsy_symm_gen hC hI hI' hR hR₁ x ξ k

end ChaosF.Proofs
