module

public import ChaosF.Final.Proofs.WpoE

/-! # Job WPO, step W3b (E4): derivatives of the mollification fall on the kernel.

`wpo_convK η ψ z = ∫ ψ(z - y) • η y` for a smooth compactly supported kernel `η` (any normed space `E`) and a
continuous scalar `ψ`.  Its iterated derivatives are `∫ ψ(z - y) • ∂^k η y` (Mathlib's convolution derivative,
induction on `k` through the curry isometry).  Also: the product Lebesgue measure on `Phase` is invariant under
translations and negation (not available by instance search). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

instance wpoPhase_addLeft : (volume : Measure Phase).IsAddLeftInvariant := by
  constructor
  intro g
  have h := (measurePreserving_add_left (volume : Measure Pos) g.1).prod
    (measurePreserving_add_left (volume : Measure Pos) g.2)
  have e : (fun p : Phase => g + p) = Prod.map (fun x : Pos => g.1 + x) (fun x : Pos => g.2 + x) := by
    funext p; rfl
  rw [e]
  exact h.map_eq

instance wpoPhase_neg : (volume : Measure Phase).IsNegInvariant := by
  constructor
  have hn : MeasurePreserving (fun x : Pos => -x) volume volume :=
    ⟨measurable_neg, (inferInstance : (volume : Measure Pos).IsNegInvariant).neg_eq_self⟩
  have h := hn.prod hn
  have e : (fun p : Phase => -p) = Prod.map (fun x : Pos => -x) (fun x : Pos => -x) := by
    funext p; rfl
  show Measure.map (fun p : Phase => -p) volume = volume
  rw [e]
  exact h.map_eq

section K

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Scalar multiplication `ℝ × E → E` as a continuous bilinear map. -/
noncomputable def wpoSmul (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ E)

omit [CompleteSpace E] in
theorem wpoSmul_apply' (c : ℝ) (x : E) : wpoSmul E c x = c • x := by
  simp [wpoSmul]

/-- The mollification with the kernel `η` (possibly vector valued). -/
noncomputable def wpo_convK (η : Phase → E) (ψ : Phase → ℝ) (z : Phase) : E :=
  ∫ y : Phase, ψ (z - y) • η y

theorem wpo_mol_eq_convK (ψ η : Phase → ℝ) : wpo_mol ψ η = wpo_convK η ψ := by
  funext z
  unfold wpo_mol wpo_convK
  simp [mul_comm]

omit [CompleteSpace E] in
theorem wpo_convK_sub (η : Phase → E) (ψ : Phase → ℝ) (z : Phase) :
    wpo_convK η ψ z = ∫ t : Phase, ψ t • η (z - t) := by
  unfold wpo_convK
  have h := integral_sub_left_eq_self (μ := volume) (fun t : Phase => ψ t • η (z - t)) z
  simp only [sub_sub_cancel] at h
  exact h

theorem wpo_convK_eq_conv (η : Phase → E) (ψ : Phase → ℝ) :
    wpo_convK η ψ = ψ ⋆[wpoSmul E, volume] η := by
  funext z
  rw [wpo_convK_sub, convolution_def]
  simp only [wpoSmul_apply']

/-- Derivative of the mollification of a `C^1` kernel: the derivative falls on the kernel. -/
theorem wpo_convK_hasFDerivAt {η : Phase → E} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    {ψ : Phase → ℝ} (hψ : Continuous ψ) (z : Phase) :
    HasFDerivAt (wpo_convK η ψ) (wpo_convK (fderiv ℝ η) ψ z) z := by
  have hf : LocallyIntegrable ψ volume := hψ.locallyIntegrable
  have h := hηc.hasFDerivAt_convolution_right (L := wpoSmul E) hf hη z
  rw [wpo_convK_eq_conv]
  convert h using 1
  rw [wpo_convK_sub, convolution_def]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by
    first
    | rfl
    | exact ContinuousLinearMap.ext fun w => by simp [wpoSmul_apply', ContinuousLinearMap.precompR_apply]

omit [CompleteSpace E] in
theorem wpo_int_kernel {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (η : Phase → X)
    (hη : Continuous η) (hηc : HasCompactSupport η) (ψ : Phase → ℝ) (hψ : Continuous ψ) (z : Phase) :
    Integrable (fun y : Phase => ψ (z - y) • η y) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hψ.comp (continuous_const.sub continuous_id)).smul hη
  · exact hηc.smul_left

/-- A linear isometry commutes with the Bochner integral of a scalar-weighted family. -/
theorem wpo_integral_isoLin {Y Y' : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] (A : Y ≃ₗᵢ[ℝ] Y') (f : Phase → ℝ)
    (v : Phase → Y) (hint : Integrable (fun y => f y • v y)) :
    ∫ y, f y • A (v y) = A (∫ y, f y • v y) := by
  have h : ∀ y, f y • A (v y) = A.toContinuousLinearEquiv.toContinuousLinearMap (f y • v y) := fun y => by
    simp
  simp_rw [h]
  exact ContinuousLinearMap.integral_comp_comm _ hint

/-- (E4) Iterated derivatives of the mollification: the derivatives fall on the kernel. -/
theorem wpo_convK_iter (k : ℕ) : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (η : Phase → X), ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → ∀ (ψ : Phase → ℝ), Continuous ψ →
    ∀ z : Phase, iteratedFDeriv ℝ k (wpo_convK η ψ) z = ∫ y : Phase, ψ (z - y) • iteratedFDeriv ℝ k η y := by
  induction k with
  | zero =>
    intro X _ _ _ η hη hηc ψ hψ z
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    have key := wpo_integral_isoLin (continuousMultilinearCurryFin0 ℝ Phase X).symm
      (fun y => ψ (z - y)) (fun y => η y) (wpo_int_kernel η hη.continuous hηc ψ hψ z)
    rw [key]
    rfl
  | succ k ih =>
    intro X _ _ _ η hη hηc ψ hψ z
    have hη1 : ContDiff ℝ 1 η := hη.of_le (by exact_mod_cast le_top)
    have hfd : ∀ y, fderiv ℝ (wpo_convK η ψ) y = wpo_convK (fderiv ℝ η) ψ y := fun y =>
      (wpo_convK_hasFDerivAt hη1 hηc hψ y).fderiv
    have hη' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ η) := ((contDiff_infty_iff_fderiv (𝕜 := ℝ)).mp hη).2
    have hIH := ih (Phase →L[ℝ] X) (fderiv ℝ η) hη' (hηc.fderiv (𝕜 := ℝ)) ψ hψ
    have hcomm : ∀ y, iteratedFDeriv ℝ k (fderiv ℝ η) y =
        (continuousMultilinearCurryRightEquiv' ℝ k Phase X) (iteratedFDeriv ℝ (k + 1) η y) := by
      intro y
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, hfd]
    rw [hIH z]
    simp only [hcomm]
    have key := wpo_integral_isoLin (Y := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Phase) X)
      (Y' := ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase) (Phase →L[ℝ] X))
      (continuousMultilinearCurryRightEquiv' ℝ k Phase X)
      (fun y => ψ (z - y)) (fun y => iteratedFDeriv ℝ (k + 1) η y)
      (wpo_int_kernel _ (hη.continuous_iteratedFDeriv (m := k + 1) (by exact_mod_cast le_top))
        (hηc.iteratedFDeriv (k + 1)) ψ hψ z)
    erw [key]
    simp

end K

end ChaosF.Proofs
