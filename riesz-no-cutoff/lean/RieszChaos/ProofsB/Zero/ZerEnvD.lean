module

public import RieszChaos.ProofsB.Zero.ZerEnvB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-! # Iterated derivatives of a convolution with a smooth compactly supported kernel

Mathlib gives only the first derivative of a convolution.  We prove by
induction on `n`, generalising over the codomain `V` of the kernel (the first
derivative of a `V`-valued kernel is `Phase →L V`-valued), that for a
nonnegative continuous weight `w`,
`‖D^n (w ⋆ ρ) x‖ ≤ ∫ w(t) ‖D^n ρ(x - t)‖ dt`. -/

/-- Norm bound for iterated derivatives of `w ⋆ ρ`, uniform in the codomain. -/
theorem zer_iter_conv (n : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : Phase → ℝ) (ρ : Phase → V), Continuous w → (∀ t, 0 ≤ w t) →
    ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → ∀ x : Phase,
    ‖iteratedFDeriv ℝ n (convolution w ρ
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) volume) x‖ ≤
      ∫ t, w t * ‖iteratedFDeriv ℝ n ρ (x - t)‖ := by
  induction n with
  | zero =>
    intro V _ _ w ρ hwc hw0 hρ hcs x
    rw [norm_iteratedFDeriv_zero, convolution_def]
    show ‖∫ t, (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V) (w t) (ρ (x - t)) ∂volume‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext t
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [norm_smul, Real.norm_of_nonneg (hw0 t), norm_iteratedFDeriv_zero]
  | succ n ih =>
    intro V _ _ w ρ hwc hw0 hρ hcs x
    have _hinv1 := zer_phase_addLeft_inst
    have _hinv2 := zer_phase_neg_inst
    have hloc : LocallyIntegrable w volume := hwc.locallyIntegrable
    have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
    set L : ℝ →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.lsmul ℝ ℝ with hLdef
    set L' : ℝ →L[ℝ] (Phase →L[ℝ] V) →L[ℝ] (Phase →L[ℝ] V) :=
      ContinuousLinearMap.lsmul ℝ ℝ with hL'def
    have hLeq : L.precompR Phase = L' := by
      refine ContinuousLinearMap.ext fun r => ContinuousLinearMap.ext fun φ =>
        ContinuousLinearMap.ext fun y => ?_
      simp [hLdef, hL'def]
    have hder : ∀ y, HasFDerivAt (convolution w ρ L volume)
        (convolution w (fderiv ℝ ρ) (L.precompR Phase) volume y) y :=
      fun y => hcs.hasFDerivAt_convolution_right (L := L) (μ := volume) hloc hρ1 y
    have hfd : fderiv ℝ (convolution w ρ L volume) = convolution w (fderiv ℝ ρ) L' volume := by
      funext y
      rw [(hder y).fderiv, hLeq]
    have hnorm := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := n)
      (f := convolution w ρ L volume) (x := x)
    rw [← hnorm, hfd]
    have hρd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ρ) := ContDiff.fderiv_right (𝕜 := ℝ) hρ (by simp)
    refine (ih (Phase →L[ℝ] V) w (fderiv ℝ ρ) hwc hw0 hρd (HasCompactSupport.fderiv (𝕜 := ℝ) hcs) x).trans (le_of_eq ?_)
    congr 1
    funext t
    rw [norm_iteratedFDeriv_fderiv]

/-- The derivative bound for the smoothed envelope: `‖D^n g1 x‖ ≤ e · K_n · zerEnv s x`,
with `K_n = ∫ ‖D^n ρ‖`. -/
noncomputable def zerK (n : ℕ) : ℝ := ∫ y, ‖iteratedFDeriv ℝ n zerRho y‖

theorem zerG1_iter_bound {s : Phase → ℝ} (hs0 : ∀ z, 0 ≤ s z) {M : ℝ} (hM : ∀ z, s z ≤ M)
    (n : ℕ) (x : Phase) :
    ‖iteratedFDeriv ℝ n (zerG1 s) x‖ ≤ Real.exp 1 * zerEnv s x * zerK n := by
  have h := zer_iter_conv n ℝ (zerEnv s) zerRho (zerEnv_continuous hs0 hM)
    (zerEnv_nonneg hs0 hM) zerRho_contDiff zerRho_cs x
  refine h.trans ?_
  have hpt : ∀ t : Phase, zerEnv s t * ‖iteratedFDeriv ℝ n zerRho (x - t)‖
      ≤ Real.exp 1 * zerEnv s x * ‖iteratedFDeriv ℝ n zerRho (x - t)‖ := by
    intro t
    by_cases ht : ‖x - t‖ ≤ 1
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h1 := zerEnv_le_mul hs0 hM t x
      rw [norm_sub_rev] at h1
      have he : Real.exp ‖x - t‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr ht
      exact h1.trans (mul_le_mul_of_nonneg_right he (zerEnv_nonneg hs0 hM x))
    · push_neg at ht
      rw [zerRho_iter_zero n ht]
      simp
  have hc1 : Continuous (iteratedFDeriv ℝ n zerRho) :=
    zerRho_contDiff.continuous_iteratedFDeriv (by simp)
  have hcont : Continuous fun t : Phase => ‖iteratedFDeriv ℝ n zerRho (x - t)‖ :=
    hc1.norm.comp (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport fun t : Phase => ‖iteratedFDeriv ℝ n zerRho (x - t)‖ :=
    ((zerRho_cs.iteratedFDeriv n).norm).comp_homeomorph (Homeomorph.subLeft x)
  have hInt : Integrable fun t : Phase => Real.exp 1 * zerEnv s x *
      ‖iteratedFDeriv ℝ n zerRho (x - t)‖ :=
    (hcont.integrable_of_hasCompactSupport hcs).const_mul _
  have hsub := zer_integral_sub_left (fun y => ‖iteratedFDeriv ℝ n zerRho y‖) x
  calc ∫ t, zerEnv s t * ‖iteratedFDeriv ℝ n zerRho (x - t)‖
      ≤ ∫ t, Real.exp 1 * zerEnv s x * ‖iteratedFDeriv ℝ n zerRho (x - t)‖ :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun t =>
            mul_nonneg (zerEnv_nonneg hs0 hM t) (norm_nonneg _))
          hInt (Filter.Eventually.of_forall hpt)
    _ = Real.exp 1 * zerEnv s x * ∫ t, ‖iteratedFDeriv ℝ n zerRho (x - t)‖ :=
        integral_const_mul _ _
    _ = Real.exp 1 * zerEnv s x * zerK n := by
        unfold zerK
        rw [hsub]

end RieszChaos.ProofsB
