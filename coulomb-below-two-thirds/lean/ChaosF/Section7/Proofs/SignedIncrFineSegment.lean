module

public import ChaosF.Section7.Proofs.SignedIncrSegmentIntegrable
public import ChaosF.Section7.Proofs.SignedIncrCoreDerivative
public import ChaosF.Section6.Proofs.RestoreReferenceFine

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The actual fine-force increment equals its derivative along the
entire affine segment, including when that segment passes through zero. -/
theorem signed_incr_fine_segment {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (Y Q : Pos) :
    let D := fineK F.E F.Kt N
    D (Y+Q)-D Y = ∫ t in (0:ℝ)..1, fderiv ℝ D (Y+t • Q) Q := by
  let D := fineK F.E F.Kt N
  let ε := F.E.ε N
  let ρ := scRho N
  have hE : 0 < ε := hε
  have hrho : ε ≤ ρ := hρ
  have hρ₀ := hE.trans_le hrho
  have hD : Continuous D := (pi_core_continuous hζ hε).sub hsm.smooth.continuous
  have hdiff (x : Pos) (hx : x≠0) : ContDiffAt ℝ (⊤ : ℕ∞) D x :=
    (restore_core_contDiffAt hζ hε hx).sub hsm.smooth.contDiffAt
  have hKt (x : Pos) : ‖fderiv ℝ F.Kt x‖ ≤ Bs 1*((ρ+‖x‖)^3)⁻¹ := by
    have hh := hsm.bounds 1 x
    simp only [norm_iteratedFDeriv_one,Nat.cast_one,ρ] at hh ⊢
    norm_num at hh
    exact hh
  obtain ⟨C,hC,hder⟩ := restore_ref_fine_fderiv hζ Bs
  let A := (2*ε^(-(3:ℝ)))*ε^sigmaStar
  let B := max 0 (Bs 1)*(ρ^3)⁻¹
  let W := (3*C)*(ε^3)⁻¹
  let K := A+B+W
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hbound (x : Pos) (hx : x≠0) : ‖fderiv ℝ D x‖ ≤ K*(1+‖x‖^(-sigmaStar)) := by
    have hxn : 0<‖x‖ := norm_pos_iff.mpr hx
    have hpow : 0 ≤ ‖x‖^(-sigmaStar) := Real.rpow_nonneg hxn.le _
    by_cases hxR : ‖x‖ < 3*ε/4
    · have hcore := signed_incr_core_inner_deriv hζ ε hE x hx hxR
      have hcore' : ‖fderiv ℝ (coreForce F.E.ζ ε) x‖ ≤ A*‖x‖^(-sigmaStar) := by
        apply hcore.trans_eq
        unfold A
        rw [Real.div_rpow hxn.le hE.le,Real.rpow_neg hE.le]
        have hp := Real.rpow_pos_of_pos hE sigmaStar
        field_simp [hp.ne']
        rw [Real.rpow_neg hE.le,inv_mul_cancel₀ hp.ne']
      have hKt' : ‖fderiv ℝ F.Kt x‖ ≤ B := by
        refine (hKt x).trans ?_
        unfold B
        refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (le_max_left _ _)
        exact inv_anti₀ (pow_pos hρ₀ 3) (pow_le_pow_left₀ hρ₀.le (by linarith [norm_nonneg x]) 3)
      change ‖fderiv ℝ (coreForce F.E.ζ ε - F.Kt) x‖ ≤ _
      rw [fderiv_sub ((restore_core_contDiffAt hζ hε hx).differentiableAt (by simp))
        (hsm.smooth.differentiable (by simp) x)]
      exact (norm_sub_le _ _).trans ((add_le_add hcore' hKt').trans (by
        unfold K
        nlinarith [mul_nonneg hB hpow,mul_nonneg hW hpow]))
    · have hεr : ε/‖x‖ ≤ 2 := (div_le_iff₀ hxn).mpr (by linarith)
      have hmax : (max ε ‖x‖ ^ 3)⁻¹ ≤ (ε^3)⁻¹ :=
        inv_anti₀ (pow_pos hE 3) (pow_le_pow_left₀ hE.le (le_max_left _ _) 3)
      have hbd := (hder ε ρ hE hrho F.Kt hsm.smooth hKt x hx).2
      change ‖fderiv ℝ D x‖ ≤ _ at hbd
      have hh : ‖fderiv ℝ D x‖ ≤ W := by
        calc
          _ ≤ C*((max ε ‖x‖ ^ 3)⁻¹)*(1+ε/‖x‖) := hbd
          _ ≤ C*((ε^3)⁻¹)*3 := by gcongr; linarith
          _ = _ := by unfold W; ring
      exact hh.trans (by unfold K; nlinarith [mul_nonneg hA hpow,mul_nonneg hB hpow,mul_nonneg hW hpow])
  have hInt := signed_incr_segment_integrable D K sigmaStar hK (by norm_num [sigmaStar,eta])
    (fun x hx => (hdiff x hx).continuousAt_fderiv (by simp)) hbound Y Q
  exact signed_incr_segment D hD (fun x hx => (hdiff x hx).differentiableAt (by simp)) Y Q hInt

end ChaosF.S7
