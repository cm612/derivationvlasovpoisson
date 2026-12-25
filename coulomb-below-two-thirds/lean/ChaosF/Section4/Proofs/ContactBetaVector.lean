module
public import ChaosF.Section4.Proofs.ContactBetaProd
public import ChaosF.Setting.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product of finitely many affine pullbacks of the exponential factor,
with quantitative estimates independent of positions of the centres. -/
theorem cb_affine_prod {ι : Type*} (S : Finset ι) (L : ι → E →L[ℝ] ℝ) (a : ι → ℝ)
    (n : ℕ) (hn : n≤3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ j ∈ S, cbBeta (a j+L j y)) x‖ ≤
      (∑ j ∈ S, 2*‖L j‖)^n * (∏ j ∈ S, cbBeta (a j+L j x)) := by
  classical
  induction S using Finset.induction_on generalizing n x with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,mul_one]
    cases n with
    | zero => simp
    | succ n => rw [iteratedFDeriv_succ_const]; simp
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj,Finset.sum_insert hj]
    refine cb_relative_mul (fun y => cbBeta (a j+L j y)) (fun y => ∏ k ∈ S, cbBeta (a k+L k y))
      (2*‖L j‖) (∑ k ∈ S,2*‖L k‖) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ n hn x
    · exact cbBeta_smooth.comp (contDiff_const.add (L j).contDiff)
    · exact contDiff_prod fun k hk => cbBeta_smooth.comp (contDiff_const.add (L k).contDiff)
    · intro y; exact (cbBeta_positive _).le
    · intro y; exact Finset.prod_nonneg fun k hk => (cbBeta_positive _).le
    · intro k hk y; exact cbBeta_affine (L j) (a j) k hk y
    · exact ih

noncomputable def cbBetaVec (v : Pos) : ℝ := ∏ j : Fin 3, cbBeta (v j)

theorem cbBetaVec_pos (v : Pos) : 0<cbBetaVec v := Finset.prod_pos fun j _ => cbBeta_positive _
theorem cbBetaVec_smooth : ContDiff ℝ (⊤ : ℕ∞) cbBetaVec :=
  contDiff_prod fun j _ => cbBeta_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) j : Pos →L[ℝ] ℝ).contDiff

theorem cb_proj_norm (j : Fin 3) : ‖EuclideanSpace.proj (𝕜 := ℝ) j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  simpa using PiLp.norm_apply_le v j

theorem cbBetaVec_affine (L : E →L[ℝ] Pos) (a : Pos) (n : ℕ) (hn : n≤3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => cbBetaVec (a+L y)) x‖ ≤
      (6*‖L‖)^n * cbBetaVec (a+L x) := by
  let L' : Fin 3 → E →L[ℝ] ℝ := fun j => (EuclideanSpace.proj j).comp L
  have he : (fun y => cbBetaVec (a+L y)) = fun y => ∏ j : Fin 3, cbBeta (a j+L' j y) := by
    funext y
    rfl
  rw [he]
  have hnorm : (∑ j : Fin 3, 2*‖L' j‖) ≤ 6*‖L‖ := by
    calc
      _ ≤ ∑ j : Fin 3, 2*‖L‖ := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (cb_proj_norm j))
      _ = _ := by simp; ring
  refine (cb_affine_prod Finset.univ L' (fun j => a j) n hn x).trans ?_
  rw [← congrFun he x]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnorm _) (cbBetaVec_pos _).le

/-- Exponential radial upper bound. The coordinate product may be used in
place of the radial bump since the Euclidean norm is dominated by the
sum of absolute coordinates. -/
theorem cbBetaVec_decay (v : Pos) : cbBetaVec v ≤ Real.exp (-‖v‖) := by
  have hn : ‖v‖ ≤ ∑ j : Fin 3, |v j| := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [Fin.sum_univ_three,Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (v 0),abs_nonneg (v 1),abs_nonneg (v 2),
        mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
        mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
        mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]
  unfold cbBetaVec
  calc
    _ ≤ ∏ j : Fin 3, Real.exp (-|v j|) :=
      Finset.prod_le_prod₀ (fun j _ => (cbBeta_positive _).le) (fun j _ => cbBeta_decay _)
    _ = Real.exp (-(∑ j : Fin 3, |v j|)) := by rw [← Real.exp_sum,Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.2 (neg_le_neg hn)

/-- A fixed displacement in the normalized variables contributes a
uniformly positive amount. -/
theorem cbBetaVec_lower (v : Pos) :
    Real.exp (-(3*(1+‖v‖))) ≤ cbBetaVec v := by
  have h (j : Fin 3) : cbRad (v j) ≤ 1+‖v‖ := by
    unfold cbRad
    apply Real.sqrt_le_iff.mpr
    have hj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    refine ⟨by positivity,?_⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [sq_abs] at hs
    nlinarith [norm_nonneg v]
  calc
    _ = ∏ _j : Fin 3, Real.exp (-(1+‖v‖)) := by
      rw [← Real.exp_sum]
      simp; ring
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      (fun j _ => Real.exp_le_exp.2 (neg_le_neg (h j)))

end ChaosF.Proofs
