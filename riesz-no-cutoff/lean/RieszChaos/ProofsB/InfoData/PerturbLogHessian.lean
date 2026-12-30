module
public import RieszChaos.ProofsB.InfoData.PerturbBracketHessian

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- A sine of a continuous linear functional has bounded phase
Hessian, with the exact squared-frequency scale. -/
theorem w1_sin_linear_hessian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V→L[ℝ] ℝ) (z : V) :
    ‖iteratedFDeriv ℝ 2 (fun w=>Real.sin (Q w)) z‖≤‖Q‖^2 := by
  have hd : fderiv ℝ (fun w=>Real.sin (Q w)) = fun w=>Real.cos (Q w) • Q :=
    funext fun w=>(Q.hasFDerivAt (x:=w)).sin.fderiv
  rw [←norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,hd]
  rw [((Q.hasFDerivAt (x:=z)).cos.smul_const Q).fderiv]
  rw [ContinuousLinearMap.norm_smulRight_apply]
  rw [norm_smul,Real.norm_eq_abs,abs_neg]
  calc
    _ ≤ 1*‖Q‖*‖Q‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- Uniform Lipschitz bound on the initial logarithmic phase
gradient, independent of m, dimension and other frozen blocks. -/
theorem w1_perturb_log_gradient_lipschitz {M m ell : ℕ} {a : ℝ} {C : ℕ→ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ}
    (H : W1PerturbInput M m ell a C B h)
    (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) (L : ℝ) :
    ∀ z w,
      ‖fderiv ℝ (fun x=>Real.log (w1PerturbDatum L B h η x)) z-
        fderiv ℝ (fun x=>Real.log (w1PerturbDatum L B h η x)) w‖≤
      (6+L^2+3*C 2)*‖z-w‖ := by
  let Q : Phase→L[ℝ] ℝ := L • (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)).comp
    (ContinuousLinearMap.snd ℝ Pos Pos)
  have hQ : ‖Q‖≤|L| := by
    unfold Q
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hp : ‖EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 3)‖≤1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v=>?_
      change |v 0|≤1*‖v‖
      simpa only [one_mul,Real.norm_eq_abs] using PiLp.norm_apply_le (p:=2) v (0:Fin 3)
    exact (mul_le_mul hp (ContinuousLinearMap.norm_snd_le ℝ Pos Pos) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  let S := fun z : Phase=>∑ i,η i*h i z
  let U := fun z : Phase=>Real.sin (Q z)+B z+S z
  have htwo : (2:ℕ∞) ≤ ((M+10:ℕ):ℕ∞) := by exact_mod_cast (show 2≤M+10 by omega)
  have htwo' : (2:ℕ∞ω) ≤ ((M+10:ℕ):ℕ∞) := WithTop.coe_le_coe.mpr htwo
  have hB : ContDiff ℝ 2 B := H.background_reg.of_le htwo' 
  have hh (i : Fin ell) : ContDiff ℝ 2 (h i) :=
    (H.bump_reg i).of_le htwo'
  have hS : ContDiff ℝ 2 S := ContDiff.sum (fun i _=>contDiff_const.mul (hh i))
  have hsin : ContDiff ℝ 2 (fun z=>Real.sin (Q z)) := Q.contDiff.sin
  have hU : ContDiff ℝ 2 U := (hsin.add hB).add hS
  have hSbd (z : Phase) : ‖iteratedFDeriv ℝ 2 S z‖≤2*C 2 := by
    unfold S
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>contDiffAt_const.mul (hh i).contDiffAt)]
    calc
      _ ≤ ∑ i,‖iteratedFDeriv ℝ 2 (fun z=>η i*h i z) z‖ := norm_sum_le _ _
      _ = ∑ i,|η i| *‖iteratedFDeriv ℝ 2 (h i) z‖ := by
        apply sum_congr rfl
        intro i _
        rw [show (fun z=>η i*h i z)=(fun z=>η i • h i z) by rfl,
          iteratedFDeriv_const_smul_apply' (hh i).contDiffAt,norm_smul,Real.norm_eq_abs]
      _ ≤ ∑ i,2*a*‖iteratedFDeriv ℝ 2 (h i) z‖ := sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_right (hη i) (norm_nonneg _)
      _ = 2*a*(∑ i,‖iteratedFDeriv ℝ 2 (h i) z‖) := (mul_sum _ _ _).symm
      _ ≤ 2*a*(C 2*(m:ℝ)^(3+2)) :=
        mul_le_mul_of_nonneg_left (H.bumps_bound 2 (by omega) z) (by linarith [H.a_pos])
      _ = 2*C 2*(a*(m:ℝ)^(3+2)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (by norm_num) (H.const_nonneg 2))
        (w1_perturb_amplitude H 2 (by omega))
  have hUbd (z : Phase) : ‖iteratedFDeriv ℝ 2 U z‖≤L^2+3*C 2 := by
    unfold U
    rw [fun_iteratedFDeriv_add_apply (hsin.add hB).contDiffAt hS.contDiffAt,
      fun_iteratedFDeriv_add_apply hsin.contDiffAt hB.contDiffAt]
    have hSin := (w1_sin_linear_hessian Q z).trans (pow_le_pow_left₀ (norm_nonneg _) hQ 2)
    rw [sq_abs] at hSin
    have hsum := norm_add_le (iteratedFDeriv ℝ 2 (fun z=>Real.sin (Q z)) z) (iteratedFDeriv ℝ 2 B z)
    exact (norm_add_le _ _).trans (by linarith [hsum,H.background_bound 2 (by omega) z,hSbd z])
  have hUL (z w : Phase) : ‖fderiv ℝ U z-fderiv ℝ U w‖≤(L^2+3*C 2)*‖z-w‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _=>(hU.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x)
      (fun x _=>by rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hUbd x)
      (mem_univ _) (mem_univ _)
  have hlog : (fun z=>Real.log (w1PerturbDatum L B h η z))=
      fun z=>U z-japaneseBracket z-Real.log (∫ y,w1PerturbWeight L B h η y) := by
    funext z
    have hp := (w1_perturb_initial_mass H η hη L).2.1 z
    unfold w1PerturbDatum at hp ⊢
    have hZ := (div_pos_iff.mp hp).resolve_right (fun h=>not_lt_of_gt (Real.exp_pos _) h.1) |>.2
    rw [Real.log_div (show w1PerturbWeight L B h η z ≠ 0 from Real.exp_ne_zero _) hZ.ne']
    unfold w1PerturbWeight U S Q
    rw [Real.log_exp]
    change -japaneseBracket z+Real.sin (L*(velocity z) 0)+B z+_ - _=
      Real.sin (L*(velocity z) 0)+B z+_ - japaneseBracket z-_
    ring
  have hd (z : Phase) : fderiv ℝ (fun x=>Real.log (w1PerturbDatum L B h η x)) z =
      fderiv ℝ U z-fderiv ℝ japaneseBracket z := by
    rw [hlog]
    exact ((hU.differentiable (by norm_num) z).hasFDerivAt.sub
      (w1_jb_smooth.differentiable (by simp) z).hasFDerivAt |>.sub_const _).fderiv
  intro z w
  rw [hd,hd,show (fderiv ℝ U z-fderiv ℝ japaneseBracket z)-
    (fderiv ℝ U w-fderiv ℝ japaneseBracket w)=
    (fderiv ℝ U z-fderiv ℝ U w)-(fderiv ℝ japaneseBracket z-fderiv ℝ japaneseBracket w) by abel]
  exact (norm_sub_le _ _).trans (by linarith [hUL z w,w1_jb_fderiv_lipschitz z w])

end RieszChaos.ProofsB
