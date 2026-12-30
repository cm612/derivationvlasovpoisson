module

public import RieszChaos.ProofsB.Dense.TransverseVelocity
public import RieszChaos.Information.ShortDenseDefs

/-! # Uniform initial transverse directions in a prescribed profile ball -/

@[expose] public section
namespace RieszChaos
open Set
open scoped InnerProductSpace RealInnerProductSpace

theorem dense_profile_value_bound {A : ℝ} {u : CbSmoothProfile}
    (hu : u ∈ profileOA A) (z : Phase) : |(u:Phase→ℝ) z| ≤ A := by
  have hbd : BddAbove (range fun x : Phase => ‖iteratedFDeriv ℝ 0 (u:Phase→ℝ) x‖) := by
    obtain ⟨B,_,hB⟩ := u.2.2 0
    refine ⟨B,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hB x
  have hz : ‖iteratedFDeriv ℝ 0 (u:Phase→ℝ) z‖ ≤ cbSmoothSeminorm 0 u :=
    le_csSup hbd ⟨z,rfl⟩
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hz
  apply hz.trans
  have h0 : cbSmoothSeminorm 0 u≤cbNorm16 u :=
    Finset.single_le_sum (fun n _=>cbSmoothSeminorm_nonneg n u)
      (show 0 ∈ Finset.range (16+1) by decide)
  exact h0.trans (show cbNorm16 u<A from hu).le

/-- The initial half of the uniform velocity-ball selection. The
constants are explicit and uniform in the whole bounded smooth
profile ball, before any time regularity is used. -/
theorem dense_uniform_initial_score_pair (A : ℝ) (hA : 0≤A)
    (u : CbSmoothProfile) (hu : u ∈ profileOA A) :
    let f := fun _ : ℝ => normalizedExpDensity u
    ∃ v v' e : Pos, ‖e‖=1 ∧ ⟪e,v'-v⟫_ℝ=0 ∧ 1≤‖v'-v‖ ∧
      ‖v‖≤8000*(A+1) ∧ ‖v'‖≤8000*(A+1) ∧
      (1:ℝ)/24 ≤ ⟪velocityScore f 0 (0,v')-velocityScore f 0 (0,v),e⟫_ℝ := by
  dsimp only
  let f := fun _ : ℝ => normalizedExpDensity u
  let U := fun v : Pos => (u:Phase→ℝ) (0,v)
  have hU : Differentiable ℝ U := u.2.1.differentiable (by simp) |>.comp (by fun_prop)
  obtain ⟨v,v',e,he,hOrt,hSep,hv,hv',hScore⟩ :=
    Proofs.dense_transverse_velocity A hA U hU (fun v=>dense_profile_value_bound hu (0,v))
  let g := fun v : Pos => -Real.sqrt (1+‖v‖^2)+U v
  have hlog : (fun v : Pos=>Real.log (f 0 (0,v))) =
      fun v=>Real.log ((expPartition u)⁻¹)+g v := by
    funext v
    change Real.log ((expPartition u)⁻¹*Real.exp (-japaneseBracket (0,v)+U v)) = _
    rw [Real.log_mul (inv_ne_zero (expPartition_pos u).ne') (Real.exp_pos _).ne',Real.log_exp]
    simp [g,japaneseBracket,phaseNormSq]
  have hscore (w : Pos) : ⟪velocityScore f 0 (0,w),e⟫_ℝ=fderiv ℝ g w e := by
    unfold velocityScore
    rw [if_neg (normalizedExpDensity_pos u (0,w)).ne',inner_gradient_left]
    change fderiv ℝ (fun v : Pos=>Real.log (f 0 (0,v))) w e = _
    rw [hlog,fderiv_const_add]
  have h0 : 0<‖e‖ := by
    have := norm_nonneg e
    nlinarith only [he,this]
  have h3 : ‖e‖≤3 := by
    have := norm_nonneg e
    nlinarith only [he,this]
  let E := ‖e‖⁻¹ • e
  refine ⟨v,v',E,?_ ,?_ ,?_ ,hv,hv',?_⟩
  · dsimp [E]
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h0.ne']
  · dsimp [E]
    rw [real_inner_smul_left,show v'-v=-(v-v') by abel,inner_neg_right,hOrt,neg_zero,mul_zero]
  · rw [show v'-v=-(v-v') by abel,norm_neg]
    exact hSep
  · dsimp [E]
    rw [real_inner_smul_right,inner_sub_left,hscore,hscore]
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ h0).2
    change _≤fderiv ℝ g v' e-fderiv ℝ g v e
    linarith only [hScore,h3]

end RieszChaos
