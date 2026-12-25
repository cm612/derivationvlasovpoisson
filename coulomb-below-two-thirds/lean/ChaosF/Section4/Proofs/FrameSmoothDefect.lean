module
public import ChaosF.Section4.Proofs.FrameSmoothRange
public import ChaosF.Section4.Proofs.FrameSmoothBounds
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section2.Proofs.ExtKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Filter Topology
open scoped RealInnerProductSpace

/-- Smooth away from the origin, despite the non-integral inner exponent. -/
theorem frame_core_smooth_off {ζ : ℝ→ℝ} (hζ : Cutoff ζ) {a : ℝ} (ha : 0<a)
    {x : Pos} (hx : x≠0) : ContDiffAt ℝ (⊤ : ℕ∞) (coreForce ζ a) x := by
  have hr : 0<‖x‖/a := div_pos (norm_pos_iff.mpr hx) ha
  have hζc := hζ.smooth.contDiffAt (Ici_mem_nhds hr)
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ=>r^(1-sigmaStar)) (‖x‖/a) :=
    Real.contDiffAt_rpow_const_of_ne hr.ne'
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun r : ℝ=>r^(-2:ℝ)) (‖x‖/a) :=
    Real.contDiffAt_rpow_const_of_ne hr.ne'
  have hpr : ContDiffAt ℝ (⊤ : ℕ∞) (coreProfile ζ) (‖x‖/a) :=
    (hζc.mul h1).add ((contDiffAt_const.sub hζc).mul h2)
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos=>‖y‖) x := contDiffAt_norm ℝ hx
  have hpc : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos=>coreProfile ζ (‖y‖/a)) x := by
    change ContDiffAt ℝ (⊤ : ℕ∞) (coreProfile ζ ∘ fun y : Pos=>‖y‖/a) x
    exact hpr.comp x (hn.div_const a)
  have hc : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : Pos=>(a^(-2:ℝ)*coreProfile ζ (‖y‖/a)) • (‖y‖⁻¹ • y)) x :=
    (contDiffAt_const.mul hpc).smul ((hn.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id)
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [coreForce,hy]

noncomputable def frameSmoothDefect (ζ : ℝ→ℝ) (a : ℝ) : Pos→Pos :=
  fun x=>coreForce ζ a x-trK1 x

/-- The unit-scale difference has the required approximation properties. -/
theorem frame_smooth_defect_facts {ζ : ℝ→ℝ} (hζ : Cutoff ζ) {a : ℝ}
    (ha : 0<a) (ha1 : a≤1) :
    let D := frameSmoothDefect ζ a
    Continuous D ∧ (∀ x≠0,ContDiffAt ℝ (⊤ : ℕ∞) D x) ∧
      (∃ g : ℝ→ℝ,∀ x,D x=g ‖x‖ • x) ∧ (∀ x,1≤‖x‖→D x=0) := by
  intro D
  refine ⟨(pointwise_core_cont hζ ha).sub trK1_contDiff.continuous,
    fun x hx=>(frame_core_smooth_off hζ ha hx).sub trK1_contDiff.contDiffAt,?_,?_⟩
  · refine ⟨fun r=>a^(-2:ℝ)*coreProfile ζ (r/a)*r⁻¹-
        (1-Real.smoothTransition (2-2*r))*(r^3)⁻¹,fun x=>?_⟩
    by_cases hx : x=0
    · subst x
      simp [D,frameSmoothDefect,coreForce,trK1,trT_eq]
    · simp [D,frameSmoothDefect,coreForce,hx,trK1,trT_eq,trW,smul_smul,sub_smul]
  · intro x hx
    change coreForce ζ a x-trK1 x=0
    rw [xt_coreForce_far hζ ha (ha1.trans hx),trK1,trW_of_ge hx,one_smul]
    rw [trT_eq,sub_self]

theorem frame_moment_poly_unit (i : FrameMomentIndex) {x : Pos} (hx : ‖x‖≤1) :
    ‖frameMomentPoly i x‖≤1 := by
  unfold frameMomentPoly
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun k _=>norm_nonneg _) (fun k _=>?_)
  calc _ ≤ ‖EuclideanSpace.basisFun (Fin 3) ℝ (i.2 k)‖*‖x‖ := norm_inner_le_norm _ _
    _ ≤ 1 := by rw [OrthonormalBasis.norm_eq_one,one_mul]; exact hx

/-- A uniform finite bound on the normalized defect moment vector.
Only the integrable |x|^{-2} Coulomb majorant is used, not any core derivative. -/
theorem frame_smooth_defect_moment_bound :
    ∃ M : ℝ, 0≤M ∧ ∀ ζ, Cutoff ζ → ∀ a,0<a→a≤1→‖frameMoments (frameSmoothDefect ζ a)‖≤M := by
  let M := ∫ x in Metric.ball (0:Pos) 1, 2*‖x‖^(-2:ℝ)
  have hI : IntegrableOn (fun x : Pos=>2*‖x‖^(-2:ℝ)) (Metric.ball 0 1) volume :=
    (CoulombCutoff.integrableOn_rpow_norm_ball (s:=2) (r:=1) (by norm_num) one_pos).const_mul 2
  have hM : 0≤M := integral_nonneg fun x=>by positivity
  refine ⟨M,hM,fun ζ hζ a ha ha1=>?_⟩
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro i
  let D := frameSmoothDefect ζ a
  obtain ⟨hD,hs,hR,hS⟩ := frame_smooth_defect_facts hζ ha ha1
  have he : (∫ x in Metric.ball (0:Pos) 1, frameMomentPoly i x • D x)=
      ∫ x,frameMomentPoly i x • D x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by
      have hh : 1≤‖x‖ := by simpa [Metric.mem_ball,dist_zero_right,not_lt] using hx
      change frameMomentPoly i x • frameSmoothDefect ζ a x=0
      rw [hS x hh,smul_zero])
  change ‖∫ x,frameMomentPoly i x • D x‖≤M
  rw [←he]
  apply norm_integral_le_of_norm_le hI
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  have hx' : ‖x‖≤1 := le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hx)
  have hbase : ‖trK1 x‖≤‖x‖^(-2:ℝ) := by
    rw [trK1,norm_smul,Real.norm_of_nonneg (frame_smooth_weight x).1,
      trT,CoulombCutoff.norm_coulombKernel_eq,abs_one,one_mul]
    exact mul_le_of_le_one_left (by positivity) (frame_smooth_weight x).2
  have hcore := xt_coreForce_norm hζ ha x
  have hcore' : ‖coreForce ζ a x‖≤‖x‖^(-2:ℝ) := by
    rw [Real.rpow_neg (norm_nonneg x),Real.rpow_two]
    exact hcore
  calc _ = ‖frameMomentPoly i x‖*‖D x‖ := norm_smul _ _
    _ ≤ ‖D x‖ := mul_le_of_le_one_left (norm_nonneg _) (frame_moment_poly_unit i hx')
    _ ≤ ‖coreForce ζ a x‖+‖trK1 x‖ := norm_sub_le _ _
    _ ≤ _ := by nlinarith only [hcore',hbase]

end ChaosF.Proofs
