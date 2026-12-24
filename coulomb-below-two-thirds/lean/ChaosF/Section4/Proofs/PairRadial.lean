module
public import ChaosF.Section4.StepDefs
public import ChaosF.Section2.Proofs.ExtKernel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.Proofs
open Set Metric
open scoped RealInnerProductSpace ContDiff

/-- A derivative estimate for a homogeneous radial vector field;
used on segments which stay away from the origin. -/
theorem pair_radial_fderiv (x : Pos) (hx : x ≠ 0) (p : ℝ) :
    DifferentiableAt ℝ (fun y : Pos=>‖y‖^p • y) x ∧
    ‖fderiv ℝ (fun y : Pos=>‖y‖^p • y) x‖≤(1+|p|)*‖x‖^p := by
  have hr := norm_pos_iff.mpr hx
  have hpow : HasFDerivAt (fun x : Pos => ‖x‖^p) ((p*‖x‖^(p-2)) • innerSL ℝ x) x := by
    apply HasStrictFDerivAt.hasFDerivAt
    convert (hasStrictFDerivAt_norm_sq x).rpow_const (p := p/2) (by simp [hx]) using 0
    simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    ring_nf
  let L := (p*‖x‖^(p-2)) • innerSL ℝ x
  let A := ‖x‖^p • ContinuousLinearMap.id ℝ Pos
  have hh : HasFDerivAt (fun y : Pos => ‖y‖^p • y) (A + L.smulRight x) x :=
    hpow.smul (hasFDerivAt_id x)
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.fderiv]
  refine (norm_add_le _ _).trans ?_
  have hA : ‖A‖ ≤ ‖x‖^p := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) ContinuousLinearMap.norm_id_le
  have hL : ‖L.smulRight x‖ = |p| *‖x‖^p := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    unfold L
    rw [norm_smul,innerSL_apply_norm,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [Real.rpow_sub hr,Real.rpow_two]
    field_simp [hr.ne']
  rw [hL]
  exact (add_le_add hA le_rfl).trans_eq (by ring)

/-- A segment lying within half the reference radius has the usual
one-sided radial derivative bound for any negative exponent. -/
theorem pair_radial_secant (p : ℝ) (hp : p≤0) (x y : Pos) (hy : y≠0)
    (hxy : ‖x-y‖≤‖y‖/2) :
    ‖‖x‖^p • x-‖y‖^p • y‖≤(1+|p|)*(‖y‖/2)^p*‖x-y‖ := by
  have hyN := norm_pos_iff.mpr hy
  let B := closedBall y (‖y‖/2)
  have hyB : y∈B := by simp [B,Metric.mem_closedBall]; positivity
  have hxB : x∈B := by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hxy
  have hrad (z : Pos) (hz : z∈B) : ‖y‖/2≤‖z‖ := by
    have hz' : ‖z-y‖≤‖y‖/2 := by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hz
    linarith [norm_sub_norm_le y z, norm_sub_rev z y]
  have hdiff (z : Pos) (hz : z∈B) : DifferentiableAt ℝ (fun w : Pos=>‖w‖^p • w) z :=
    (pair_radial_fderiv z (norm_pos_iff.mp ((half_pos hyN).trans_le (hrad z hz))) p).1
  have hb (z : Pos) (hz : z∈B) : ‖fderiv ℝ (fun w : Pos=>‖w‖^p • w) z‖≤(1+|p|)*(‖y‖/2)^p :=
    (pair_radial_fderiv z (norm_pos_iff.mp ((half_pos hyN).trans_le (hrad z hz))) p).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos hyN) (hrad z hz) hp) (by positivity))
  exact (convex_closedBall y _).norm_image_sub_le_of_norm_fderiv_le (fun z hz=>hdiff z hz) hb hyB hxB

/-- The soft profile is uniformly Lipschitz on positive radii
under the cutoff bound now carried by Env.Good. -/
theorem pair_cutoff_secant {ζ : ℝ→ℝ} {C : ℝ} (hζ : Cutoff ζ) (hC : CutoffBound C ζ)
    (x y : ℝ) (hx : 0<x) (hy : 0<y) : ‖ζ x-ζ y‖≤C*|x-y| := by
  let B := Ioi (0:ℝ)
  have hb (r : ℝ) (hr : r∈B) : ‖deriv ζ r‖≤C := by
    have hd : ContDiffAt ℝ 1 ζ r := (hζ.smooth.contDiffAt (Ici_mem_nhds hr)).of_le (by simp)
    have h := hC 1 (by norm_num) r hr.le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hd hr.le,iteratedDeriv_one] at h
    exact h
  have hdiff (r : ℝ) (hr : r∈B) : DifferentiableAt ℝ ζ r :=
    (hζ.smooth.contDiffAt (Ici_mem_nhds hr)).differentiableAt (by simp)
  have h := (convex_Ioi (0:ℝ)).norm_image_sub_le_of_norm_deriv_le hdiff hb hy hx
  simpa only [Real.norm_eq_abs] using h

/-- The exact dimensionless core formula and its uniform square-root
size bound; the latter is deliberately weaker than 1-σ. -/
theorem pair_unit_formula (ζ : ℝ→ℝ) (x : Pos) :
    coreForce ζ 1 x=ζ ‖x‖ • (‖x‖^(-sigmaStar) • x)+(1-ζ ‖x‖) • (‖x‖^(-3:ℝ) • x) := by
  by_cases hx : x=0
  · subst x; simp [coreForce]
  have hr := norm_pos_iff.mpr hx
  rw [coreForce,if_neg hx,Real.one_rpow,one_mul,div_one,coreProfile,add_smul,smul_smul,smul_smul,smul_smul,smul_smul]
  congr 1 <;> congr 1
  · rw [mul_assoc,←Real.rpow_neg_one,←Real.rpow_add hr]; congr 2; ring
  · rw [mul_assoc,←Real.rpow_neg_one,←Real.rpow_add hr]; congr 2; ring

theorem pair_unit_sqrt_size {ζ : ℝ→ℝ} (hζ : Cutoff ζ) (x : Pos) :
    ‖coreForce ζ 1 x‖≤4*Real.sqrt ‖x‖ := by
  by_cases hx : x=0
  · subst x; simp [coreForce]
  have hr := norm_pos_iff.mpr hx
  by_cases hsmall : ‖x‖≤3/4
  · rw [pair_unit_formula,hζ.one_of_le _ hr.le hsmall,one_smul,sub_self,zero_smul,add_zero,norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),←Real.rpow_add_one hr.ne']
    have he : ‖x‖^(-sigmaStar+1)≤‖x‖^(1/2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (by norm_num [sigmaStar,eta])
    rw [Real.sqrt_eq_rpow]
    exact he.trans (by nlinarith [Real.rpow_nonneg hr.le (1/2:ℝ)])
  · have hnorm := xt_coreForce_norm hζ one_pos x
    have h2 : (‖x‖^2)⁻¹≤2 := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ (by positivity : 0<‖x‖^2)).2
      nlinarith [le_of_not_ge hsmall]
    have hsq : 1/2≤Real.sqrt ‖x‖ := (Real.le_sqrt (by norm_num) hr.le).2 (by linarith)
    exact hnorm.trans (h2.trans (by linarith))

end ChaosF.Proofs
