module
public import ChaosF.Section5.Proofs.NoncentralTaylor
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
namespace ChaosF.Proofs
open Set

/-- The uncut trapezoid defect. -/
noncomputable def centralRawTrap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : V→ℝ) (x : V) : ℝ :=
    F x-F 0-(fderiv ℝ F 0 x+fderiv ℝ F x x)/2

/-- The derivative of the raw trapezoid defect has the Hessian
increment cancellation, before applying the third derivative bound. -/
theorem central_raw_trap_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V→ℝ) (hF : ContDiff ℝ 3 F) (x : V) :
    HasFDerivAt (centralRawTrap F)
      ((1/2:ℝ) • (fderiv ℝ F x-fderiv ℝ F 0-(ContinuousLinearMap.apply ℝ ℝ x).comp (fderiv ℝ (fderiv ℝ F) x))) x := by
  have hf := (hF.differentiable (by norm_num) x).hasFDerivAt
  have hfd := ((hF.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have he := hfd.clm_apply (hasFDerivAt_id x)
  have hs := (hf.sub (hasFDerivAt_const (F 0) x)).sub
    (((fderiv ℝ F 0).hasFDerivAt.add he).const_smul (1/2:ℝ))
  convert hs using 1
  · ext y
    simp [centralRawTrap]; ring
  · ext y
    simp [ContinuousLinearMap.comp_apply]; ring

/-- First-order remainder of the full derivative map, controlled
by third derivatives in the ball containing the segment. -/
theorem central_deriv_remainder {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V→ℝ) (hF : ContDiff ℝ 3 F) {D R : ℝ} (hD : 0≤D) (hR : 0≤R)
    (h3 : ∀ x,‖x‖≤R→‖iteratedFDeriv ℝ 3 F x‖≤D) (e : V) (he : ‖e‖≤R) :
    ‖fderiv ℝ F e-fderiv ℝ F 0-fderiv ℝ (fderiv ℝ F) e e‖≤D*‖e‖^2 := by
  letI : NormedAddCommGroup (V →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (V →L[ℝ] ℝ) := inferInstance
  letI : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let G : V → V →L[ℝ] ℝ := fderiv ℝ F
  have hG : ContDiff ℝ 2 G := hF.fderiv_right (by norm_num)
  let S := Metric.closedBall (0:V) ‖e‖
  have hS (x : V) (hx : x∈S) : ‖x‖≤‖e‖ := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hx
  have h2 (x : V) (hx : x∈S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x‖≤D := by
    rw [←norm_iteratedFDeriv_one (f:=fderiv ℝ (fderiv ℝ F)),norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact h3 x ((hS x hx).trans he)
  have h0 : (0:V)∈S := by simp [S]
  have heS : e∈S := by simp [S,Metric.mem_closedBall,dist_eq_norm]
  have hdiff (x : V) (hx : x∈S) : ‖fderiv ℝ G x-fderiv ℝ G e‖≤D*‖e-x‖ := by
    rw [norm_sub_rev e x]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u _=>(hG.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) u)
      h2 (convex_closedBall (0:V) ‖e‖) heS hx
  -- The sharper estimate uses the chord rather than the whole ball.
  have hseg : segment ℝ (0:V) e ⊆ S := (convex_closedBall _ _).segment_subset h0 heS
  have hbd (x : V) (hx : x∈segment ℝ (0:V) e) : ‖fderiv ℝ G x-fderiv ℝ G e‖≤D*‖e‖ := by
    apply (hdiff x (hseg hx)).trans
    apply mul_le_mul_of_nonneg_left _ hD
    obtain ⟨a,b,ha,hb,hab,rfl⟩ := hx
    rw [smul_zero,zero_add,show e-b • e=(1-b) • e by rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg (by linarith : 0≤1-b)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (φ:=fderiv ℝ G e)
    (fun u _=>hG.differentiable (by norm_num) u) hbd
    (convex_segment (0:V) e) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  simpa only [sub_zero,pow_two,mul_assoc] using h

end ChaosF.Proofs
