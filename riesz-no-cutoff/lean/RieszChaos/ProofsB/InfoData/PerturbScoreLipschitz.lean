module
public import RieszChaos.ProofsB.InfoData.PerturbLogHessian

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff RealInnerProductSpace

/-- A transported logarithmic score is Lipschitz if the initial
log-gradient is Lipschitz and the inverse characteristic has bounded
first and second derivatives. -/
theorem w1_transported_score_lipschitz {T : ℝ} {g : Phase→ℝ}
    {f : ℝ→Phase→ℝ} {ψ : ℝ→Phase→Phase}
    (hg : Differentiable ℝ g)
    (hpos0 : ∀ z,0<g z)
    (htrans : ∀ t∈fixedTimeInterval T,∀ z,f t z=g (ψ t z))
    {B A D : ℝ} (hB : 0≤B) (hA : 0≤A) (hD : 0≤D)
    (hgb : ∀ z,‖fderiv ℝ (fun x=>Real.log (g x)) z‖≤B)
    (hgLip : ∀ z w,‖fderiv ℝ (fun x=>Real.log (g x)) z-
      fderiv ℝ (fun x=>Real.log (g x)) w‖≤A*‖z-w‖)
    (hψ : ∀ t∈fixedTimeInterval T,ContDiff ℝ 2 (ψ t))
    (hψb : ∀ t∈fixedTimeInterval T,∀ z,
      ‖fderiv ℝ (ψ t) z‖≤D ∧ ‖iteratedFDeriv ℝ 2 (ψ t) z‖≤D) :
    ∀ t∈fixedTimeInterval T,∀ z w,
      ‖velocityScore f t z-velocityScore f t w‖≤(A*D^2+B*D)*phaseDist z w := by
  intro t ht z w
  let u := fun z=>Real.log (g z)
  let J := fderiv ℝ (ψ t)
  have hu : Differentiable ℝ u := hg.log (fun z=>(hpos0 z).ne')
  have hψd : Differentiable ℝ (ψ t) := (hψ t ht).differentiable (by norm_num)
  have hψLip : ‖ψ t z-ψ t w‖≤D*‖z-w‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>hψd x) (fun x _=>(hψb t ht x).1) (mem_univ _) (mem_univ _)
  have hJL : ‖J z-J w‖≤D*‖z-w‖ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>((hψ t ht).fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num) x)
    (fun x _=>by unfold J; rw [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]; exact (hψb t ht x).2)
    (mem_univ _) (mem_univ _)
  have huEq : (fun v=>Real.log (f t v)) = u ∘ ψ t := by
    funext v
    rw [htrans t ht v]; rfl
  have hD' (v : Phase) : HasFDerivAt (fun q=>Real.log (f t q))
      ((fderiv ℝ u (ψ t v)).comp (J v)) v := by
    rw [huEq]
    exact (hu (ψ t v)).hasFDerivAt.comp v (hψd v).hasFDerivAt
  let I := ContinuousLinearMap.inr ℝ Pos Pos
  have hdual (v : Phase) : innerSL ℝ (velocityScore f t v)=
      ((fderiv ℝ u (ψ t v)).comp (J v)).comp I :=
    w1_velocity_score_dual (by rw [htrans t ht v]; exact hpos0 _) (hD' v)
  have he : innerSL ℝ (velocityScore f t z-velocityScore f t w) =
      (((fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)).comp (J z))+
        (fderiv ℝ u (ψ t w)).comp (J z-J w)).comp I := by
    rw [map_sub,hdual z,hdual w]
    ext v
    simp [ContinuousLinearMap.comp_apply,map_sub]
  have hdiff : ‖fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)‖≤A*(D*‖z-w‖) :=
    (hgLip _ _).trans (mul_le_mul_of_nonneg_left hψLip hA)
  have hfirst : ‖(fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)).comp (J z)‖ ≤
      (A*D^2)*‖z-w‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hdiff (hψb t ht z).1 (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hsecond : ‖(fderiv ℝ u (ψ t w)).comp (J z-J w)‖≤(B*D)*‖z-w‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hgb _) hJL (norm_nonneg _) hB).trans_eq (by ring))
  have hnorm : ‖((fderiv ℝ u (ψ t z)-fderiv ℝ u (ψ t w)).comp (J z))+
        (fderiv ℝ u (ψ t w)).comp (J z-J w)‖≤(A*D^2+B*D)*‖z-w‖ :=
    (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))
  have hphase : ‖z-w‖≤phaseDist z w := by
    rw [Prod.norm_def]
    unfold phaseDist phaseNorm phaseNormSq
    apply max_le
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith [sq_nonneg ‖(z-w).2‖])
    · exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith [sq_nonneg ‖(z-w).1‖])
  rw [←innerSL_apply_norm (𝕜:=ℝ),he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans hnorm).trans
    (mul_le_mul_of_nonneg_left hphase (by positivity))

end RieszChaos.ProofsB
