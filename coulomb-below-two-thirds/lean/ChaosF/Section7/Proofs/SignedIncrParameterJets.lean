module
public import ChaosF.Section7.Proofs.SignedIncrTruncJets
public import ChaosF.Section6.Proofs.FrozenMeanAffineTimeJets

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ContDiff

/-- Restricting a jointly smooth map to parameter slices leaves the
spatial jets continuous in the parameter. -/
theorem signed_incr_spatial_slice_continuous {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : X×Y → Z) (n : ℕ) (hG : ContDiff ℝ n G) (x : X) :
    Continuous (fun p : Y => iteratedFDeriv ℝ n (fun y => G (y,p)) x) := by
  let A : X →L[ℝ] X×Y := ContinuousLinearMap.inl ℝ X Y
  have hE (p : Y) : iteratedFDeriv ℝ n (fun y => G (y,p)) x =
      (iteratedFDeriv ℝ n G (x,p)).compContinuousLinearMap (fun _ => A) := by
    have hc : ContDiff ℝ n (fun z : X×Y => G (z+(0,p))) :=
      hG.comp (contDiff_id.add contDiff_const)
    have he := A.iteratedFDeriv_comp_right hc x (i:=n) le_rfl
    change iteratedFDeriv ℝ n (fun y => G ((y,0)+(0,p))) x =
      (iteratedFDeriv ℝ n (fun z => G (z+(0,p))) (x,0)).compContinuousLinearMap (fun _ => A) at he
    simpa [iteratedFDeriv_comp_add_right] using he
  simp only [hE]
  have hc : Continuous (fun p : (Fin n → X →L[ℝ] X×Y) ×
      ContinuousMultilinearMap ℝ (fun _ : Fin n => X×Y) Z => p.2.compContinuousLinearMap p.1) :=
    continuous_iff_continuousAt.mpr fun _ =>
      ContinuousMultilinearMap.analyticAt_uncurry_compContinuousLinearMap.continuousAt
  exact hc.comp (continuous_const.prodMk
    (hG.continuous_iteratedFDeriv le_rfl |>.comp (continuous_const.prodMk continuous_id)))

/-- The segment parameter presents no extra measurability condition
for the spatial derivative of the truncated kernel. -/
theorem signed_incr_kernel_parameter_jet {Bs : ℕ → ℝ} {KR : Pos → Pos}
    (R : ℝ) (h : IsTrunc Bs R KR) (Y Q : Pos → Pos)
    (hY : ContDiff ℝ 2 Y) (hQ : ContDiff ℝ 2 Q) (x : Pos) (j : ℕ) (hj : j≤2) :
    Continuous (fun θ : ℝ => iteratedFDeriv ℝ j
      (fun y => fderiv ℝ KR (Y y+θ • Q y) (Q y)) x) := by
  let G := fun p : Pos×ℝ => fderiv ℝ KR (Y p.1+p.2 • Q p.1) (Q p.1)
  have hD : ContDiff ℝ 2 (fderiv ℝ KR) := h.smooth.fderiv_right (by norm_num)
  have hG : ContDiff ℝ 2 G := (hD.comp ((hY.comp contDiff_fst).add
    (contDiff_snd.smul (hQ.comp contDiff_fst)))).clm_apply (hQ.comp contDiff_fst)
  exact signed_incr_spatial_slice_continuous G j (hG.of_le (by exact_mod_cast hj)) x

end ChaosF.S7
