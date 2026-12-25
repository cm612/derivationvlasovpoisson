module

public import RepulsiveChaos.Stress.Rest.Growing.Defs

/-! # Velocity derivatives as iterated derivatives (R2 helper). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open Set Filter Topology

/-- The derivative of the gradient is the isometric image of the second derivative. -/
theorem fderiv_gradient_eq (F : Pos → ℝ) (x : Pos) :
    fderiv ℝ (fun v => gradient F v) x =
      ((InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ F) x) := by
  have h := ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv).comp_fderiv
    (f := fderiv ℝ F) (x := x)
  exact h

/-- Norm of the velocity Hessian is the norm of the second derivative of the velocity slice. -/
theorem norm_velHess_eq (g : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) :
    ‖velHess g t z‖ = ‖iteratedFDeriv ℝ 2 (fun v : Pos => g (t, (z.1, v))) z.2‖ := by
  have hv : (fun v => velGrad g t (z.1, v)) = fun v => gradient (fun w : Pos => g (t, (z.1, w))) v := rfl
  unfold velHess
  rw [hv, fderiv_gradient_eq, LinearIsometry.norm_toContinuousLinearMap_comp]
  have e := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun v : Pos => g (t, (z.1, v))) (n := 1) (x := z.2)
  rw [← e, norm_iteratedFDeriv_one]

/-- The derivative in `v` of the velocity Hessian is bounded by the third derivative of the slice. -/
theorem norm_fderiv_velHess_le (g : ℝ × Phase → ℝ) (t : ℝ) (z : Phase)
    (hG : ContDiff ℝ 3 (fun v : Pos => g (t, (z.1, v)))) :
    ‖fderiv ℝ (fun v => velHess g t (z.1, v)) z.2‖ ≤
      ‖iteratedFDeriv ℝ 3 (fun v : Pos => g (t, (z.1, v))) z.2‖ := by
  have hd1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v))))) :=
    (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hvel : (fun v => velHess g t (z.1, v)) = fun v =>
      (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) Pos
        ((InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry.toContinuousLinearMap))
        (fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) v) := by
    funext v
    show fderiv ℝ (fun w => velGrad g t (z.1, w)) v = _
    rw [show (fun w => velGrad g t (z.1, w)) = fun w => gradient (fun u : Pos => g (t, (z.1, u))) w from rfl,
      fderiv_gradient_eq]
    rfl
  have hY : HasFDerivAt (fun v => fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) v)
      (fderiv ℝ (fun v => fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) v) z.2) z.2 :=
    ((hd1.differentiable (by norm_num)) z.2).hasFDerivAt
  have hfd : fderiv ℝ (fun v => velHess g t (z.1, v)) z.2 =
      (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) Pos
        ((InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry.toContinuousLinearMap)).comp
        (fderiv ℝ (fun v => fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) v) z.2) := by
    rw [hvel]
    exact ((ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) Pos
        ((InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry.toContinuousLinearMap)).hasFDerivAt.comp
        z.2 hY).fderiv
  have e1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ)
    (f := fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) (n := 1) (x := z.2)
  have e1' : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v))))) z.2‖ =
      ‖iteratedFDeriv ℝ 2 (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) z.2‖ := e1
  have e2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun v : Pos => g (t, (z.1, v))) (n := 2) (x := z.2)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro h
  rw [hfd]
  show ‖((InnerProductSpace.toDual ℝ Pos).symm.toLinearIsometry.toContinuousLinearMap).comp
      (fderiv ℝ (fun v => fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) v) z.2 h)‖ ≤ _
  rw [LinearIsometry.norm_toContinuousLinearMap_comp]
  have hY : fderiv ℝ (fun v => fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v)))) v) z.2 h =
      iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v))))) z.2 (fun _ => h) := by
    rw [iteratedFDeriv_one_apply]
  rw [hY]
  have hb := (iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v))))) z.2).le_opNorm
    (fun _ : Fin 1 => h)
  have hnorm : ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ (fun v : Pos => g (t, (z.1, v))))) z.2‖ =
      ‖iteratedFDeriv ℝ 3 (fun v : Pos => g (t, (z.1, v))) z.2‖ := by
    rw [e1', e2]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at hb
  rw [← hnorm]
  linarith [hb]

theorem inl_norm_le : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun h => by simp [Prod.norm_def])

theorem inr_norm_le : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun k => by simp [Prod.norm_def])

/-- Mixed derivative bound: the `x`-derivative of the `v`-gradient of a `C²` function on `Phase`
is bounded by its second derivative. -/
theorem mixed_grad_le (H : Phase → ℝ) (hH : ContDiff ℝ 2 H) (z1 z2 : Pos) :
    ‖fderiv ℝ (fun x : Pos => gradient (fun v : Pos => H (x, v)) z2) z1‖ ≤
      ‖iteratedFDeriv ℝ 2 H (z1, z2)‖ := by
  have hdH : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  let f : (Pos →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Pos := (InnerProductSpace.toDual ℝ Pos).symm
  let Ψ : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ Pos Phase ℝ))
      (ContinuousLinearMap.inr ℝ Pos Pos)
  let Θ : (Phase →L[ℝ] ℝ) →L[ℝ] Pos := f.toLinearIsometry.toContinuousLinearMap.comp Ψ
  have hΘ : ∀ X : Phase →L[ℝ] ℝ, Θ X = f (X.comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    fun X => rfl
  have hPfun : (fun x : Pos => gradient (fun v : Pos => H (x, v)) z2) =
      fun x => Θ (fderiv ℝ H (x, z2)) := by
    funext x
    have hψ : HasFDerivAt (fun v : Pos => ((x, v) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) z2 := by
      have : (fun v : Pos => ((x, v) : Phase)) =
          fun v => ContinuousLinearMap.inr ℝ Pos Pos v + (x, 0) := by
        funext v; simp
      rw [this]
      exact (ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt.add_const (x, 0)
    have hHd : DifferentiableAt ℝ H (x, z2) := (hH.differentiable (by norm_num)) _
    have hP : fderiv ℝ (fun v : Pos => H (x, v)) z2 =
        (fderiv ℝ H (x, z2)).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
      (hHd.hasFDerivAt.comp z2 hψ).fderiv
    show f (fderiv ℝ (fun v : Pos => H (x, v)) z2) = _
    rw [hP, hΘ]
  have hφ : HasFDerivAt (fun x : Pos => ((x, z2) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) z1 := by
    have : (fun x : Pos => ((x, z2) : Phase)) =
        fun x => ContinuousLinearMap.inl ℝ Pos Pos x + (0, z2) := by
      funext x; simp
    rw [this]
    exact (ContinuousLinearMap.inl ℝ Pos Pos).hasFDerivAt.add_const (0, z2)
  have hQ : HasFDerivAt (fun x : Pos => fderiv ℝ H (x, z2))
      ((fderiv ℝ (fderiv ℝ H) (z1, z2)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) z1 :=
    ((hdH.differentiable (by norm_num) (z1, z2)).hasFDerivAt).comp z1 hφ
  have hΘQ : HasFDerivAt (fun x : Pos => Θ (fderiv ℝ H (x, z2)))
      (Θ.comp ((fderiv ℝ (fderiv ℝ H) (z1, z2)).comp (ContinuousLinearMap.inl ℝ Pos Pos))) z1 :=
    Θ.hasFDerivAt.comp z1 hQ
  have hD2 : ‖fderiv ℝ (fderiv ℝ H) (z1, z2)‖ = ‖iteratedFDeriv ℝ 2 H (z1, z2)‖ := by
    have e := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := H) (n := 1) (x := (z1, z2))
    rw [norm_iteratedFDeriv_one] at e
    exact e
  have hΘle : ∀ X : Phase →L[ℝ] ℝ, ‖Θ X‖ ≤ ‖X‖ := by
    intro X
    rw [hΘ, f.norm_map]
    calc ‖X.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖ ≤
          ‖X‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left inr_norm_le (norm_nonneg _)
      _ = ‖X‖ := mul_one _
  rw [hPfun, hΘQ.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro h
  show ‖Θ ((fderiv ℝ (fderiv ℝ H) (z1, z2)) (ContinuousLinearMap.inl ℝ Pos Pos h))‖ ≤ _
  refine (hΘle _).trans ?_
  calc ‖(fderiv ℝ (fderiv ℝ H) (z1, z2)) (ContinuousLinearMap.inl ℝ Pos Pos h)‖
      ≤ ‖fderiv ℝ (fderiv ℝ H) (z1, z2)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos h‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ H) (z1, z2)‖ * (‖ContinuousLinearMap.inl ℝ Pos Pos‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ ‖fderiv ℝ (fderiv ℝ H) (z1, z2)‖ * (1 * ‖h‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right inl_norm_le (norm_nonneg h))
          (by positivity)
    _ = ‖iteratedFDeriv ℝ 2 H (z1, z2)‖ * ‖h‖ := by rw [one_mul, hD2]

end RepulsiveChaos
