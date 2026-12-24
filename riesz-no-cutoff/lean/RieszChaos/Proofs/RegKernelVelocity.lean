module

public import RieszChaos.Proofs.RegKernelScore
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.Proofs.PulledBackContinuity
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Calculus of the velocity score (JOB 1(iii))

For a positive `f` of class `C²` in the phase variable, the velocity score
`ψ(w) = ∇_v log f(w)` is `C¹` with the explicit derivative
`Dψ(z) = Θ ((f z)⁻¹ • (D²f z)|_v + (-(f z)^{-2} • Df z) ⊗ (Df z)|_v)`,
where `Θ` is the inverse Riesz map of `Pos`.

* `rk_velocityScore_eq`: `ψ(w) = Θ ((f w)⁻¹ • (Df w)|_v)`.
* `rk_velocityScore_hasFDerivAt`: the explicit derivative.
* `rk_scoreDeriv_continuousOn`: joint continuity of the derivative on `S × univ`.
* `rk_velocityScore_fderiv_bound`: uniform bound from the Lipschitz property of `ψ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- The velocity inclusion `v ↦ (0, v)` of `Pos` into `Phase`. -/
noncomputable abbrev rkVel : Pos →L[ℝ] Phase := ContinuousLinearMap.inr ℝ Pos Pos

/-- Restriction of a phase covector to the velocity directions. -/
noncomputable def rkVelRestr : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip rkVel

theorem rkVelRestr_apply (g : Phase →L[ℝ] ℝ) : rkVelRestr g = g.comp rkVel := rfl

/-- The inverse Riesz map `Pos →L ℝ → Pos` as a continuous linear map. -/
noncomputable def rkTheta : (Pos →L[ℝ] ℝ) →L[ℝ] Pos :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g => (InnerProductSpace.toDual ℝ Pos).symm g
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }

theorem rkTheta_apply (g : Pos →L[ℝ] ℝ) : rkTheta g = (InnerProductSpace.toDual ℝ Pos).symm g := by
  simp [rkTheta]

/-- The velocity score of a positive `C¹` function in terms of its phase derivative. -/
theorem rk_velocityScore_eq {f : ℝ → Phase → ℝ} {t : ℝ} (hC1 : ContDiff ℝ 1 (f t))
    (hpos : ∀ w, 0 < f t w) (w : Phase) :
    velocityScore f t w = rkTheta ((f t w)⁻¹ • rkVelRestr (fderiv ℝ (f t) w)) := by
  have hdiff : DifferentiableAt ℝ (f t) w := (hC1.differentiable (by norm_num)) w
  have hline : HasFDerivAt (fun u : Pos => ((w.1, u) : Phase)) rkVel w.2 := by
    have h1 : HasFDerivAt (fun u : Pos => ((w.1, u) : Phase))
        ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) w.2 :=
      (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2)
    convert h1 using 1
    exact ContinuousLinearMap.ext fun v => by simp [rkVel]
  have hG : HasFDerivAt (fun u : Pos => f t (w.1, u))
      ((fderiv ℝ (f t) w).comp rkVel) w.2 := by
    have h := hdiff.hasFDerivAt.comp w.2 hline
    exact h
  have hlog := hG.log (show f t (w.1, w.2) ≠ 0 from (hpos w).ne')
  rw [velocityScore_of_pos f t w (hpos w)]
  unfold gradient
  have hfd : fderiv ℝ (fun u : Pos => Real.log (f t (w.1, u))) w.2 =
      (f t w)⁻¹ • ((fderiv ℝ (f t) w).comp rkVel) := hlog.fderiv
  rw [hfd, rkTheta_apply, rkVelRestr_apply, map_smul]


/-- The explicit phase derivative of the velocity score of a positive `C²` function. -/
noncomputable def rkScoreDeriv (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Phase →L[ℝ] Pos :=
  rkTheta.comp ((f t z)⁻¹ • rkVelRestr.comp (fderiv ℝ (fderiv ℝ (f t)) z) +
    ((-(f t z ^ 2)⁻¹) • fderiv ℝ (f t) z).smulRight (rkVelRestr (fderiv ℝ (f t) z)))

/-- The velocity score is differentiable with derivative `rkScoreDeriv`. -/
theorem rk_velocityScore_hasFDerivAt {f : ℝ → Phase → ℝ} {t : ℝ} (hC2 : ContDiff ℝ 2 (f t))
    (hpos : ∀ w, 0 < f t w) (z : Phase) :
    HasFDerivAt (fun w => velocityScore f t w) (rkScoreDeriv f t z) z := by
  have hC1 : ContDiff ℝ 1 (f t) := hC2.of_le (by norm_num)
  have hD : HasFDerivAt (f t) (fderiv ℝ (f t) z) z :=
    ((hC1.differentiable (by norm_num)) z).hasFDerivAt
  have hD2 : HasFDerivAt (fun y => fderiv ℝ (f t) y) (fderiv ℝ (fderiv ℝ (f t)) z) z := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (f t)) := hC2.fderiv_right (m := 1) (by norm_num)
    exact ((h1.differentiable (by norm_num)) z).hasFDerivAt
  have hinv : HasFDerivAt (fun y => (f t y)⁻¹) ((-(f t z ^ 2)⁻¹) • fderiv ℝ (f t) z) z :=
    (hasDerivAt_inv (hpos z).ne').comp_hasFDerivAt z hD
  have hA : HasFDerivAt (fun y => rkVelRestr (fderiv ℝ (f t) y))
      (rkVelRestr.comp (fderiv ℝ (fderiv ℝ (f t)) z)) z :=
    rkVelRestr.hasFDerivAt.comp z hD2
  have hprod := hinv.smul hA
  have hT := rkTheta.hasFDerivAt.comp z hprod
  have hfun : (fun w => velocityScore f t w) =
      fun w => rkTheta ((f t w)⁻¹ • rkVelRestr (fderiv ℝ (f t) w)) :=
    funext fun w => rk_velocityScore_eq hC1 hpos w
  rw [hfun]
  exact hT

/-- Joint continuity of the explicit phase derivative of the velocity score. -/
theorem rk_scoreDeriv_continuousOn {S : Set ℝ} {f : ℝ → Phase → ℝ}
    (hpos : ∀ p : ℝ × Phase, p ∈ S ×ˢ (univ : Set Phase) → 0 < f p.1 p.2)
    (hfc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (S ×ˢ (univ : Set Phase)))
    (hD : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2) (S ×ˢ (univ : Set Phase)))
    (hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (S ×ˢ (univ : Set Phase))) :
    ContinuousOn (fun p : ℝ × Phase => rkScoreDeriv f p.1 p.2) (S ×ˢ (univ : Set Phase)) := by
  have hinv : ContinuousOn (fun p : ℝ × Phase => (f p.1 p.2)⁻¹) (S ×ˢ (univ : Set Phase)) :=
    hfc.inv₀ (fun p hp => (hpos p hp).ne')
  have hsc : ContinuousOn (fun p : ℝ × Phase => -(f p.1 p.2 ^ 2)⁻¹)
      (S ×ˢ (univ : Set Phase)) :=
    ((hfc.pow 2).inv₀ (fun p hp => pow_ne_zero 2 (hpos p hp).ne')).neg
  have hR : ContinuousOn (fun p : ℝ × Phase => rkVelRestr (fderiv ℝ (f p.1) p.2))
      (S ×ˢ (univ : Set Phase)) :=
    rkVelRestr.continuous.comp_continuousOn hD
  have hsum : ContinuousOn (fun p : ℝ × Phase =>
      (f p.1 p.2)⁻¹ • rkVelRestr.comp (fderiv ℝ (fderiv ℝ (f p.1)) p.2) +
        ((-(f p.1 p.2 ^ 2)⁻¹) • fderiv ℝ (f p.1) p.2).smulRight (rkVelRestr (fderiv ℝ (f p.1) p.2)))
      (S ×ˢ (univ : Set Phase)) := by
    refine rk_clm_continuousOn_of_apply _ (fun a => ?_)
    have e1 : ContinuousOn (fun p : ℝ × Phase =>
        ((f p.1 p.2)⁻¹ • rkVelRestr.comp (fderiv ℝ (fderiv ℝ (f p.1)) p.2)) a)
        (S ×ˢ (univ : Set Phase)) := by
      have hr : ContinuousOn (fun p : ℝ × Phase => rkVelRestr (fderiv ℝ (fderiv ℝ (f p.1)) p.2 a))
          (S ×ˢ (univ : Set Phase)) :=
        rkVelRestr.continuous.comp_continuousOn (hD2.clm_apply continuousOn_const)
      exact (hinv.smul hr).congr (fun p _ => by simp)
    have e2 : ContinuousOn (fun p : ℝ × Phase =>
        (((-(f p.1 p.2 ^ 2)⁻¹) • fderiv ℝ (f p.1) p.2).smulRight
          (rkVelRestr (fderiv ℝ (f p.1) p.2))) a) (S ×ˢ (univ : Set Phase)) := by
      have hca : ContinuousOn (fun p : ℝ × Phase => (-(f p.1 p.2 ^ 2)⁻¹) *
          fderiv ℝ (f p.1) p.2 a) (S ×ˢ (univ : Set Phase)) :=
        hsc.mul (hD.clm_apply continuousOn_const)
      exact (hca.smul hR).congr (fun p _ => by
        rw [ContinuousLinearMap.smulRight_apply]
        rfl)
    exact (e1.add e2).congr (fun p _ => by simp)
  have hcompR : Continuous (fun M : Phase →L[ℝ] (Pos →L[ℝ] ℝ) => rkTheta.comp M) :=
    (ContinuousLinearMap.compL ℝ Phase (Pos →L[ℝ] ℝ) Pos rkTheta).continuous
  exact hcompR.comp_continuousOn hsum

/-- Uniform bound on the phase derivative of the velocity score from its Lipschitz property. -/
theorem rk_velocityScore_fderiv_bound {L : ℝ} {g : Phase → Pos}
    (hL : ∀ z z' : Phase, ‖g z - g z'‖ ≤ L * phaseDist z z') (hL0 : 0 ≤ L) (z : Phase) :
    ‖fderiv ℝ g z‖ ≤ 2 * L := by
  have hLip : LipschitzWith (2 * L).toNNReal g := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
    have hpd : phaseDist x y ≤ 2 * ‖x - y‖ := (rk_norm_le_phaseNorm (x - y)).2
    calc ‖g x - g y‖ ≤ L * phaseDist x y := hL x y
      _ ≤ L * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hpd hL0
      _ = 2 * L * ‖x - y‖ := by ring
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ g z‖ ≤ ((2 * L).toNNReal : ℝ) := h
    _ = 2 * L := Real.coe_toNNReal _ (by linarith)

end RieszChaos.Proofs

end
