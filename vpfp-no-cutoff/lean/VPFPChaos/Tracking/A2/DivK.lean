module

public import VPFPChaos.Tracking.A2.Newton
public import VPFPChaos.Tracking.A2.L2Norm
public import VPFPChaos.Tracking.A2.RieszIdent

/-!
# A2: divergence of the mollified Coulomb field

We compute the divergence of `K_a = K * φ_a` using the Newton identity:
`div K_a = 4π φ_a`. This is the distributional `Δ g_a = -4π φ_a` identity
needed for the `L²` bound of the second Riesz operator.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Integrability of `y ↦ (fderiv φ_a y v) • kC (x - y)`. -/
lemma trkA2_DKernel_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (x v : Pos) :
    Integrable (fun y : Pos =>
      (fderiv ℝ (trkA2_phiA φ a) y v) • kC (x - y)) (volume : Measure Pos) := by
  obtain ⟨R₁, hR₁⟩ := trkA2_phiA_fderiv_bound hφ ha
  set R : ℝ := max R₁ 0 with hRdef
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : ∀ y : Pos, ‖fderiv ℝ (trkA2_phiA φ a) y‖ ≤ R :=
    fun y => (hR₁ y).trans (le_max_left _ _)
  have hzero : ∀ y : Pos, y ∉ ball x (a + ‖x‖) →
      (fderiv ℝ (trkA2_phiA φ a) y v) • kC (x - y) = 0 := by
    intro y hy
    by_contra hne
    have hne' : fderiv ℝ (trkA2_phiA φ a) y v ≠ 0 := by
      intro h0
      exact hne (by simp [h0])
    have hfdne : fderiv ℝ (trkA2_phiA φ a) y ≠ 0 := by
      intro h0
      exact hne' (by simp [h0])
    have hmem1 : y ∈ tsupport (trkA2_phiA φ a) := support_fderiv_subset ℝ hfdne
    have hmem2 : y ∈ closedBall (0 : Pos) (a / 2) :=
      closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall hmem1
    have hyl : ‖y‖ ≤ a / 2 := by simpa [mem_closedBall, dist_zero_right] using hmem2
    have hdist : ‖y - x‖ < a + ‖x‖ := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ a / 2 + ‖x‖ := by linarith
        _ < a + ‖x‖ := by linarith
    rw [mem_ball, dist_eq_norm] at hy
    exact hy hdist
  refine (MeasureTheory.integrableOn_iff_integrable_of_support_subset
    (s := ball x (a + ‖x‖)) (fun y hy => ?_)).mp ?_
  · by_contra hmem
    exact hy (hzero y hmem)
  have hk0 := trkA2_integrableOn_kC_ball_center (a + ‖x‖) (by positivity) x
  have hk : IntegrableOn (fun y : Pos => ‖kC (x - y)‖) (ball x (a + ‖x‖)) := by
    refine hk0.congr_fun (fun y _ => ?_) measurableSet_ball
    change ‖kC (y - x)‖ = ‖kC (x - y)‖
    rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
  have hkbig : IntegrableOn (fun y : Pos => (R * ‖v‖) * ‖kC (x - y)‖)
      (ball x (a + ‖x‖)) := hk.const_mul (R * ‖v‖)
  have hcont_fd : Continuous (fun y : Pos => fderiv ℝ (trkA2_phiA φ a) y) :=
    (trkA2_phiA_contDiff hφ a).continuous_fderiv (by simp)
  have hcont_fdv : Continuous (fun y : Pos => fderiv ℝ (trkA2_phiA φ a) y v) :=
    hcont_fd.clm_apply continuous_const
  have hmeas_kC : Measurable (fun y : Pos => kC (x - y)) := by
    have h := measurable_coulombKernel 1
    have hk : Measurable (fun z : Pos => kC z) := by
      convert h using 1
      funext z
      exact (trkA2_coulombKernel_one z).symm
    exact hk.comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      (fderiv ℝ (trkA2_phiA φ a) y v) • kC (x - y)) (volume.restrict (ball x (a + ‖x‖))) :=
    (hcont_fdv.measurable.smul hmeas_kC).aestronglyMeasurable
  refine hkbig.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  have hv : ‖fderiv ℝ (trkA2_phiA φ a) y v‖ ≤ R * ‖v‖ := by
    calc ‖fderiv ℝ (trkA2_phiA φ a) y v‖
        ≤ ‖fderiv ℝ (trkA2_phiA φ a) y‖ * ‖v‖ := (fderiv ℝ (trkA2_phiA φ a) y).le_opNorm v
      _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right (hR y) (norm_nonneg v)
  rw [norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

/-- Coordinate of the derivative of `K_a`. -/
lemma trkA2_coord_fderiv_K {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (x : Pos) (i : Fin 3) :
    fderiv ℝ (fun w : Pos => (trkA2_K φ a w) i) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      = (fderiv ℝ (trkA2_K φ a) x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i := by
  have hKd : DifferentiableAt ℝ (trkA2_K φ a) x := trkA2_K_differentiableAt hφ ha x
  have hproj : HasFDerivAt (fun w : Pos => (trkA2_K φ a w) i)
      ((trkA2_coord i).comp (fderiv ℝ (trkA2_K φ a) x)) x :=
    (trkA2_coord i).hasFDerivAt.comp x hKd.hasFDerivAt
  rw [hproj.fderiv]
  simp [trkA2_coord_apply]

/-- The divergence of the mollified Coulomb field is `4π φ_a`. -/
theorem trkA2_div_K {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) (x : Pos) :
    trkA2_div (trkA2_K φ a) x = 4 * Real.pi * trkA2_phiA φ a x := by
  -- Step 1: rewrite the divergence as a sum of coordinate integrals.
  have hdiv : trkA2_div (trkA2_K φ a) x =
      ∑ i : Fin 3, ∫ y : Pos,
        (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
          (kC (x - y)) i := by
    unfold trkA2_div
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trkA2_coord_fderiv_K hφ ha x i, ← trkA2_DKernel_eq_fderiv hφ ha x
      (EuclideanSpace.basisFun (Fin 3) ℝ i)]
    have hint : Integrable (fun y : Pos =>
        (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) •
          kC (x - y)) (volume : Measure Pos) :=
      trkA2_DKernel_integrable hφ ha x (EuclideanSpace.basisFun (Fin 3) ℝ i)
    have hcoord := (trkA2_coord i).integral_comp_comm hint
    calc (trkA2_DKernel φ a x (EuclideanSpace.basisFun (Fin 3) ℝ i)) i
        = trkA2_coord i (∫ y, (fderiv ℝ (trkA2_phiA φ a) y
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) • kC (x - y)) := rfl
      _ = ∫ y, trkA2_coord i ((fderiv ℝ (trkA2_phiA φ a) y
              (EuclideanSpace.basisFun (Fin 3) ℝ i)) • kC (x - y)) := hcoord.symm
      _ = ∫ y, (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
            (kC (x - y)) i := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp [trkA2_coord_apply]
  -- Step 2: combine the finite sum into one integral.
  have hterm : ∀ i : Fin 3, Integrable (fun y : Pos =>
      (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
        (kC (x - y)) i) (volume : Measure Pos) :=
    fun i => (trkA2_coord i).integrable_comp
      (trkA2_DKernel_integrable hφ ha x (EuclideanSpace.basisFun (Fin 3) ℝ i)) |>.congr
        (Filter.Eventually.of_forall fun y => by simp [trkA2_coord_apply])
  have hsum : (∑ i : Fin 3, ∫ y : Pos,
      (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
        (kC (x - y)) i)
      = ∫ y : Pos, ∑ i : Fin 3,
        (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
          (kC (x - y)) i := by
    rw [← integral_finsetSum _ (fun i _ => hterm i)]
  rw [hdiv, hsum]
  -- Step 3: translate by `x` and turn into the Newton identity for `φ_a(x - ·)`.
  set ψ : Pos → ℝ := fun t => trkA2_phiA φ a (x - t) with hψdef
  have hψ_cd : ContDiff ℝ 1 ψ := by
    have h1 : ContDiff ℝ 1 (trkA2_phiA φ a) :=
      (trkA2_phiA_contDiff hφ a).of_le (by simp)
    have h2 : ContDiff ℝ 1 (fun t : Pos => x - t) :=
      contDiff_const.sub contDiff_id
    exact h1.comp h2
  have hψ_cs : HasCompactSupport ψ := by
    have := (trkA2_phiA_hasCompactSupport hφ ha).comp_homeomorph (Homeomorph.subLeft x)
    simpa [hψdef, Function.comp_def, Homeomorph.subLeft_apply] using this
  have hψ_deriv : ∀ t : Pos, ∀ i : Fin 3,
      fderiv ℝ ψ t (EuclideanSpace.basisFun (Fin 3) ℝ i)
        = - fderiv ℝ (trkA2_phiA φ a) (x - t) (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    intro t i
    have hφd : DifferentiableAt ℝ (trkA2_phiA φ a) (x - t) :=
      ((trkA2_phiA_contDiff hφ a).differentiable (by simp)) (x - t)
    have hsub : HasFDerivAt (fun s : Pos => x - s) (-(ContinuousLinearMap.id ℝ Pos)) t := by
      simpa using ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub x)
    have hcomp := hφd.hasFDerivAt.comp t hsub
    have hf : fderiv ℝ ψ t =
        (fderiv ℝ (trkA2_phiA φ a) (x - t)).comp (-(ContinuousLinearMap.id ℝ Pos)) :=
      hcomp.fderiv
    rw [hf]
    simp
  have htrans : ∫ y : Pos, ∑ i : Fin 3,
        (fderiv ℝ (trkA2_phiA φ a) y (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
          (kC (x - y)) i
      = ∫ t : Pos, ∑ i : Fin 3,
        (fderiv ℝ (trkA2_phiA φ a) (x - t) (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
          (kC t) i := by
    have h := integral_sub_left_eq_self (μ := (volume : Measure Pos))
      (fun t : Pos => ∑ i : Fin 3,
        (fderiv ℝ (trkA2_phiA φ a) t (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
          (kC (x - t)) i) x
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [sub_sub_cancel]
  rw [htrans]
  have hneg : (∫ t : Pos, ∑ i : Fin 3,
        (fderiv ℝ (trkA2_phiA φ a) (x - t) (EuclideanSpace.basisFun (Fin 3) ℝ i)) *
          (kC t) i)
      = - ∫ t : Pos, ∑ i : Fin 3, (kC t) i *
          fderiv ℝ ψ t (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hψ_deriv t i]
    ring
  rw [hneg]
  rw [trkA2_newtonIdentity hψ_cd hψ_cs]
  simp [hψdef]

end VPFPChaos.Tracking.A2
