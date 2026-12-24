module
public import ChaosF.Section6.Proofs.FrozenMeanCover
public import ChaosF.Section6.Proofs.FrozenMeanPushDensity

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric
open CoulombCutoff (Pos)
open scoped NNReal

/-- Restrict change of variables to a common ball strictly containing the
pushed support. Values of the inverse outside this ball do not enter. -/
theorem frozen_local_push_density (φ : Pos → Pos) (c : Pos)
    (hφ : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/8:ℝ≥0))
    (hc : dist (φ 0) c ≤ 1/8)
    (hd : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x)
    (hdet : ∀ x ∈ ball (0:Pos) 3, (fderiv ℝ φ x).det ≠ 0)
    (b : Pos → ℝ) (hb : ∀ x, 1<‖x‖ → b x=0) (D : Pos → Pos) :
    (∫ x, b x • D (φ x)) =
      ∫ y in ball c 2, frozenPushDensity φ (ball (0:Pos) 3) b y • D y := by
  let S := ball (0:Pos) 3
  let T := ball c 2
  let e : Pos ≃L[ℝ] Pos := ContinuousLinearEquiv.refl ℝ Pos
  have hn : (1/8:ℝ≥0) < ‖(e.symm : Pos →L[ℝ] Pos)‖₊⁻¹ := by
    norm_num [e,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnNorm_id]
  let g := hφ.toOpenPartialHomeomorph φ S (f' := e) (Or.inr hn) isOpen_ball
  have hinj : InjOn φ S := g.injOn
  have him : MeasurableSet (φ '' S) := g.open_target.measurableSet
  have hT : T ⊆ φ '' S := frozen_map_covers_inner_ball φ c hφ hc
  have hsmall := frozen_map_small_support φ c hφ hc
  have hφT {x : Pos} (hx : x ∈ closedBall (0:Pos) 1) : φ x ∈ T :=
    ball_subset_ball (by norm_num) (hsmall (mem_image_of_mem _ hx))
  calc
    (∫ x, b x • D (φ x)) = ∫ x in S, b x • D (φ x) := by
      symm
      rw [←integral_indicator measurableSet_ball]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        change 0 = b x • D (φ x)
        rw [hb x,zero_smul]
        have hh : ¬ ‖x‖<3 := by simpa [S,mem_ball,dist_zero_right] using hx
        linarith
    _ = ∫ y in φ '' S, frozenPushDensity φ S b y • D y :=
      frozen_push_density_integral φ S measurableSet_ball hd hinj hdet b D
    _ = ∫ y in T, frozenPushDensity φ S b y • D y := by
      conv_rhs => rw [← Set.inter_eq_right.mpr hT,←setIntegral_indicator measurableSet_ball]
      apply setIntegral_congr_fun him
      intro y hy
      by_cases hh : y ∈ T
      · rw [indicator_of_mem hh]
      · rw [indicator_of_notMem hh]
        change frozenPushDensity φ S b y • D y = 0
        suffices frozenPushDensity φ S b y = 0 by rw [this,zero_smul]
        obtain ⟨x,hx,rfl⟩ := hy
        unfold frozenPushDensity
        dsimp only
        rw [hinj.leftInvOn_invFunOn hx,hb x,zero_div]
        by_contra! h
        exact hh (hφT (by simpa [mem_closedBall,dist_zero_right] using h))

/-- A fine ball intersecting the support stays strictly within the
domain carrying the inverse-density estimates. -/
theorem frozen_fine_ball_in_domain (c a : Pos) (r : ℝ) (hr : r≤1/4)
    (h : (ball c (3/2) ∩ closedBall a r).Nonempty) :
    closedBall a r ⊆ ball c 2 := by
  obtain ⟨z,hz,hza⟩ := h
  intro y hy
  have h0 := dist_triangle y a z
  have h1 := dist_triangle y z c
  have hz' := mem_ball.mp hz
  have hy' := mem_closedBall.mp hy
  have hza' := mem_closedBall.mp hza
  rw [dist_comm z a] at hza'
  exact mem_ball.mpr (by linarith)

end ChaosF.S6
