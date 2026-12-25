module

public import ChaosF.Section6.Proofs.FrozenMeanLocalizedDensity

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open CoulombCutoff (Pos)
open scoped NNReal

/-- Push a scalar integrand that depends on the original offset as
well as on its image. Both slots are kept in the change of variables. -/
theorem signed_incr_push_amplitude (φ : Pos → Pos) (S : Set Pos) (hS : MeasurableSet S)
    (hφ : ∀ x ∈ S, DifferentiableAt ℝ φ x) (hinj : InjOn φ S)
    (hdet : ∀ x ∈ S, (fderiv ℝ φ x).det ≠ 0)
    (b : Pos → ℝ) (T : Pos → Pos → ℝ) :
    (∫ x in S, b x * T x (φ x)) =
      ∫ y in φ '' S, frozenPushDensity φ S b y * T (Function.invFunOn φ S y) y := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x hx => (hφ x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply setIntegral_congr_fun hS
  intro x hx
  unfold frozenPushDensity
  dsimp only
  rw [hinj.leftInvOn_invFunOn hx,smul_eq_mul]
  have h := abs_ne_zero.mpr (hdet x hx)
  field_simp

/-- The pushed support lies strictly inside the common normalized
inverse ball, even when the interpolated map's center has moved. -/
theorem signed_incr_local_push_amplitude (φ : Pos → Pos) (c : Pos)
    (ha : ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/8:ℝ≥0))
    (hc : dist (φ 0) c ≤ 1/8)
    (hd : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x)
    (hdet : ∀ x ∈ ball (0:Pos) 3, (fderiv ℝ φ x).det ≠ 0)
    (b : Pos → ℝ) (hb : ∀ x, 1<‖x‖ → b x=0)
    (T : Pos → Pos → ℝ) :
    (∫ x, b x * T x (φ x)) =
      ∫ y in ball c 2, frozenPushDensity φ (ball (0:Pos) 3) b y *
        T (Function.invFunOn φ (ball (0:Pos) 3) y) y := by
  let S := ball (0:Pos) 3
  let V := ball c 2
  let e : Pos ≃L[ℝ] Pos := ContinuousLinearEquiv.refl ℝ Pos
  have hn : (1/8:ℝ≥0) < ‖(e.symm : Pos →L[ℝ] Pos)‖₊⁻¹ := by
    norm_num [e,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnNorm_id]
  let g := ha.toOpenPartialHomeomorph φ S (f' := e) (Or.inr hn) isOpen_ball
  have hinj : InjOn φ S := g.injOn
  have him : MeasurableSet (φ '' S) := g.open_target.measurableSet
  have hV : V ⊆ φ '' S := frozen_map_covers_inner_ball φ c ha hc
  have hsmall := frozen_map_small_support φ c ha hc
  have hφV {x : Pos} (hx : x ∈ closedBall (0:Pos) 1) : φ x ∈ V :=
    ball_subset_ball (by norm_num) (hsmall (mem_image_of_mem _ hx))
  let U := fun y => frozenPushDensity φ S b y * T (Function.invFunOn φ S y) y
  have hzero (y : Pos) (hy : y∈φ '' S) (hnV : y∉V) : U y = 0 := by
    obtain ⟨x,hx,rfl⟩ := hy
    have hlarge : 1<‖x‖ := by
      by_contra! hn'
      exact hnV (hφV (by simpa [mem_closedBall,dist_zero_right] using hn'))
    unfold U frozenPushDensity
    dsimp only
    rw [hinj.leftInvOn_invFunOn hx,hb x hlarge,zero_div,zero_mul]
  calc
    _ = ∫ x in S, b x*T x (φ x) := by
      symm
      rw [←integral_indicator measurableSet_ball]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ S
      · exact indicator_of_mem hx _
      · have hl : 1<‖x‖ := by
          by_contra! hh
          apply hx
          exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
        rw [indicator_of_notMem hx]
        change 0 = b x*T x (φ x)
        rw [hb x hl,zero_mul]
    _ = ∫ y in φ '' S,U y := signed_incr_push_amplitude φ S measurableSet_ball hd hinj hdet b T
    _ = ∫ y in V,U y := by
      rw [←integral_indicator him,←integral_indicator measurableSet_ball]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      by_cases hy : y∈V
      · rw [indicator_of_mem (hV hy),indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        by_cases hx : y∈φ '' S
        · rw [indicator_of_mem hx,hzero y hx hy]
        · rw [indicator_of_notMem hx]

end ChaosF.S7
