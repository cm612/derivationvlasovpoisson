module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import ChaosF.Section6.Proofs.FrozenMeanCover
public import ChaosF.Section6.Proofs.FrozenMeanCompactJets

@[expose] public section
namespace ChaosF.S6
open Set Metric
open CoulombCutoff (Pos)
open scoped NNReal

/-- Convert the pointwise derivative bound into the two-point estimate
required by the common-image theorem. -/
theorem frozen_map_approx_id (f : Pos → Pos) (U : Set Pos) (hU : Convex ℝ U)
    (hd : ∀ x∈U, DifferentiableAt ℝ f x)
    (hn : ∀ x∈U, ‖fderiv ℝ f x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) :
    ApproximatesLinearOn f (ContinuousLinearMap.id ℝ Pos) U (1/8:ℝ≥0) := by
  let g : Pos → Pos := fun x => f x-x
  have hgd (x : Pos) (hx : x∈U) :
      HasFDerivAt g (fderiv ℝ f x-ContinuousLinearMap.id ℝ Pos) x :=
    (hd x hx).hasFDerivAt.sub (ContinuousLinearMap.id ℝ Pos).hasFDerivAt
  intro x hx y hy
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hgd x hx).differentiableAt)
    (fun x hx => by rw [(hgd x hx).fderiv]; exact hn x hx) hU hy hx
  have he : g x-g y = f x-f y-(x-y) := by unfold g; abel
  rw [he] at hh
  change ‖f x-f y-(x-y)‖ ≤ ((1/8:ℝ≥0):ℝ)*‖x-y‖
  simpa using hh

theorem frozen_map_anti_id (f : Pos → Pos) (U : Set Pos)
    (h : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ Pos) U (1/8:ℝ≥0))
    (x : Pos) (hx : x∈U) (y : Pos) (hy : y∈U) :
    dist x y≤2*dist (f x) (f y) := by
  have hh := h x hx y hy
  change ‖f x-f y-(x-y)‖ ≤ ((1/8:ℝ≥0):ℝ)*‖x-y‖ at hh
  have hh' : ‖f x-f y-(x-y)‖ ≤ (1/8:ℝ)*‖x-y‖ := by simpa using hh
  have hnorm := norm_sub_le (f x-f y) (f x-f y-(x-y))
  rw [sub_sub_cancel] at hnorm
  simp only [dist_eq_norm]
  linarith [norm_nonneg (x-y)]

/-- Uniform strict lower bound for the absolute Jacobian on the
half-ball around the identity. -/
theorem frozen_det_lower_bound :
    ∃ d : ℝ, 0<d ∧ ∀ A : Pos →L[ℝ] Pos,
      ‖A-ContinuousLinearMap.id ℝ Pos‖≤1/2 → d ≤ |A.det| := by
  obtain ⟨B,hB,hjet⟩ := frozen_recip_jacobian_jet_bound 0
  refine ⟨(B+1)⁻¹,inv_pos.mpr (by linarith),?_⟩
  intro A hA
  have ha : 0 < |A.det| := abs_pos.mpr (frozen_det_ne_zero_on_half_ball A hA)
  have hh := hjet A hA 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at hh
  change ‖(|A.det|⁻¹ : ℝ)‖ ≤ B at hh
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] at hh
  exact (inv_le_comm₀ (by linarith : 0 < B+1) ha).mpr (hh.trans (by linarith))

end ChaosF.S6
