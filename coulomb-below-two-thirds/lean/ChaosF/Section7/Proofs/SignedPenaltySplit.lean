module

public import ChaosF.Section7.Proofs.SignedHuberConvex
public import ChaosF.Section7.Proofs.SignedProjectionLoss

@[expose] public section
namespace ChaosF.S7
open Set

/-- Deterministic cost of a source already used in the receiver tuple.
It is charged through its clipped size, not as another independent
source. -/
theorem signed_projected_repeat_cost (T : ℝ) (hT : 0 ≤ T) (x z : Phase) :
    ‖rproj T (x+z)‖^2 ≤ signedHuber T ‖x‖ + 2*T*min T ‖z‖ := by
  have hx0 : 0 ≤ signedHuber T ‖x‖ :=
    (sq_nonneg _).trans (signed_huber_bounds T _ hT (norm_nonneg _)).1
  rw [signed_rproj_norm T hT]
  by_cases hz : ‖z‖ ≤ T
  · rw [min_eq_right hz]
    refine (signed_huber_bounds T _ hT (norm_nonneg _)).1.trans ?_
    have h := signed_huber_lipschitz T hT (x+z) x
    rw [add_sub_cancel_left] at h
    linarith [(le_abs_self _).trans h]
  · rw [min_eq_left (le_of_not_ge hz)]
    have h := pow_le_pow_left₀ (le_min hT (norm_nonneg _))
      (min_le_left T ‖x+z‖) 2
    exact h.trans (by nlinarith [sq_nonneg T])

/-- Deterministically separate the far and mean errors from the
centered near sum, with no loss of the near quadratic structure. -/
theorem signed_projected_split_quadratic (T : ℝ) (hT : 0 ≤ T) (x z : Phase) :
    ‖rproj T (x+z)‖^2 ≤
      (signedHuber T ‖(2:ℝ)•x‖+signedHuber T ‖(2:ℝ)•z‖)/2 := by
  let Φ := fun v : Phase => signedHuber T ‖v‖
  have h := (signed_huber_convex T hT).2 (mem_univ ((2:ℝ)•x)) (mem_univ ((2:ℝ)•z))
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+(1/2:ℝ)=1 by norm_num)
  change Φ ((1/2:ℝ)•((2:ℝ)•x)+(1/2:ℝ)•((2:ℝ)•z)) ≤
    (1/2:ℝ)*Φ ((2:ℝ)•x)+(1/2:ℝ)*Φ ((2:ℝ)•z) at h
  norm_num [smul_smul] at h
  rw [signed_rproj_norm T hT]
  exact (signed_huber_bounds T _ hT (norm_nonneg _)).1.trans
    (h.trans_eq (by unfold Φ; ring))

end ChaosF.S7
