module

public import RieszChaos.ProofsB.Dense.ActivePicardInput
public import RieszChaos.ProofsB.Dense.ContinuousBlockSeries

/-! # Total continuous active blocks agree on the entire doubled cube -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped Topology

noncomputable def denseClippedCoeff (a x : ℝ) : ℝ := max (-(2*a)) (min (2*a) x)

noncomputable def denseClippedGridBlock (R : ℝ) (m : ℕ) (hm : 1≤m) (a : ℝ)
    (η : ParameterSpace (Fintype.card {x // x∈tbCentres R m})) : CbSmoothProfile :=
  ∑ i,denseClippedCoeff a (η i) • denseGridBumpProfile m hm (tbCen R m i)

theorem dense_clipped_coeff_continuous (a : ℝ) : Continuous (denseClippedCoeff a) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem dense_clipped_grid_block_continuous (R : ℝ) (m : ℕ) (hm : 1≤m) (a : ℝ) :
    Continuous (denseClippedGridBlock R m hm a) := by
  unfold denseClippedGridBlock
  exact continuous_finsetSum _ fun i _=>
    ((dense_clipped_coeff_continuous a).comp (PiLp.continuous_apply 2 (fun _=>ℝ) i)).smul continuous_const

theorem dense_clipped_grid_block_agree (R : ℝ) (m : ℕ) (hm : 1≤m) (a : ℝ)
    (η : ParameterSpace (Fintype.card {x // x∈tbCentres R m}))
    (hη : η∈doubledParameterBox a _) :
    denseClippedGridBlock R m hm a η = denseActiveBumpSum R m hm η := by
  unfold denseClippedGridBlock denseActiveBumpSum
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hη i)
  rw [denseClippedCoeff,min_eq_right h₂,max_eq_right h₁]

/-- The clipped family is uniformly bounded in each derivative seminorm
on the full parameter space, with no dimension loss. -/
theorem dense_clipped_grid_jet (R : ℝ) (m : ℕ) (hm : 1≤m) {a : ℝ} (ha : 0≤a)
    (η : ParameterSpace (Fintype.card {x // x∈tbCentres R m})) (j : ℕ) :
    ‖dense_profile_jets (denseClippedGridBlock R m hm a η) j‖ ≤
      2*a*denseGridBumpBound j*(m:ℝ)^(3+j) := by
  apply (BoundedContinuousFunction.norm_le (by positivity [dense_grid_bump_bound_nonneg j])).2
  intro z
  let V (i : Fin (Fintype.card {x // x∈tbCentres R m})) :=
    denseGridBumpProfile m hm (tbCen R m i)
  let c (i : Fin (Fintype.card {x // x∈tbCentres R m})) := denseClippedCoeff a (η i)
  have hC (i) : |c i|≤2*a := by
    unfold c denseClippedCoeff
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  change ‖dense_profile_jet_hom j (∑ i,c i • V i) z‖ ≤ _
  rw [map_sum]
  rw [BoundedContinuousFunction.sum_apply]
  calc
    ‖∑ i,dense_profile_jet_hom j (c i • V i) z‖ ≤
        ∑ i,‖dense_profile_jet_hom j (c i • V i) z‖ := norm_sum_le _ _
    _ ≤ ∑ i,2*a*‖iteratedFDeriv ℝ j (bumpAt m (tbCen R m i)) z‖ := by
      apply Finset.sum_le_sum
      intro i _
      change ‖iteratedFDeriv ℝ j (fun y : Phase=>c i • bumpAt m (tbCen R m i) y) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply'
        ((bumpAt_contDiff m (tbCen R m i)).of_le (by simp) |>.contDiffAt),norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)
    _ = (2*a)*(∑ i,‖iteratedFDeriv ℝ j (bumpAt m (tbCen R m i)) z‖) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      ((dense_grid_bump_jets j).choose_spec.2 (show 0<m by omega) j le_rfl z) (by positivity)).trans_eq
        (by unfold denseGridBumpBound; ring)

end RieszChaos.ProofsB
