module

public import RieszChaos.ProofsB.Dense.GridBumpJets
public import RieszChaos.ProofsB.Dense.ProfilePicardInput

/-! # The actual active lattice block is admissible for the profile construction -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

noncomputable def denseGridBumpBound (n : ℕ) : ℝ := (dense_grid_bump_jets n).choose

theorem dense_grid_bump_bound_nonneg (n : ℕ) : 0≤denseGridBumpBound n :=
  (dense_grid_bump_jets n).choose_spec.1

noncomputable def denseGridBumpProfile (m : ℕ) (hm : 1≤m) (x : Phase) : CbSmoothProfile :=
  ⟨bumpAt m x, bumpAt_contDiff m x, fun n=>by
    obtain ⟨C,hC,hb⟩ := baseBump_iteratedFDeriv_bound n
    exact ⟨(m:ℝ)^(3+n)*C,by positivity,fun z=>norm_iteratedFDeriv_bumpAt_le m hm x n z (hb n le_rfl)⟩⟩

noncomputable def denseActiveBumpSum (R : ℝ) (m : ℕ) (hm : 1≤m)
    (η : ParameterSpace (Fintype.card {x // x∈tbCentres R m})) : CbSmoothProfile :=
  ∑ i,η i • denseGridBumpProfile m hm (tbCen R m i)

noncomputable def denseActivePicardBounds (A : ℝ) (n : ℕ) : ℝ :=
  max (densePicardBounds A n) (denseGridBumpBound n)

/-- The active grid bumps satisfy the exact finite-dimensional Picard
input, with a single coefficient family independent of grid and
frozen admissible background. -/
theorem dense_active_picard_input {A R a : ℝ} {u : CbSmoothProfile} {m : ℕ}
    (hA : 0≤A) (hu : u∈profileOA (A+1)) (hm : 2≤m) (ha : 0<a)
    (hs : a≤(m:ℝ)^(-(31:ℝ))) :
    W1PerturbInput 6 m (Fintype.card {x // x∈tbCentres R m}) a
      (denseActivePicardBounds A) (densePicardBackground u) (fun i=>bumpAt m (tbCen R m i)) := by
  have H := dense_picard_input hA hu
  refine ⟨by omega,hm,ha,by norm_num at hs ⊢; exact hs,
    fun n=>(H.const_nonneg n).trans (le_max_left _ _),H.background_reg,
    fun i=> (bumpAt_contDiff m (tbCen R m i)).of_le (by simp),?_,?_⟩
  · exact fun n hn z=>(H.background_bound n hn z).trans (le_max_left _ _)
  · intro n _ z
    exact ((dense_grid_bump_jets n).choose_spec.2 (show 0<m by omega) n le_rfl z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The initial density of the true active block is exactly the
normalized exponential of the background plus the lattice perturbation. -/
theorem dense_active_picard_initial (u : CbSmoothProfile) (R : ℝ) (m : ℕ) (hm : 1≤m)
    (η : ParameterSpace (Fintype.card {x // x∈tbCentres R m})) :
    w1PerturbDatum 1 (densePicardBackground u) (fun i=>bumpAt m (tbCen R m i)) η =
      normalizedExpDensity (u+denseActiveBumpSum R m hm η) := by
  have he : w1PerturbWeight 1 (densePicardBackground u) (fun i=>bumpAt m (tbCen R m i)) η =
      fun z=>Real.exp (-japaneseBracket z+((u+denseActiveBumpSum R m hm η):Phase→ℝ) z) := by
    funext z
    unfold w1PerturbWeight densePicardBackground
    simp only [one_mul,Submodule.coe_add,Pi.add_apply]
    have hsum : ((denseActiveBumpSum R m hm η : CbSmoothProfile):Phase→ℝ) z =
        ∑ i,η i*bumpAt m (tbCen R m i) z := by
      unfold denseActiveBumpSum
      rw [Submodule.coe_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rfl
    rw [hsum]
    change Real.exp (-japaneseBracket z+Real.sin (denseSineProjection z)+
      ((u:Phase→ℝ) z-Real.sin (denseSineProjection z))+_) = _
    congr 1
    ring
  funext z
  unfold w1PerturbDatum normalizedExpDensity expPartition
  rw [he,div_eq_mul_inv,mul_comm]
  rfl

end RieszChaos.ProofsB
