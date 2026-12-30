module

public import RieszChaos.ProofsB.VarSup.MixtureJets

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped Topology ContDiff

private theorem score_smaller_box_interior {ell : ℕ} {a A : ℝ} (hlt : a < A) :
    doubledParameterBox a ell ⊆ interior (doubledParameterBox A ell) := by
  let S : Set (ParameterSpace ell) := ⋂ i : Fin ell, {η | |η i| < 2*A}
  have hOpen : IsOpen S := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const
  have hS : S ⊆ doubledParameterBox A ell := by
    intro η hη i
    exact (mem_iInter.mp hη i).le
  intro η hη
  apply interior_maximal hS hOpen
  exact mem_iInter.mpr fun i => (hη i).trans_lt (by linarith)

private theorem score_log_contDiffAt {ell : ℕ} {A D : ℝ}
    {g : ParameterSpace ell → Phase → ℝ} (hJ : VarSupLogJets g A D)
    {η : ParameterSpace ell} (hη : η ∈ interior (doubledParameterBox A ell)) (z : Phase) :
    ContDiffAt ℝ 3 (fun ξ => Real.log (g ξ z)) η :=
  (hJ z).1.contDiffAt (mem_interior_iff_mem_nhds.mp hη)

set_option maxHeartbeats 150000 in
/-- Log-jet bounds on the enlarged parameter box restrict to the smaller box. -/
theorem varSup_jet_restrict {ell : ℕ} {a A D : ℝ}
    (ha : 0 < a) (hlt : a < A) {g : ParameterSpace ell → Phase → ℝ}
    (hJ : VarSupLogJets g A D) : VarSupLogJets g a D := by
  have hsub : doubledParameterBox a ell ⊆ interior (doubledParameterBox A ell) :=
    score_smaller_box_interior hlt
  intro z
  refine ⟨(hJ z).1.mono (hsub.trans interior_subset), ?_⟩
  intro j hj hj3 η hη
  have hc : ContDiffAt ℝ j (fun ξ => Real.log (g ξ z)) η :=
    (score_log_contDiffAt hJ (hsub hη) z).of_le (by exact_mod_cast hj3)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (varSup_doubled_uniqueDiff ha ell) hc hη,
    ← iteratedFDerivWithin_eq_iteratedFDeriv (varSup_doubled_uniqueDiff (ha.trans hlt) ell)
      hc (interior_subset (hsub hη))]
  exact (hJ z).2 j hj hj3 η (interior_subset (hsub hη))

/-- The Fisher score on the smaller box is the ordinary log derivative
evaluated in a coordinate direction. -/
theorem varSup_fisher_score_ordinary {ell : ℕ} {a A D : ℝ}
    (ha : 0 < a) (hlt : a < A) {g : ParameterSpace ell → Phase → ℝ}
    (hJ : VarSupLogJets g A D) {η : ParameterSpace ell} (hη : η ∈ doubledParameterBox a ell)
    (z : Phase) (i : Fin ell) :
    fisherScore g a η z i =
      fderiv ℝ (fun ξ => Real.log (g ξ z)) η (EuclideanSpace.single i (1 : ℝ)) := by
  have hc := score_log_contDiffAt hJ (score_smaller_box_interior hlt hη) z
  have hd := hc.differentiableAt (by norm_num)
  unfold fisherScore
  rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (varSup_doubled_uniqueDiff ha ell η hη)]

/-- A short segment through a point of the smaller box stays in the interior
of the enlarged box. -/
theorem varSup_parameter_line {ell : ℕ} {a A : ℝ} (_ha : 0 < a) (hlt : a < A)
    {η : ParameterSpace ell} (hη : η ∈ doubledParameterBox a ell) (v : ParameterSpace ell) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ Icc (-r) r, η + s • v ∈ interior (doubledParameterBox A ell) := by
  let line (s : ℝ) := η + s • v
  have hcont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen (line ⁻¹' interior (doubledParameterBox A ell)) :=
    isOpen_interior.preimage hcont
  have hzero : (0 : ℝ) ∈ line ⁻¹' interior (doubledParameterBox A ell) := by
    simpa [line] using score_smaller_box_interior hlt hη
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hzero)
  refine ⟨ε/2, by positivity, fun s hs => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact (abs_le.mpr hs).trans_lt (by linarith)

end RieszChaos.ProofsB
