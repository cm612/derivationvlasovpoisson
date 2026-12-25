module

public import RieszChaos.Proofs.TbGram2

/-! # The actual phase-bump jet budget on the encounter lattice -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff

/-- The support of every smooth bump derivative lies in its open
phase ball. Continuity excludes boundary points even though the
topological support itself may touch the next bump. -/
theorem dense_bump_jet_support {m : ℕ} (hm : 0<m) (a : Phase) (j : ℕ) :
    Function.support (iteratedFDeriv ℝ j (bumpAt m a)) ⊆
      Function.support (bumpAt m a) := by
  have hc : Continuous (iteratedFDeriv ℝ j (bumpAt m a)) :=
    (bumpAt_contDiff m a).continuous_iteratedFDeriv (by simp)
  have hO : IsOpen (Function.support (iteratedFDeriv ℝ j (bumpAt m a))) :=
    isOpen_ne_fun hc continuous_const
  have hS := support_iteratedFDeriv_subset (𝕜:=ℝ) (f:=bumpAt m a) j
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have he : (1:ℝ)/(2*m)≠0 := by positivity
  unfold tsupport at hS
  rw [support_bumpAt m hm,closure_ball a he] at hS
  have H := hO.subset_interior_iff.mpr hS
  rwa [interior_closedBall a he,← support_bumpAt m hm a] at H

/-- The sum of all jet norms costs one scaled bump, not the number of
centres. This is the derivative input used by the perturbation family. -/
theorem dense_grid_bump_jets (r : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ {R : ℝ} {m : ℕ},0<m →
      ∀ j≤r,∀ z : Phase,
        ∑ i,‖iteratedFDeriv ℝ j (bumpAt m (tbCen R m i)) z‖ ≤ C*(m:ℝ)^(3+j) := by
  obtain ⟨C,hC,hb⟩ := baseBump_iteratedFDeriv_bound r
  refine ⟨C,hC,?_⟩
  intro R m hm j hj z
  classical
  let n := Fintype.card {x // x∈tbCentres R m}
  let D (i : Fin n) := iteratedFDeriv ℝ j (bumpAt m (tbCen R m i)) z
  by_cases h : ∃ i,D i≠0
  · obtain ⟨i,hi⟩ := h
    have hi' : z∈Function.support (bumpAt m (tbCen R m i)) :=
      dense_bump_jet_support hm (tbCen R m i) j hi
    have hzero (b : Fin n) (hb : b≠i) : ‖D b‖=0 := by
      by_contra hbn
      have hb' : z∈Function.support (bumpAt m (tbCen R m b)) :=
        dense_bump_jet_support hm (tbCen R m b) j (norm_ne_zero_iff.mp hbn)
      have hsep := tb_centres_sep hm (tbCen_mem R m i) (tbCen_mem R m b)
        (fun he=>hb ((tbCen_injective R m he).symm))
      exact (Set.disjoint_left.mp (tb_bump_support_disjoint hm hsep)) hi' hb'
    change (∑ i,‖D i‖) ≤ _
    rw [Finset.sum_eq_single i (fun b _ hb=>hzero b hb) (by simp)]
    exact (norm_iteratedFDeriv_bumpAt_le m (by omega) _ j z (hb j hj)).trans_eq (mul_comm _ _)
  · change (∑ i,‖D i‖) ≤ _
    have hz (i : Fin n) : D i=0 := by
      by_contra hi
      exact h ⟨i,hi⟩
    simp only [hz,norm_zero,Finset.sum_const_zero]
    positivity

end RieszChaos.ProofsB
