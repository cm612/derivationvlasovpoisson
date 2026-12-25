module

public import RieszChaos.ProofsB.Dense.ProfileClosed
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Summing sparse perturbation blocks in the actual smooth profile space -/

@[expose] public section
namespace RieszChaos
open Set Filter Topology

noncomputable def dense_profile_jet_hom (d : ℕ) :
    CbSmoothProfile →+ BoundedContinuousFunction Phase (DenseJet d) where
  toFun u := dense_profile_jets u d
  map_zero' := by
    ext x v
    change iteratedFDeriv ℝ d (fun _ : Phase => (0:ℝ)) x v = 0
    simp
  map_add' u v := by
    ext x w
    change iteratedFDeriv ℝ d ((u:Phase→ℝ)+(v:Phase→ℝ)) x w =
      iteratedFDeriv ℝ d (u:Phase→ℝ) x w + iteratedFDeriv ℝ d (v:Phase→ℝ) x w
    rw [iteratedFDeriv_add (u.2.1.of_le (by simp)) (v.2.1.of_le (by simp))]
    rfl

set_option maxHeartbeats 600000 in
/-- Absolute summability in every derivative norm is sufficient to sum an
infinite perturbation series in the specified Fréchet topology. This does
not require separately constructing derivatives of the infinite sum. -/
theorem dense_profile_series_summable (f : ℕ→CbSmoothProfile)
    (h : ∀ d, Summable (fun j=>‖dense_profile_jets (f j) d‖)) : Summable f := by
  letI (d : ℕ) : CompleteSpace (DenseJet d) := ContinuousMultilinearMap.instCompleteSpace
  have hS (d : ℕ) : Summable (fun j=>dense_profile_jets (f j) d) :=
    Summable.of_norm (f := fun j => dense_profile_jets (f j) d) (h d)
  let U : DenseJetSpace := fun d => ∑' j, dense_profile_jets (f j) d
  have he (s : Finset ℕ) (d : ℕ) :
      dense_profile_jets (∑ j ∈ s,f j) d = ∑ j ∈ s,dense_profile_jets (f j) d :=
    map_sum (dense_profile_jet_hom d) f s
  have H : Tendsto (fun s : Finset ℕ => dense_profile_jets (∑ j ∈ s, f j))
      atTop (𝓝 U) := by
    apply tendsto_pi_nhds.2
    intro d
    have Hsum := (hS d).hasSum
    change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, dense_profile_jets (f j) d) atTop
      (𝓝 (∑' j,dense_profile_jets (f j) d)) at Hsum
    simpa only [he,U] using Hsum
  have hU : U ∈ range dense_profile_jets :=
    dense_profile_jets_isClosed.mem_of_tendsto H (Eventually.of_forall fun s =>
      mem_range_self (∑ j∈s,f j))
  obtain ⟨u,hu⟩ := hU
  rw [← hu] at H
  refine ⟨u,?_⟩
  change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, f j) atTop (𝓝 u)
  exact dense_profile_jets_embedding.toIsInducing.tendsto_nhds_iff.mpr H

end RieszChaos
