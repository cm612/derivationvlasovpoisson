module

public import RieszChaos.ProofsB.Dense.ContinuousBlockSeries

/-! # A sparse perturbation law fits any prescribed profile neighbourhood -/

@[expose] public section
namespace RieszChaos
open Filter Set Topology

set_option maxHeartbeats 650000 in
/-- For any open neighbourhood of zero, omitting a single finite prefix
puts the whole parameter family's smooth series inside it. The prefix
does not depend on the parameter. -/
theorem dense_profile_series_tail_neighbourhood {Ω : Type*}
    (f : ℕ→Ω→CbSmoothProfile) (B : ℕ→ℕ→ℝ)
    (hB : ∀ d, Summable (B d))
    (hBound : ∀ d j p, ‖dense_profile_jets (f j p) d‖≤B d j)
    (V : Set CbSmoothProfile) (hV : IsOpen V) (h0 : (0:CbSmoothProfile)∈V) :
    ∀ᶠ n in atTop, ∀ p : Ω, ∑' j,f (j+n) p ∈ V := by
  classical
  letI (d : ℕ) : CompleteSpace (DenseJet d) := ContinuousMultilinearMap.instCompleteSpace
  letI (d : ℕ) : T2Space (DenseJet d) :=
    T2Space.of_injective_continuous (f := fun F : DenseJet d => fun x : Fin d → Phase => F x)
      DFunLike.coe_injective (continuous_pi fun x => continuous_eval_const x)
  letI (d : ℕ) : T2Space (BoundedContinuousFunction Phase (DenseJet d)) :=
    T2Space.of_injective_continuous
      (f := fun F : BoundedContinuousFunction Phase (DenseJet d) => fun x : Phase => F x)
      DFunLike.coe_injective (continuous_pi fun x => continuous_eval_const x)
  have hC (d : ℕ) : Continuous (fun u => dense_profile_jet_hom d u) :=
    (continuous_apply d).comp dense_profile_jets_embedding.continuous
  have hs (n d : ℕ) (p : Ω) : Summable (fun j=>‖dense_profile_jets (f (j+n) p) d‖) :=
    ((summable_nat_add_iff n).2 (hB d)).of_nonneg_of_le
      (fun j=>by rw [BoundedContinuousFunction.norm_def]; exact dist_nonneg)
      (fun j=>hBound d (j+n) p)
  have htail (n d : ℕ) (p : Ω) :
      ‖dense_profile_jets (∑' j,f (j+n) p) d‖ ≤ ∑' j,B d (j+n) := by
    have hU := dense_profile_series_summable (fun j=>f (j+n) p) (fun d=>hs n d p)
    have hEq : dense_profile_jets (∑' j,f (j+n) p) d =
        ∑' j,dense_profile_jets (f (j+n) p) d :=
      (hU.hasSum.map (dense_profile_jet_hom d) (hC d)).tsum_eq.symm
    rw [hEq]
    let g (j : ℕ) : BoundedContinuousFunction Phase (DenseJet d) := dense_profile_jets (f (j+n) p) d
    have hnorm : Summable (fun j=>‖g j‖) := hs n d p
    have hbound : Summable (fun j=>B d (j+n)) := (summable_nat_add_iff n).2 (hB d)
    have hstep : (∑' j, ‖g j‖) ≤ ∑' j,B d (j+n) :=
      hnorm.tsum_le_tsum (fun j=>hBound d (j+n) p) hbound
    exact (norm_tsum_le_tsum_norm (f:=g) hnorm).trans hstep
  have hLim (d : ℕ) : Tendsto (fun n : ℕ=>∑' j,B d (j+n)) atTop (𝓝 0) := by
    have he (n : ℕ) : (∑' j, B d (j+n))=(∑' j,B d j) - ∑ j ∈ Finset.range n,B d j := by
      have hh := (hB d).sum_add_tsum_nat_add n
      linarith
    simpa only [he,sub_self] using
      (tendsto_const_nhds (x := (∑' j,B d j))).sub (hB d).hasSum.tendsto_sum_nat
  by_contra hfail
  have hfreq : ∃ᶠ n in atTop, ∃ p : Ω, (∑' j,f (j+n) p)∉V := by
    push_neg at hfail
    exact hfail
  obtain ⟨s,hs,hsp⟩ := extraction_of_frequently_atTop hfreq
  choose p hp using hsp
  let W (n : ℕ) : CbSmoothProfile := ∑' j,f (j+s n) (p n)
  have hJet : Tendsto (fun n=>dense_profile_jets (W n)) atTop (𝓝 (dense_profile_jets 0)) := by
    apply tendsto_pi_nhds.2
    intro d
    have hz : dense_profile_jets 0 d = 0 := (dense_profile_jet_hom d).map_zero
    rw [hz,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [((hLim d).comp hs.tendsto_atTop).eventually (gt_mem_nhds hε)] with n hn
    change ‖dense_profile_jets (W n) d‖ < ε
    exact (htail (s n) d (p n)).trans_lt hn
  have hW : Tendsto W atTop (𝓝 0) :=
    dense_profile_jets_embedding.toIsInducing.tendsto_nhds_iff.mpr hJet
  obtain ⟨n,hn⟩ := (hW.eventually (hV.mem_nhds h0)).exists
  exact hp n hn

end RieszChaos
