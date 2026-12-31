module

public import RieszChaos.ProofsB.Cut.SwcMixField

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The field defect of the transported mixture is (O(N^{-2})), in the
spatial field formulation used by the shifted midpoint identity. -/
theorem cut_defect_field_bound (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x : Pos,
      ‖rieszField D.α (D.F N) s x - rieszField D.α D.g s x‖ ≤ C*(N:ℝ)^(-2:ℝ) := by
  obtain ⟨_,C,_,hC,H⟩ := cut_swc_mix_field_shift D hm
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  refine ⟨C,hC,fun N hN s hs x => ?_⟩
  have ht := profileTimeInterval_subset hs
  have hn (z) := (HA N s ht z).1
  have hd (z) := (HA N s ht z).2
  have hi := cut_slice_riesz_row D.hα (D.meas N hN s ht) hn hA hd x
  have hE := cut_slice_kernel_fubini (D.meas N hN s ht) hn
    (fun y => rieszKernel D.α (x-y)) hi
  change ‖(∫ y, spatialDensity (D.F N) s y • rieszKernel D.α (x-y)) -
    rieszField D.α D.g s x‖ ≤ _
  rw [← hE]
  exact (H N hN s hs x).2

end RieszChaos.ProofsB
