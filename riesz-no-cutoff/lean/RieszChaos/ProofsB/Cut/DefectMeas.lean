module

public import RieszChaos.ProofsB.Cut.DefectField
public import RieszChaos.ProofsB.Cut.SwcMixSoft

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The physical field difference is measurable when evaluated at an
initial phase sampled from the mixture. -/
theorem cut_defect_field_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    Measurable (fun z : Phase => rieszField D.α (D.F N) s (position z) -
      rieszField D.α D.g s (position z)) := by
  have ht := profileTimeInterval_subset hs
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  let K (q : Pos × Phase) := rieszKernel D.α (q.1-position q.2)
  have hK : Measurable K := (measurable_rieszKernel D.α).comp
    (measurable_fst.sub measurable_snd.fst)
  have hM : Measurable (fun x : Pos => ∫ z : Phase, K (x,z) ∂vlasovMeasure (D.F N) s) :=
    (hK.stronglyMeasurable.integral_prod_right').measurable
  have he : (fun x : Pos => ∫ z : Phase, K (x,z) ∂vlasovMeasure (D.F N) s) =
      rieszField D.α (D.F N) s := by
    funext x
    have hn (z) := (HA N s ht z).1
    have hd (z) := (HA N s ht z).2
    have hi := cut_slice_riesz_row D.hα (D.meas N hN s ht) hn hA hd x
    exact cut_slice_kernel_fubini (D.meas N hN s ht) hn
      (fun y => rieszKernel D.α (x-y)) hi
  rw [he] at hM
  exact (hM.sub (cut_swc_mix_field_meas D ht)).comp measurable_fst

end RieszChaos.ProofsB
