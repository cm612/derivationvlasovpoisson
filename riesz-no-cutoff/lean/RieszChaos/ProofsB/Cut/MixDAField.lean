module
public import RieszChaos.ProofsB.Cut.DefectMeas
public import RieszChaos.ProofsB.Cut.SwcMixField
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.Proofs Set MeasureTheory

set_option maxHeartbeats 450000 in
theorem cut_DA_field_integral (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (x : Pos) :
    (∫ z : Phase, rieszKernel D.α (x-position z) ∂vlasovMeasure (D.F N) s) =
      rieszField D.α (D.F N) s x := by
  have ht := profileTimeInterval_subset hs
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  have hn (z) := (HA N s ht z).1
  have hd (z) := (HA N s ht z).2
  have hi := cut_slice_riesz_row D.hα (D.meas N hN s ht) hn hA hd x
  exact cut_slice_kernel_fubini (D.meas N hN s ht) hn
      (fun y => rieszKernel D.α (x-y)) hi

set_option maxHeartbeats 450000 in
theorem cut_DA_field_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    Measurable (rieszField D.α (D.F N) s) := by
  let K (q : Pos × Phase) := rieszKernel D.α (q.1-position q.2)
  have hK : Measurable K := (measurable_rieszKernel D.α).comp
    (measurable_fst.sub measurable_snd.fst)
  rw [← funext (cut_DA_field_integral D hm hN hs)]
  exact (hK.stronglyMeasurable.integral_prod_right').measurable

theorem cut_DA_field_bound (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C ≥ 0, ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ x,
      ‖rieszField D.α (D.F N) s x‖ ≤ C := by
  obtain ⟨C,hC,H⟩ := cut_swc_mix_kernel_row D hm
  refine ⟨C,hC,?_⟩
  intro N hN s hs x
  rw [← cut_DA_field_integral D hm hN hs x]
  have ht : Measurable (fun z : Phase => rieszKernel D.α (x-position z)) :=
    (pr_rieszKernel_measurable D.α).comp
    (measurable_const.sub (measurable_fst : Measurable (position : Phase → Pos)))
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun z => norm_nonneg _))
    ht.norm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC (H N hN s hs x)

end RieszChaos.ProofsB
