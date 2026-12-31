module

public import RieszChaos.ProofsB.M3.KernelFieldJets

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped InnerProductSpace

noncomputable def cut_symbol_projection_jet (a : Phase → Pos) (K : Pos → Pos)
    (x : Pos) (m : ℕ) (w : Phase) :=
  (innerSL ℝ (a w)).compContinuousMultilinearMap (iteratedFDeriv ℝ m K (x - position w))

theorem cut_symbol_projection_jet_bound {a : Phase → Pos} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ w, ‖a w‖ ≤ M) {K : Pos → Pos} (x : Pos) (m : ℕ) (w : Phase) :
    ‖cut_symbol_projection_jet a K x m w‖ ≤ M * ‖iteratedFDeriv ℝ m K (x - position w)‖ := by
  have h : ‖innerSL ℝ (a w)‖ ≤ M :=
    ((innerSL ℝ).le_opNorm (a w)).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_innerSL_le ℝ)).trans (ha w))
  exact ((innerSL ℝ (a w)).norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

set_option maxHeartbeats 460000 in
theorem cut_symbol_projection_taylor {μ : Measure Phase} [IsFiniteMeasure μ]
    {a : Phase → Pos} (ha : Continuous a) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ w, ‖a w‖ ≤ M) {K : Pos → Pos} (hK : ContDiff ℝ 4 K) (A : ℕ → ℝ)
    (hA : ∀ m : ℕ, m ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ m K x‖ ≤ A m) :
    HasFTaylorSeriesUpToOn 4 (fun x : Pos => ∫ w, ⟪a w,K (x - position w)⟫_ℝ ∂μ)
      (fun x m => ∫ w, cut_symbol_projection_jet a K x m w ∂μ) univ := by
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ) isOpen_univ
    (bound := fun m _ => M * A m) ?_ ?_ ?_ ?_
  · intro x _ m hm
    have hc : Continuous (fun w : Phase => iteratedFDeriv ℝ m K (x - position w)) :=
      (hK.continuous_iteratedFDeriv hm).comp (continuous_const.sub continuous_fst)
    have ht := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin m => Pos) Pos ℝ).continuous.comp ((innerSL ℝ).continuous.comp ha)
    exact (ht.clm_apply hc).aestronglyMeasurable
  · refine Eventually.of_forall fun y x _ m hm => ?_
    exact (cut_symbol_projection_jet_bound hM haM x m y).trans
      (mul_le_mul_of_nonneg_left (hA m (by exact_mod_cast hm) _) hM)
  · exact fun _ _ => integrable_const _
  · refine Eventually.of_forall fun y => ?_
    have hshift : ContDiff ℝ 4 (fun x => K (x - position y)) :=
      hK.comp (contDiff_id.sub contDiff_const)
    let L := innerSL ℝ (a y)
    have hslice := L.contDiff.comp hshift
    refine ((hslice.ftaylorSeries).hasFTaylorSeriesUpToOn univ).congr_series ?_
    intro m hm x _
    change iteratedFDeriv ℝ m (L ∘ fun z => K (z - position y)) x =
      cut_symbol_projection_jet a K x m y
    rw [L.iteratedFDeriv_comp_left hshift.contDiffAt hm,iteratedFDeriv_comp_sub]
    rfl

end RieszChaos.ProofsB
