module

public import RieszChaos.ProofsB.Cut.SymbolProjection

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

theorem cut_symbol_shell_integral {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r →
      Integrable (shellRieszKernel α χ r) ∧
      (∫ y : Pos, ‖shellRieszKernel α χ r y‖) ≤ B * r^(3-α) := by
  obtain ⟨C,hC,H⟩ := mthree_kernel_jet_bounds (α := α) hχ 0
  refine ⟨8*C*varSupW,by positivity [varSupW_pos],?_⟩
  intro r hr
  let S := Metric.closedBall (0:Pos) (2*r)
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  let g := S.indicator (fun _ => C*r^(-α))
  have hg : Integrable g := (integrable_indicator_iff hS).2
    (integrableOn_const (measure_closedBall_lt_top.ne))
  have hb (y : Pos) : ‖shellRieszKernel α χ r y‖ ≤ g y := by
    have h := H r hr 0 le_rfl y
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at h
    have he : y ∈ S ↔ ‖y‖ ≤ 2*r := by simp [S]
    by_cases hy : y ∈ S
    · rw [ite_eq_left (he.mp hy),mul_one] at h
      rwa [show g y = C*r^(-α) from indicator_of_mem hy _]
    · rw [ite_eq_right (mt he.mpr hy),mul_zero] at h
      rwa [show g y = 0 from indicator_of_notMem hy _]
  have hi := hg.mono' (mthree_kernel_smooth (α := α) hχ hr).continuous.aestronglyMeasurable
    (ae_of_all _ hb)
  refine ⟨hi,(integral_mono hi.norm hg hb).trans_eq ?_⟩
  unfold g
  rw [integral_indicator_const _ hS,smul_eq_mul,measureReal_def,
    show volume S = _ from varSup_volume_closedBall 0 (by positivity : 0 ≤ 2*r),
    ENNReal.toReal_ofReal (by positivity [varSupW_pos]),sub_eq_add_neg,Real.rpow_add hr,
    show r ^ (3:ℝ) = r ^ (3:ℕ) by norm_cast]
  ring

noncomputable def cut_symbol_convolution (K F : Pos → Pos) (x : Pos) :=
  ∫ y : Pos, ⟪K y,F (x-y)⟫_ℝ

set_option maxHeartbeats 500000 in
theorem cut_symbol_convolution_jets {K F : Pos → Pos}
    (hk : Continuous K) (hi : Integrable K) {n : ℕ} (hf : ContDiff ℝ n F)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m F x‖ ≤ B) :
    ContDiff ℝ n (cut_symbol_convolution K F) ∧
    ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m (cut_symbol_convolution K F) x‖ ≤
      (∫ y : Pos, ‖K y‖) * B := by
  let J := fun (x : Pos) (m : ℕ) (y : Pos) =>
    (innerSL ℝ (K y)).compContinuousMultilinearMap (iteratedFDeriv ℝ m F (x-y))
  have hj (x : Pos) (m : ℕ) (hm : m ≤ n) (y : Pos) : ‖J x m y‖ ≤ ‖K y‖*B := by
    have h : ‖innerSL ℝ (K y)‖ ≤ ‖K y‖ :=
      ((innerSL ℝ).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ))
    exact ((innerSL ℝ (K y)).norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul h (hb m hm _) (norm_nonneg _) (norm_nonneg _))
  have ht : HasFTaylorSeriesUpToOn n (cut_symbol_convolution K F)
      (fun x m => ∫ y, J x m y) univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume) isOpen_univ
      (bound := fun _ y => ‖K y‖*B) ?_ ?_ (fun _ _ => hi.norm.mul_const B) ?_
    · intro x _ m hm
      have hc : Continuous (fun y : Pos => iteratedFDeriv ℝ m F (x-y)) :=
        (hf.continuous_iteratedFDeriv hm).comp (continuous_const.sub continuous_id)
      have hL := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin m => Pos) Pos ℝ).continuous.comp ((innerSL ℝ).continuous.comp hk)
      exact (hL.clm_apply hc).aestronglyMeasurable
    · exact Eventually.of_forall fun y x _ m hm => hj x m (by exact_mod_cast hm) y
    · refine Eventually.of_forall fun y => ?_
      have hshift : ContDiff ℝ n (fun x => F (x-y)) := hf.comp (contDiff_id.sub contDiff_const)
      let L := innerSL ℝ (K y)
      have hslice := L.contDiff.comp hshift
      refine ((hslice.ftaylorSeries).hasFTaylorSeriesUpToOn univ).congr_series ?_
      intro m hm x _
      change iteratedFDeriv ℝ m (L ∘ fun z => F (z-y)) x = J x m y
      rw [L.iteratedFDeriv_comp_left hshift.contDiffAt hm,iteratedFDeriv_comp_sub]
  refine ⟨contDiffOn_univ.mp ht.contDiffOn,?_⟩
  intro m hm x
  have he := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at he
  rw [← he,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.norm.mul_const B) (ae_of_all _ (hj x m hm))

end RieszChaos.ProofsB
