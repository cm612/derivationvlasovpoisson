module

public import RieszChaos.ProofsB.Cut.AsmResidualPieces
public import RieszChaos.ProofsB.Cut.AsmPairScale

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped BigOperators

/-- Product-law integrability passes through the finite tapered pair sum. -/
theorem cut_asm_taper_integrable {N : ℕ} (r : ScalesRow) (hN : 1 ≤ N)
    (μ : Measure (Config N)) [SFinite μ] (Q : Fin N → Fin N → ℝ → Config N → ℝ)
    (hq : ∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (Q i j)) ((volume.restrict (Ioc 0 (signH r N))).prod μ)) :
    Integrable (cut_asm_taper_sum r Q) μ := by
  let h := signH r N
  let ν := volume.restrict (Ioc 0 h)
  have hh : 0 < h := signH_pos r hN
  have hη : AEStronglyMeasurable (fun p : ℝ × Config N => 1-p.1/h) (ν.prod μ) :=
    (measurable_const.sub (measurable_fst.div_const _)).aestronglyMeasurable
  have hη' : ∀ᵐ p : ℝ × Config N ∂(ν.prod μ), ‖1-p.1/h‖ ≤ (1:ℝ) := by
    have hu : ∀ᵐ u ∂ν, u ∈ Ioc 0 h := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hu]
      with p hp
    obtain ⟨h₀,h₁⟩ := cut_asm_taper_bounds hh ⟨hp.1.le,hp.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
  unfold cut_asm_taper_sum
  simp_rw [intervalIntegral.integral_of_le (signH_pos r hN).le]
  exact (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j hj =>
      ((hq i j (Finset.mem_filter.mp hj).2).bdd_mul hη hη').integral_prod_right).const_mul _

set_option maxHeartbeats 600000 in
/-- The E6b residual first norm is bounded by the sum of the first norms of
the exact averaged, transport, Newton-switch and reference-visit contributions. -/
theorem cut_asm_residual_norm (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc 0 h)
    let L := cutL D.χ D.row (cut_raw D n N) s
    let A := cutA D.row (cutL D.χ D.row (cut_raw D n N)) s
    let T := cut_asm_transport_jet D n s
    let S := cut_asm_switch_jet D n s
    let V := cut_asm_visit_jet D n s
    (∀ i j : Fin N, i < j →
      Integrable (Function.uncurry (L i j)) (ν.prod μ) ∧
      Integrable (Function.uncurry (T i j)) (ν.prod μ) ∧
      Integrable (Function.uncurry (S i j)) (ν.prod μ) ∧
      Integrable (Function.uncurry (V i j)) (ν.prod μ)) →
    midResidualL1 D.T (D.F N) (D.S N) (cut_primitive D n N) (cut_Q D N) s ≤
      configL1Norm (D.F N) s A +
      configL1Norm (D.F N) s (cut_asm_taper_sum D.row T) +
      configL1Norm (D.F N) s (cut_asm_taper_sum D.row S) +
      configL1Norm (D.F N) s (cut_asm_taper_sum D.row V) := by
  intro h μ ν L A T S V hi
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hfree : ∀ᵐ Z ∂μ, IsCollisionFree Z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (productMeasure_collisionSet_eq_zero (D.meas N hN s hs') N)
    intro Z hZ
    by_contra hz
    exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hz)
  have hEq := cut_asm_residual_pieces D hf n hN ha s hs hfree hi
  let t := cut_asm_taper_sum D.row T
  let w := cut_asm_taper_sum D.row S
  let v := cut_asm_taper_sum D.row V
  have ht : Integrable t μ := cut_asm_taper_integrable D.row hN μ T fun i j hij => (hi i j hij).2.1
  have hw : Integrable w μ := cut_asm_taper_integrable D.row hN μ S fun i j hij => (hi i j hij).2.2.1
  have hv : Integrable v μ := cut_asm_taper_integrable D.row hN μ V fun i j hij => (hi i j hij).2.2.2
  have hA : Integrable A μ := by
    unfold A cutA
    simp_rw [intervalIntegral.integral_of_le (signH_pos D.row hN).le]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (hi i j (Finset.mem_filter.mp hj).2).1.integral_prod_right).const_mul _
  unfold midResidualL1 configL1Norm
  calc
    _ = ∫ Z, |A Z+t Z-w Z+v Z| ∂μ :=
      integral_congr_ae (hEq.mono fun Z hZ => congrArg abs hZ)
    _ ≤ ∫ Z, |A Z|+|t Z|+|w Z|+|v Z| ∂μ := by
      refine integral_mono (((hA.add ht).sub hw).add hv).abs
        (((hA.abs.add ht.abs).add hw.abs).add hv.abs) (fun Z => ?_)
      have hs₁ : |A Z+t Z-w Z| ≤ |A Z+t Z|+|w Z| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (A Z+t Z) (-w Z)
      linarith only [abs_add_le (A Z+t Z-w Z) (v Z),hs₁,abs_add_le (A Z) (t Z)]
    _ = (∫ Z, |A Z|+|t Z|+|w Z| ∂μ) + (∫ Z, |v Z| ∂μ) :=
      integral_add ((hA.abs.add ht.abs).add hw.abs) hv.abs
    _ = ((∫ Z, |A Z|+|t Z| ∂μ) + (∫ Z, |w Z| ∂μ)) + (∫ Z, |v Z| ∂μ) :=
      congrArg (fun x => x + (∫ Z, |v Z| ∂μ)) (integral_add (hA.abs.add ht.abs) hw.abs)
    _ = _ :=
      congrArg (fun x => x + (∫ Z, |w Z| ∂μ) + (∫ Z, |v Z| ∂μ))
        (integral_add hA.abs ht.abs)

end RieszChaos.ProofsB
