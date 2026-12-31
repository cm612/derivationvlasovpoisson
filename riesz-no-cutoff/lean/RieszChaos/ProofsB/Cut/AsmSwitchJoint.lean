module

public import RieszChaos.ProofsB.Cut.AsmMovingSplit
public import RieszChaos.ProofsB.Cut.PathField
public import RieszChaos.ProofsB.Cut.SwcJoint

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- Absolute slice integrability and interval integrability of its mean
give joint integrability once a jointly measurable representative is available. -/
theorem cut_asm_joint_from_slices {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {h : ℝ} (hh : 0 ≤ h)
    {J : ℝ × X → ℝ} {F : ℝ → X → ℝ} (hJ : Measurable J)
    (heq : ∀ u ∈ Ioc 0 h, ∀ x, J (u,x) = F u x)
    (hF : ∀ u ∈ Ioc 0 h, Integrable (F u) μ)
    (hMean : IntervalIntegrable (fun u => ∫ x, |F u x| ∂μ) volume 0 h) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 h)).prod μ) := by
  let ν := volume.restrict (Ioc 0 h)
  have hmem : ∀ᵐ u ∂ν, u ∈ Ioc 0 h := ae_restrict_mem measurableSet_Ioc
  have hIj : Integrable J (ν.prod μ) := by
    refine (integrable_prod_iff hJ.aestronglyMeasurable).2
      ⟨hmem.mono fun u hu => (hF u hu).congr (ae_of_all _ fun x => (heq u hu x).symm), ?_⟩
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1 hMean).congr
      (hmem.mono fun u hu => ?_)
    simp_rw [Real.norm_eq_abs, heq u hu]
  refine hIj.congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually hmem]
    with p hp
  exact heq p.1 hp p.2

/-- The joint Newton switch contribution requires only the generating
field's path regularity and the slice estimates of the E3 proof. -/
theorem cut_asm_switch_joint (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    (i j : Fin N) :
    let μ := productLaw (D.F N) s N
    let h := signH D.row N
    let Q := cut_asm_switch_jet D n s i j
    (∀ u ∈ Ioc 0 h, Integrable (Q u) μ) →
    IntervalIntegrable (fun u => ∫ Z, |Q u Z| ∂μ) volume 0 h →
    Integrable (Function.uncurry Q) ((volume.restrict (Ioc 0 h)).prod μ) := by
  intro μ h Q hQ hmean
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  let J (p : ℝ × Config N) := cut_swc_joint_coeff D n N s i j p *
    fderiv ℝ (cutSwitch D.χ D.row i j) p.2 (cut_asm_delta D s p.2)
  have hΔ : Measurable (cut_asm_delta D s : Config N → Config N) := by
    apply measurable_pi_iff.mpr
    intro k
    have hcts : ContinuousOn (fun x : Pos => rieszField D.α D.g s x) univ :=
      (cut_path_field_continuous hg D.flow).comp
        (continuous_const.prodMk continuous_id : Continuous (fun x : Pos => (s,x))).continuousOn
        (fun x _ => show (s,x) ∈ profileTimeInterval D.T ×ˢ (univ : Set Pos) from ⟨hs,mem_univ x⟩)
    have hfield : Measurable (fun Z : Config N => rieszField D.α D.g s (position (Z k))) :=
      (continuousOn_univ.mp hcts).measurable.comp (measurable_fst.comp (measurable_pi_apply k))
    exact measurable_const.prodMk ((S10.measurable_newtonAccel N k).sub hfield)
  have hd : Continuous (fderiv ℝ (cutSwitch D.χ D.row i j)) :=
    (cut_moving_switch D hN i j).continuous_fderiv (by norm_num)
  have happly : Continuous (fun p : (Config N →L[ℝ] ℝ) × Config N => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hD : Measurable (fun Z : Config N => fderiv ℝ (cutSwitch D.χ D.row i j) Z (cut_asm_delta D s Z)) :=
    happly.measurable.comp (hd.measurable.prodMk hΔ)
  have hJ : Measurable J := (cut_swc_joint_coeff_meas D n hN s i j).mul (hD.comp measurable_snd)
  apply cut_asm_joint_from_slices (signH_pos D.row hN).le hJ _ hQ hmean
  intro u hu Z
  dsimp [J,Q,cut_asm_switch_jet]
  rw [cut_swc_joint_coeff_eq D n hN s i j hu.1.le Z]

end RieszChaos.ProofsB
