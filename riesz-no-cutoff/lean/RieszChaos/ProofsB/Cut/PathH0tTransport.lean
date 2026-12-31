module

public import RieszChaos.ProofsB.Cut.PathH0tMoment
public import RieszChaos.ProofsB.Cut.AsmTranscost

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

set_option maxHeartbeats 650000 in
/-- A weighted operator majorant for the raw pair observable gives the
transport slices and the time integrability of their absolute mean. -/
theorem cut_path_transport_slices (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) {i j : Fin N} (hij : i ≠ j)
    {B : Config N → ℝ} (hB₀ : ∀ Z, 0 ≤ B Z)
    (hI : Integrable (fun Z => B Z * (1 + ‖RieszChaos.rieszParticleField D.α Z‖))
      (productLaw (D.F N) s N))
    (hB : ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z,
      ‖fderiv ℝ (cut_moving_raw D n N i j (s+u)) (s,Z)‖ ≤ B Z) :
    let μ := productLaw (D.F N) s N
    let h := signH D.row N
    let Q := cut_asm_transport_jet D n s i j
    (∀ u ∈ Ioc 0 h, Integrable (Q u) μ) ∧
    IntervalIntegrable (fun u => ∫ Z, |Q u Z| ∂μ) volume 0 h := by
  intro μ h Q
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  let M (p : ℝ × Config N) :=
    fderiv ℝ (cut_moving_raw D n N i j (s+p.1)) (s,p.2)
      (1,RieszChaos.rieszParticleField D.α p.2)
  let J (p : ℝ × Config N) :=
    (1-cut_asm_eta_smooth D N p.1 * cutSwitch D.χ D.row i j p.2)*M p
  have hc := (cut_moving_raw_regular D hf n hN ha i j).der
  have hc' : Continuous (fun p : ℝ × Config N => (s+p.1,(s,p.2))) :=
    (continuous_const.add continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  have hap : Continuous (fun p : ((ℝ × Config N) →L[ℝ] ℝ) × (ℝ × Config N) => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have hv : Measurable (fun p : ℝ × Config N => ((1:ℝ),RieszChaos.rieszParticleField D.α p.2)) :=
    measurable_const.prodMk ((cut_asm_newton_meas D.α N).comp measurable_snd)
  have hM : Measurable M := hap.measurable.comp ((hc.comp hc').measurable.prodMk hv)
  have hη : Continuous (cut_asm_eta_smooth D N) :=
    continuous_const.sub ((contDiff_smoothExtend D.hχ).continuous.comp (continuous_id.div_const _))
  have hC : Continuous (cutSwitch D.χ D.row i j) := (cut_moving_switch D hN i j).continuous
  have hJ : Measurable J := (measurable_const.sub
    ((hη.measurable.comp measurable_fst).mul (hC.measurable.comp measurable_snd))).mul hM
  have hEq (u) (hu : u ∈ Ioc 0 h) (Z) : J (u,Z) = Q u Z := by
    have hsu : s+u ∈ profileTimeInterval D.T :=
      ⟨add_nonneg hs.1 hu.1.le,by linarith [hs.2,hu.2,signH_le_one D.hrow hN]⟩
    dsimp only [J,M,Q,cut_asm_transport_jet,cut_asm_eta_smooth,cutEta]
    rw [cut_asm_moving_raw_jet D hf n hN ha s u hs' hsu hij Z,
      smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu.1.le (by positivity [signm_pos D.row hN]))]
  have hmajor (u) (hu : u ∈ Ioc 0 h) (Z) :
      ‖J (u,Z)‖ ≤ B Z * (1 + ‖RieszChaos.rieszParticleField D.α Z‖) := by
    have hratio : 0 ≤ u / (20 * signm D.row N) := div_nonneg hu.1.le
      (by positivity [signm_pos D.row hN])
    have hEta : 0 ≤ cutEta D.χ D.row N u := sub_nonneg.mpr (D.hχ.le_one hratio)
    have hg₀ := cut_asm_gate_multiplier_nonneg D.hχ D.row hN hu.1.le i j Z
    have hg₁ : 1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z ≤ 1 :=
      sub_le_self _ (mul_nonneg hEta (cut_asm_switch_bounds D.hχ D.row i j Z).1)
    let L := fderiv ℝ (cut_moving_raw D n N i j (s+u)) (s,Z)
    let W := RieszChaos.rieszParticleField D.α Z
    have hg : cut_asm_eta_smooth D N u = cutEta D.χ D.row N u := by
      unfold cut_asm_eta_smooth cutEta
      rw [smoothExtend_eq_chi_of_nonneg D.hχ hratio]
    dsimp only [J,M,Prod.fst,Prod.snd]
    rw [hg,norm_mul,Real.norm_of_nonneg hg₀]
    calc
      _ ≤ ‖L (1,W)‖ := mul_le_of_le_one_left (norm_nonneg _) hg₁
      _ ≤ ‖L‖ * ‖((1:ℝ),W)‖ := L.le_opNorm _
      _ ≤ B Z * ‖((1:ℝ),W)‖ := mul_le_mul_of_nonneg_right (hB u hu Z) (norm_nonneg _)
      _ ≤ B Z * (1+‖W‖) := by
        apply mul_le_mul_of_nonneg_left _ (hB₀ Z)
        rw [Prod.norm_def,norm_one]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left zero_le_one)
  have hSlice (u) (hu : u ∈ Ioc 0 h) : Integrable (Q u) μ := by
    have hJu := hJ.comp (measurable_const.prodMk measurable_id : Measurable (fun Z => (u,Z)))
    have hI' := hI.mono' hJu.aestronglyMeasurable (ae_of_all _ (hmajor u hu))
    exact hI'.congr (ae_of_all _ (hEq u hu))
  refine ⟨hSlice,?_⟩
  let ν := volume.restrict (Ioc 0 h)
  have hIJ : Integrable J (ν.prod μ) :=
    cut_asm_joint_of_majorant hJ hI (fun _ _ _ => rfl) hmajor
  have hIA := hIJ.abs.integral_prod_left
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (signH_pos D.row hN).le).2
  refine hIA.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
  simp_rw [hEq u hu]

end RieszChaos.ProofsB
