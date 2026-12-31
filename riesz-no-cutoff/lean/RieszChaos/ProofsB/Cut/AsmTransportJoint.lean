module

public import RieszChaos.ProofsB.Cut.AsmSwitchJoint

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- The Newton direction is jointly measurable because the bare force
is measurable at every labelled configuration. -/
theorem cut_asm_newton_meas (α : ℝ) (N : ℕ) :
    Measurable (RieszChaos.rieszParticleField α : Config N → Config N) := by
  apply measurable_pi_iff.mpr
  intro k
  have heq : (fun Z : Config N => RieszChaos.rieszParticleField α Z k) =
      fun Z => (velocity (Z k),S10.newtonAccel α N Z k) := by
    funext Z
    change (configVelocity Z k, RieszChaos.rieszAcceleration α Z k) = _
    unfold RieszChaos.rieszAcceleration S10.newtonAccel
    rw [one_div]
    rfl
  rw [heq]
  exact (measurable_snd.comp (measurable_pi_apply k)).prodMk (S10.measurable_newtonAccel N k)

set_option maxHeartbeats 650000 in
/-- The actual transport term has a jointly measurable representative.
Thus only its slice integrability and the interval integrability of its
absolute mean are needed for the joint transport estimate. -/
theorem cut_asm_transport_joint (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) {i j : Fin N} (hij : i ≠ j) :
    let μ := productLaw (D.F N) s N
    let h := signH D.row N
    let Q := cut_asm_transport_jet D n s i j
    (∀ u ∈ Ioc 0 h, Integrable (Q u) μ) →
    IntervalIntegrable (fun u => ∫ Z, |Q u Z| ∂μ) volume 0 h →
    Integrable (Function.uncurry Q) ((volume.restrict (Ioc 0 h)).prod μ) := by
  intro μ h Q hQ hmean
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
  apply cut_asm_joint_from_slices (signH_pos D.row hN).le hJ _ hQ hmean
  intro u hu Z
  have hsu : s+u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1.le,by linarith [hs.2,hu.2,signH_le_one D.hrow hN]⟩
  dsimp only [J,M,Q,cut_asm_transport_jet,cut_asm_eta_smooth,cutEta]
  rw [cut_asm_moving_raw_jet D hf n hN ha s u hs' hsu hij Z,
    smoothExtend_eq_chi_of_nonneg D.hχ (div_nonneg hu.1.le (by positivity [signm_pos D.row hN]))]

end RieszChaos.ProofsB
